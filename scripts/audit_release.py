#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-only
"""Audit the packaged Lean sources without requiring a manuscript or workspace."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FINAL = (
    'SilverAudit.Problem.sharp_lower_bound',
    'SilverAudit.Release.silver_rate_lower_bound',
    'SilverAudit.Problem.optimal_silver_rate',
)


def strip_comments(source):
    out, i, depth = [], 0, 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            out.append('  ')
            i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1
            out.append('  ')
            i += 2
        elif not depth and source.startswith('--', i):
            end = source.find('\n', i)
            if end < 0:
                break
            out.append(' ' * (end-i))
            i = end
        else:
            out.append(source[i] if not depth or source[i] == '\n' else ' ')
            i += 1
    if depth:
        raise RuntimeError('Unclosed Lean block comment')
    return ''.join(out)


def run(command, log):
    with log.open('w') as output:
        result = subprocess.run(command, cwd=ROOT, stdout=output,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f'Exit {result.returncode}: {command}; see {log}')


def check_inputs():
    manifest = json.loads((ROOT/'RELEASE_INPUTS.json').read_text())
    files = manifest['sha256']
    for name, expected in files.items():
        path = ROOT/name
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise RuntimeError(f'Packaged input is missing or changed: {name}')
    expected_lean = {name for name in files if name.endswith('.lean')}
    actual_lean = {str(p.relative_to(ROOT)) for p in ROOT.rglob('*.lean')
                   if '.lake' not in p.relative_to(ROOT).parts and
                   '.git' not in p.relative_to(ROOT).parts and
                   'verification' not in p.relative_to(ROOT).parts}
    if expected_lean != actual_lean:
        raise RuntimeError('Packaged Lean file inventory does not match')
    sources = {name: strip_comments((ROOT/name).read_text()) for name in expected_lean}
    for name, source in sources.items():
        if not (ROOT/name).read_text().startswith('-- SPDX-License-Identifier: GPL-3.0-only\n'):
            raise RuntimeError(f'Missing or inconsistent original Lean source license: {name}')
        forbidden = re.search(
            r'\b(sorry|admit|axiom|sorryAx|native_decide|implemented_by|extern)\b', source)
        if forbidden:
            raise RuntimeError(f'Forbidden proof escape: {name}: {forbidden.group()}')
    if json.loads((ROOT/'.zenodo.json').read_text())['license'] != 'GPL-3.0-only':
        raise RuntimeError('Zenodo license does not match the original source license')
    if not re.search(r'^license:\s*GPL-3\.0-only\s*$', (ROOT/'CITATION.cff').read_text(), re.M):
        raise RuntimeError('CFF license does not match the original source license')
    if 'GPL-3.0-only' not in (ROOT/'README.md').read_text():
        raise RuntimeError('README license identifier is missing')
    visited = set()
    def visit(module):
        if module in visited:
            return
        visited.add(module)
        filename = '/'.join(module.split('.'))+'.lean'
        if filename not in sources:
            raise RuntimeError(f'Missing local import: {module}')
        for dependency in re.findall(r'^import\s+(SilverAudit(?:\.[A-Za-z_0-9]+)*)\s*$',
                                     sources[filename], re.M):
            visit(dependency)
    visit('SilverAudit')
    local_modules = {name[:-5].replace('/', '.') for name in expected_lean
                     if name.startswith('SilverAudit/')}
    if not local_modules <= visited:
        raise RuntimeError(f'Unreachable local modules: {sorted(local_modules-visited)}')
    pins = json.loads((ROOT/'lake-manifest.json').read_text())
    dependency_revisions = {}
    for package in pins['packages']:
        path = ROOT/pins['packagesDir']/package['name']
        actual = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'],
                                         text=True).strip()
        if actual != package['rev']:
            raise RuntimeError(f'Dependency revision mismatch: {package["name"]}')
        result = subprocess.run(['git', '-C', str(path), 'diff', '--quiet', 'HEAD', '--'])
        if result.returncode:
            raise RuntimeError(f'Tracked dependency files changed: {package["name"]}')
        dependency_revisions[package['name']] = actual
    return sources, dependency_revisions


def main():
    logs = ROOT/'verification'
    logs.mkdir(exist_ok=True)
    status_path = logs/'status.json'
    status_path.write_text(json.dumps({'passed': False})+'\n')
    sources, pins = check_inputs()
    namespaces = json.loads((ROOT/'scripts/audit_namespaces.json').read_text())
    names = []
    for filename, source in sorted(sources.items()):
        stem = Path(filename).stem
        declarations = re.findall(r'\b(?:theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9.]*)', source)
        if declarations and stem not in namespaces['modules']:
            raise RuntimeError(f'Unregistered theorem namespace: {filename}')
        for name in declarations:
            prefix = namespaces['overrides'].get(stem+':'+name, namespaces['modules'][stem])
            names.append(prefix+'.'+name)
    if not set(FINAL) <= set(names):
        raise RuntimeError('A final theorem is missing from the audit inventory')
    audit = logs/'AllAxioms.lean'
    audit.write_text('import SilverAudit.ReleaseTheorem\n\n' +
                     '\n'.join('#print axioms '+name for name in names)+'\n')
    lake = os.environ.get('GD_LAKE') or shutil.which('lake')
    if not lake:
        raise RuntimeError('lake is not on PATH; install elan and the pinned toolchain')
    run([lake, 'env', 'lean', 'ReleaseAudit.lean'], logs/'declarations-and-axioms.log')
    run([lake, 'env', 'lean', str(audit.relative_to(ROOT))], logs/'all-axioms.log')
    output = (logs/'all-axioms.log').read_text()
    records = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                         output, re.S)
    dependencies = {name: [a.strip() for a in axioms.split(',') if a.strip()]
                    for name, axioms in records}
    if set(dependencies) != set(names):
        raise RuntimeError('Axiom output does not cover every expected local theorem')
    used = {a for axioms in dependencies.values() for a in axioms}
    extra = used-ALLOWED
    holes = sorted(a for a in extra if a == 'sorryAx' or a.endswith('.sorryAx'))
    native = sorted(a for a in extra if a.startswith('Lean.ofReduce') or
                    a in {'Lean.trustCompiler', 'Lean.trustCompilerUnsafe'})
    other = sorted(extra-set(holes)-set(native))
    status = {
        'passed': not extra,
        'original_code_license': 'GPL-3.0-only',
        'audit_scope': 'Every packaged local theorem and all three final declarations',
        'checked_theorem_count': len(names),
        'checked_lean_file_count': len(sources),
        'axioms_used': sorted(used),
        'proof_hole_axioms': holes,
        'native_computation_axioms': native,
        'other_unexpected_axioms': other,
        'final_theorem_axioms': {name: dependencies[name] for name in FINAL},
        'dependency_revisions': pins,
        'theorems': dependencies,
    }
    status_path.write_text(json.dumps(status, indent=2, ensure_ascii=False)+'\n')
    if extra:
        raise RuntimeError(f'Unexpected axioms: proof holes={holes}, native={native}, other={other}')
    print(f'PASS: {len(names)} local theorems; {len(sources)} Lean files; release inputs and dependency pins checked.')
    print('Final declarations: '+', '.join(FINAL))
    print('Allowed axioms used: '+', '.join(sorted(used)))
    print('Proof-hole axioms: []; native-computation axioms: []; other unexpected axioms: [].')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (RuntimeError, OSError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
