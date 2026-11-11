-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ReleaseTheorem

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

-- #check prints the full type without printing a massive proof term.
#check @SilverAudit.Problem.sharp_lower_bound
#print SilverAudit.Problem.SharpLowerBound
#check @SilverAudit.Release.silver_rate_lower_bound
#print SilverAudit.Release.p
#print SilverAudit.Release.R
#print SilverAudit.Problem.silverExponent
#print SilverAudit.Problem.Space
#print SilverAudit.Problem.Admissible
#print SilverAudit.Problem.realizedErrors
#print SilverAudit.Problem.worstCase
#print SilverAudit.Problem.iterate
#check @SilverAudit.Problem.optimal_silver_rate

#print axioms SilverAudit.Problem.sharp_lower_bound
#print axioms SilverAudit.Release.silver_rate_lower_bound
#print axioms SilverAudit.Problem.optimal_silver_rate
