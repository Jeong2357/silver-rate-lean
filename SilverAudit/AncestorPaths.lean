-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WeightsLemma

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 7500000

theorem ancestorPath_eq_take (v : List Bool) (j : ℕ) : ancestorPath v j=v.take (v.length-j) := by
  induction j generalizing v with
  | zero => simp [ancestorPath]
  | succ j ih =>
    rw [ancestorPath,ih,List.length_dropLast,List.dropLast_eq_take,List.take_take,
      min_eq_left (Nat.sub_le _ _)]
    congr 1
    omega

theorem ancestorPath_append (v a : List Bool) : ancestorPath (v++a) a.length=v := by
  rw [ancestorPath_eq_take,List.length_append,Nat.add_sub_cancel,List.take_left]

theorem ancestorPath_decompose (v : List Bool) (j : ℕ) :
    ancestorPath v j++v.drop (v.length-j)=v := by
  rw [ancestorPath_eq_take,List.take_append_drop]

theorem ancestor_suffix_length (v : List Bool) (j : ℕ) (hj : j ≤ v.length) :
    (v.drop (v.length-j)).length=j := by simp only [List.length_drop]; omega

theorem ancestorPath_length (v : List Bool) (j : ℕ) :
    (ancestorPath v j).length=v.length-j := by
  rw [ancestorPath_eq_take,List.length_take,min_eq_left (Nat.sub_le _ _)]

theorem ancestorPath_comp (v : List Bool) (i j : ℕ) :
    ancestorPath (ancestorPath v i) j=ancestorPath v (i+j) := by
  induction i generalizing v with
  | zero => simp only [ancestorPath,Nat.zero_add]
  | succ i ih => simpa only [ancestorPath,Nat.succ_add] using ih v.dropLast

theorem ancestorPath_parent (v : List Bool) (j : ℕ) : ancestorPath v (j+1)=(ancestorPath v j).dropLast := by
  rw [← ancestorPath_comp v j 1]
  rfl

theorem ancestor_suffix_take (v : List Bool) (j k : ℕ) (hj : j ≤ v.length) (hk : k ≤ j) :
    ancestorPath v j++(v.drop (v.length-j)).take k=ancestorPath v (j-k) := by
  rw [ancestorPath_eq_take,← List.take_add,ancestorPath_eq_take]
  congr 1
  omega

theorem ancestor_good_path (T : ScheduleTree) (v : List Bool) (j : ℕ) (B Λ η : ℝ)
    (hj : j ≤ v.length) (hgood : ∀ k : ℕ,k ≤ j → T.IsGood (ancestorPath v k) B Λ η) :
    T.GoodPath (ancestorPath v j) (v.drop (v.length-j)) B Λ η := by
  intro k hk
  have hlen := ancestor_suffix_length v j hj
  rw [hlen] at hk
  rw [ancestor_suffix_take v j k hj hk]
  exact hgood (j-k) (Nat.sub_le _ _)

theorem append_fixed_suffix_length_injective (v w a b : List Bool) (j : ℕ)
    (ha : a.length=j) (hb : b.length=j) (heq : v++a=w++b) : v=w ∧ a=b := by
  have hAv : ancestorPath (v++a) j=v := by rw [← ha]; exact ancestorPath_append v a
  have hBw : ancestorPath (w++b) j=w := by rw [← hb]; exact ancestorPath_append w b
  have hvw : v=w := hAv.symm.trans ((congrArg (fun x => ancestorPath x j) heq).trans hBw)
  subst w
  exact ⟨rfl,List.append_cancel_left heq⟩

end
end SilverAudit.Transport
