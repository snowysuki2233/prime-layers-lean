import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Arithmetic conditions only. The propositions in this file are not the
analytic estimates whose parameters they check. -/

namespace Layers.Thresholds

/-- The sufficient conditions used from the Λ half of §3 and Remark 39,
before picking the freely enlargeable final constants. -/
def Paper (K : ℕ) (θ κ A C D E A₀ : ℝ) : Prop :=
  0 < θ ∧ θ < 1/2 ∧ 0 < κ ∧ κ < θ ∧ 2*θ + 3*κ < 1 ∧
  1 < A ∧ 1 ≤ C ∧ A + 1 < D ∧ 2*D+2*C+8 < E ∧ E+1 < A₀ ∧
  (2*E+2)/κ ≤ K

theorem paper_153 (K : ℕ) (h : 151 ≤ K) :
    Paper K (1/5) (1999/10000) (101/100) 1 (202/100) (1405/100) 16 := by
  have h' : (151 : ℝ) ≤ K := by exact_mod_cast h
  norm_num [Paper]
  linarith

theorem paper_463 (K : ℕ) (h : 461 ≤ K) :
    Paper K (1/4) (1/10) 5 1 (6002/1000) (2201/100) 24 := by
  have h' : (461 : ℝ) ≤ K := by exact_mod_cast h
  norm_num [Paper]
  linarith

/-- Optimizing just this particular budget cannot allow 150 bands. -/
theorem lower_for_paper_budget {K : ℕ} {θ κ A C D E A₀ : ℝ}
    (h : Paper K θ κ A C D E A₀) : 151 ≤ K := by
  obtain ⟨_, _, hk, hkt, hgap, ha, hc, hd, he, _, hK⟩ := h
  have hm := (div_le_iff₀ hk).mp hK
  by_contra! hn
  have hs : (K : ℝ) ≤ 150 := by exact_mod_cast (show K ≤ 150 by omega)
  linarith [mul_le_mul_of_nonneg_right hs hk.le]

/-- In the public upstream engineBodyAt signature, even taking C,D down
towards zero cannot supply eight bands. No import of that theorem here. -/
theorem upstream_obstruction {θ κ C D : ℝ} (ht : 0 < θ) (hk : 0 < κ)
    (hgap : 2*θ + 3*κ < 1) (hc : 0 ≤ C) (hd : 0 < D) :
    ¬ max 1 ⌈(2*((2*D+2)+2*C+1)+2)/κ⌉₊ ≤ 8 := by
  intro h
  have b := (Nat.le_ceil ((2*((2*D+2)+2*C+1)+2)/κ)).trans
    (Nat.cast_le.mpr (max_le_iff.mp h).2)
  norm_num at b
  linarith [(div_le_iff₀ hk).mp b]

/-- Seven bands miss the required exponent for the parameters in the note. -/
theorem seven_falls_short :
    ((95:ℝ)/100*7-97/100)/2 < 303/100 ∧
    (303:ℝ)/100 < 16/5 ∧ 16/5 < ((95:ℝ)/100*8-97/100)/2 := by norm_num

end Layers.Thresholds
