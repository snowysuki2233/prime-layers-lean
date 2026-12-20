import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing higher prime powers

The Chebyshev remainder controls the nonprime contribution simultaneously
for every finite subset of a dyadic interval. A lower bound on the
von Mangoldt mass therefore implies a lower bound for the number of primes.
-/

namespace Layers.Powers

open ArithmeticFunction Asymptotics Filter Finset

theorem sqrt_littleO : Real.sqrt =o[atTop] (fun x : ℝ => x / Real.log x) := by
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx using (Real.log_pos hx).ne'
  have hsqrt : ∀ᶠ x : ℝ in atTop, Real.sqrt x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx using (Real.sqrt_pos.2 hx).ne'
  apply (isLittleO_mul_iff_isLittleO_div hlog).mp
  conv => arg 2; ext; rw [mul_comm]
  apply (isLittleO_mul_iff_isLittleO_div hsqrt).mpr
  simp_rw [Real.div_sqrt, Real.sqrt_eq_rpow]
  exact isLittleO_log_rpow_atTop (by norm_num)

/-- All higher prime powers up to twice the scale have negligible total mass. -/
theorem remainder_littleO :
    (fun x : ℝ => Chebyshev.psi (2 * x) - Chebyshev.theta (2 * x))
      =o[atTop] (fun x => x / Real.log x) := by
  have ht : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  apply (Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto ht).trans_isLittleO
  simpa only [Function.comp_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    using sqrt_littleO.const_mul_left (Real.sqrt 2)

theorem nonprime_mass_le {x : ℝ} (hx : 0 ≤ x)
    {s : Finset ℕ} (hs : ∀ n ∈ s, x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) :
    (∑ n ∈ s with ¬n.Prime, vonMangoldt n) ≤
      Chebyshev.psi (2 * x) - Chebyshev.theta (2 * x) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hns, hnp⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := hs n hns
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast hx.trans_lt hl, Nat.le_floor hu⟩, hnp⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

theorem prime_mass_le {x : ℝ} (hx : 0 ≤ x)
    {s : Finset ℕ} (hs : ∀ n ∈ s, x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) :
    (∑ n ∈ s with n.Prime, vonMangoldt n) ≤ (s.filter Nat.Prime).card * Real.log (2 * x) := by
  calc
    _ ≤ ∑ _n ∈ s.filter Nat.Prime, Real.log (2 * x) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hns, hnp⟩ := mem_filter.mp hn
      rw [vonMangoldt_apply_prime hnp]
      exact Real.log_le_log (hx.trans_lt (hs n hns).1) (hs n hns).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The lower bound is uniform in the choice of the set at scale x. -/
theorem eventually_prime_card (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℕ,
      (∀ n ∈ s, x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      c * (x / Real.log x) ≤ ∑ n ∈ s, vonMangoldt n →
      c / 4 * (x / Real.log x ^ 2) ≤ ((s.filter Nat.Prime).card : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, remainder_littleO.bound (half_pos hc)] with x hx herr
  intro s hs hmass
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hx0 hl)] at herr
  have hn := (nonprime_mass_le hx0.le hs).trans ((le_abs_self _).trans herr)
  have hu : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne', two_mul]
    exact add_le_add_left (Real.log_le_log (by norm_num) hx) _
  have hp := (prime_mass_le hx0.le hs).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← sum_filter_add_sum_filter_not s Nat.Prime] at hmass
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * Real.log x by positivity)).mp
  rw [show c / 4 * (x / Real.log x ^ 2) * (2 * Real.log x) = c / 2 * (x / Real.log x) by
    field_simp
    ring]
  linarith only [hn, hp, hmass]

theorem eventually_exists_prime (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℕ,
      (∀ n ∈ s, x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      c * (x / Real.log x) ≤ ∑ n ∈ s, vonMangoldt n →
      ∃ p ∈ s, p.Prime := by
  filter_upwards [eventually_gt_atTop 1, eventually_prime_card c hc] with x hx h
  intro s hs hmass
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hp : (0 : ℝ) < (s.filter Nat.Prime).card :=
    lt_of_lt_of_le (by positivity) (h s hs hmass)
  obtain ⟨p, hps⟩ := Finset.card_pos.mp (show 0 < (s.filter Nat.Prime).card by exact_mod_cast hp)
  exact ⟨p, mem_filter.mp hps⟩

end Layers.Powers
