import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse cofactor estimates

For a cofactor sum on a finite set of integers, restrict the Cauchy factor to
the actual support of the weight. Chebyshev's estimate supplies the saving
when the support consists of twice a prime. The quadratic estimate on the
unweighted second moment is an explicit input, not a conclusion of this file.

The exact exponents below are 3.19 in the second moment, 2.095 per block,
2.085 after summing the Y scales, and 1.085 after the outer dyadic sum.
-/

open Filter Asymptotics

namespace Layers.Sparse

/-- Cauchy on a subset P which contains the joint support inside H. -/
theorem sparse_cauchy {ι : Type*} (H P : Finset ι) (γ S : ι → ℂ)
    (hγ : ∀ i ∈ H, ‖γ i‖ ≤ 1)
    (hsupp : ∀ i ∈ H, γ i ≠ 0 → S i ≠ 0 → i ∈ P) :
    ‖∑ i ∈ H, γ i * S i‖ ^ 2 ≤ (P.card : ℝ) * ∑ i ∈ H, ‖S i‖ ^ 2 := by
  classical
  let A := H.filter (fun i => i ∈ P)
  have hAH : A ⊆ H := Finset.filter_subset _ _
  have hAP : A ⊆ P := fun _ h => (Finset.mem_filter.mp h).2
  have hrestrict : ∑ i ∈ H, γ i * S i = ∑ i ∈ A, γ i * S i := by
    symm
    apply Finset.sum_subset hAH
    intro i hi hiA
    by_cases hg : γ i = 0
    · rw [hg, zero_mul]
    by_cases hs : S i = 0
    · rw [hs, mul_zero]
    exact (hiA (Finset.mem_filter.mpr ⟨hi, hsupp i hi hg hs⟩)).elim
  have hn : ‖∑ i ∈ A, γ i * S i‖ ≤ ∑ i ∈ A, ‖S i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hγ i (hAH hi))
  rw [hrestrict]
  calc
    _ ≤ (∑ i ∈ A, ‖S i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (A.card : ℝ) * ∑ i ∈ A, ‖S i‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun i => ‖S i‖)
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card hAP))
      (Finset.sum_le_sum_of_subset_of_nonneg hAH (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

/-- A prime cutoff works uniformly for all scales with log(5x/Y) ≥ L/2. -/
theorem twice_prime_cauchy :
    ∃ R₀ : ℝ, ∀ (x Y L : ℝ), 0 < x → 0 < Y → 0 < L →
      R₀ ≤ 5 * x / Y → L / 2 ≤ Real.log (5 * x / Y) →
      ∀ (H : Finset ℤ) (γ S : ℤ → ℂ),
        (∀ h ∈ H, ‖γ h‖ ≤ 1) →
        (∀ h ∈ H, γ h ≠ 0 → ∃ q : ℕ, q.Prime ∧ h = 2 * (q : ℤ)) →
        (∀ h ∈ H, S h ≠ 0 → (h : ℝ) ≤ 5 * x / Y) →
        ‖∑ h ∈ H, γ h * S h‖ ^ 2 ≤
          40 * x / (Y * L) * ∑ h ∈ H, ‖S h‖ ^ 2 := by
  obtain ⟨R₀, hπ⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  refine ⟨R₀, ?_⟩
  intro x Y L hx hY hL hmin hlog H γ S hγ hprime hcut
  let R := 5 * x / Y
  let P := (Nat.primesLE ⌊R⌋₊).image (fun q : ℕ => 2 * (q : ℤ))
  have hsupp : ∀ h ∈ H, γ h ≠ 0 → S h ≠ 0 → h ∈ P := by
    intro h hh hg hs
    obtain ⟨q, hq, hEq⟩ := hprime h hh hg
    have hhR : (h : ℝ) ≤ R := hcut h hh hs
    rw [hEq] at hhR
    push_cast at hhR
    refine Finset.mem_image.mpr ⟨q, Nat.mem_primesLE.mpr ⟨?_, hq⟩, hEq.symm⟩
    exact Nat.le_floor (by linarith [show 0 ≤ (q : ℝ) from Nat.cast_nonneg q])
  have hp : (P.card : ℝ) ≤ 40 * x / (Y * L) := by
    have hR : 0 < R := by unfold R; positivity
    have hlogR : 0 < Real.log R := lt_of_lt_of_le (by positivity) hlog
    have hc : Real.log 4 + 1 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc
      _ ≤ ((Nat.primesLE ⌊R⌋₊).card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ = (Nat.primeCounting ⌊R⌋₊ : ℝ) := by rw [Nat.primesLE_card_eq_primeCounting]
      _ ≤ (Real.log 4 + 1) * R / Real.log R := hπ R hmin
      _ ≤ 4 * R / Real.log R := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc hR.le) hlogR.le
      _ ≤ 4 * R / (L / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
      _ = _ := by unfold R; ring
  exact (sparse_cauchy H P γ S hγ hsupp).trans
    (mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Eliminate the scale Y using the sparse Cauchy estimate and a second moment. -/
theorem block_bound (T : ℂ) (x Y L A B Q : ℝ)
    (hx : 0 ≤ x) (hY : 0 < Y) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : ‖T‖ ^ 2 ≤ A * x / (Y * L) * Q)
    (hQ : Q ≤ B * (x * Y) * L ^ (-319 / 100 : ℝ)) :
    ‖T‖ ≤ Real.sqrt (A * B) * x * L ^ (-419 / 200 : ℝ) := by
  have hp : (L ^ (-419 / 200 : ℝ)) ^ 2 = L ^ (-319 / 100 : ℝ) / L := by
    rw [sq, ← Real.rpow_add hL, show (-419 / 200 : ℝ) + -419 / 200 =
      -319 / 100 - 1 by norm_num, Real.rpow_sub hL, Real.rpow_one]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ _ := hT
    _ ≤ A * x / (Y * L) * (B * (x * Y) * L ^ (-319 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA hB), hp]
      field_simp

/-- Triangle inequality with an explicit real upper bound on the number of summands. -/
theorem finite_sum {ι : Type*} (J : Finset ι) (T : ι → ℂ) (N U : ℝ)
    (hU : 0 ≤ U) (hJ : (J.card : ℝ) ≤ N) (hT : ∀ j ∈ J, ‖T j‖ ≤ U) :
    ‖∑ j ∈ J, T j‖ ≤ N * U := by
  calc
    _ ≤ ∑ j ∈ J, ‖T j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, U := Finset.sum_le_sum hT
    _ = (J.card : ℝ) * U := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ hU

/-- All Y scales together, with the quadratic bound fed in separately for each scale. -/
theorem sum_scales {ι : Type*} (J : Finset ι) (T : ι → ℂ) (Y Q : ι → ℝ)
    (x L A B C : ℝ) (hx : 0 ≤ x) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hJ : (J.card : ℝ) ≤ C * L ^ (1 / 100 : ℝ))
    (hY : ∀ j ∈ J, 0 < Y j)
    (hT : ∀ j ∈ J, ‖T j‖ ^ 2 ≤ A * x / (Y j * L) * Q j)
    (hQ : ∀ j ∈ J, Q j ≤ B * (x * Y j) * L ^ (-319 / 100 : ℝ)) :
    ‖∑ j ∈ J, T j‖ ≤ C * Real.sqrt (A * B) * x * L ^ (-417 / 200 : ℝ) := by
  have hprod : L ^ (1 / 100 : ℝ) * L ^ (-419 / 200 : ℝ) = L ^ (-417 / 200 : ℝ) := by
    rw [← Real.rpow_add hL]; norm_num
  calc
    _ ≤ C * L ^ (1 / 100 : ℝ) * (Real.sqrt (A * B) * x * L ^ (-419 / 200 : ℝ)) :=
      finite_sum J T _ _ (by positivity) hJ fun j hj =>
        block_bound _ _ _ _ _ _ _ hx (hY j hj) hL hA hB (hT j hj) (hQ j hj)
    _ = _ := by rw [← hprod]; ring

/-- Sum over O(L) dyadic boxes with a Mellin norm cost of log L. -/
theorem sum_boxes {ι : Type*} (D : Finset ι) (T : ι → ℂ)
    (x L C M : ℝ) (hx : 0 ≤ x) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hD : (D.card : ℝ) ≤ M * L)
    (hT : ∀ d ∈ D, ‖T d‖ ≤ C * x * L ^ (-417 / 200 : ℝ) * Real.log L) :
    ‖∑ d ∈ D, T d‖ ≤ M * C * x * L ^ (-217 / 200 : ℝ) * Real.log L := by
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hprod : L * L ^ (-417 / 200 : ℝ) = L ^ (-217 / 200 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL']
    norm_num
  calc
    _ ≤ M * L * (C * x * L ^ (-417 / 200 : ℝ) * Real.log L) :=
      finite_sum D T _ _ (by positivity) hD hT
    _ = _ := by rw [← hprod]; ring

/-- The remaining log-log factor is negligible relative to x / log x. -/
theorem mellin_littleO :
    (fun x : ℝ => x * Real.log x ^ (-217 / 200 : ℝ) * Real.log (Real.log x))
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 17 / 200 by norm_num)).comp_tendsto
    Real.tendsto_log_atTop
  refine ((isBigO_refl (fun x : ℝ => x * Real.log x ^ (-217 / 200 : ℝ)) atTop).mul_isLittleO
    h).congr' (by rfl) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hL := Real.log_pos hx
  change x * Real.log x ^ (-217 / 200 : ℝ) * Real.log x ^ (17 / 200 : ℝ) = _
  rw [mul_assoc, ← Real.rpow_add hL, show (-217 / 200 : ℝ) + 17 / 200 = -1 by norm_num,
    Real.rpow_neg_one, div_eq_mul_inv]


/-- Uniformity of Chebyshev over the full range Y ≤ exp(A (log x)^(1/100)). -/
theorem scale_window (A R₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, 0 < Y → Y ≤ Real.exp (A * Real.log x ^ (1 / 100 : ℝ)) →
      R₀ ≤ 5 * x / Y ∧ Real.log x / 2 ≤ Real.log (5 * x / Y) := by
  have hsmall := (tendsto_rpow_atTop (show (0 : ℝ) < 99 / 100 by norm_num)).eventually_ge_atTop (2 * A)
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually hsmall,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log R₀)] with x hx hA h₀
  intro Y hY hcap
  have hx' : 0 < x := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hR : 0 < 5 * x / Y := by positivity
  have hYlog := Real.log_le_log hY hcap
  rw [Real.log_exp] at hYlog
  have hmult := mul_le_mul_of_nonneg_right hA
    (Real.rpow_nonneg hL.le (1 / 100 : ℝ))
  rw [← Real.rpow_add hL, show (99 / 100 : ℝ) + 1 / 100 = 1 by norm_num,
      Real.rpow_one] at hmult
  have hlow : Real.log x / 2 ≤ Real.log (5 * x / Y) := by
    rw [Real.log_div (by positivity) hY.ne', Real.log_mul (by norm_num) hx'.ne']
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)]
  refine ⟨?_, hlow⟩
  rcases le_or_gt R₀ 0 with h | h
  · exact h.trans hR.le
  exact (Real.log_le_log_iff h hR).mp (by linarith)

/-- The sparse estimate with actual primes and at most C L^(1/100) contributing scales.
The second moment contains all normalizing factors used in the chosen definition of Q. -/
theorem prime_scales {ι : Type*} (A B C : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ x : ℝ in atTop, ∀ (J : Finset ι) (Y : ι → ℝ) (H : ι → Finset ℤ)
      (γ S : ι → ℤ → ℂ),
      (J.card : ℝ) ≤ C * Real.log x ^ (1 / 100 : ℝ) →
      (∀ j ∈ J, 0 < Y j ∧ Y j ≤ Real.exp (A * Real.log x ^ (1 / 100 : ℝ))) →
      (∀ j ∈ J, ∀ h ∈ H j, ‖γ j h‖ ≤ 1) →
      (∀ j ∈ J, ∀ h ∈ H j, γ j h ≠ 0 → ∃ q : ℕ, q.Prime ∧ h = 2 * (q : ℤ)) →
      (∀ j ∈ J, ∀ h ∈ H j, S j h ≠ 0 → (h : ℝ) ≤ 5 * x / Y j) →
      (∀ j ∈ J, ∑ h ∈ H j, ‖S j h‖ ^ 2 ≤
        B * (x * Y j) * Real.log x ^ (-319 / 100 : ℝ)) →
      ‖∑ j ∈ J, ∑ h ∈ H j, γ j h * S j h‖ ≤
        C * Real.sqrt (40 * B) * x * Real.log x ^ (-417 / 200 : ℝ) := by
  obtain ⟨R₀, hprime⟩ := twice_prime_cauchy
  filter_upwards [eventually_gt_atTop (1 : ℝ), scale_window A R₀] with x hx hwindow
  intro J Y H γ S hJ hY hγ hq hcut hQ
  have hx' : 0 < x := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  refine sum_scales J (fun j => ∑ h ∈ H j, γ j h * S j h)
    Y (fun j => ∑ h ∈ H j, ‖S j h‖ ^ 2) x (Real.log x) 40 B C hx'.le hL
    (by norm_num) hB hJ (fun j hj => (hY j hj).1) ?_ hQ
  intro j hj
  obtain ⟨hpos, hcap⟩ := hY j hj
  obtain ⟨hmin, hlow⟩ := hwindow _ hpos hcap
  exact hprime _ _ _ hx' hpos hL hmin hlow _ _ _ (hγ j hj) (hq j hj) (hcut j hj)

/-- With the bound on each Mellin-weighted box, the full sum is little-o of x/log x. -/
theorem boxes_littleO {ι : Type*} (D : ℝ → Finset ι) (T : ℝ → ι → ℂ)
    (C M : ℝ) (hC : 0 ≤ C)
    (hD : ∀ᶠ x : ℝ in atTop, ((D x).card : ℝ) ≤ M * Real.log x)
    (hT : ∀ᶠ x : ℝ in atTop, ∀ d ∈ D x,
      ‖T x d‖ ≤ C * x * Real.log x ^ (-417 / 200 : ℝ) * Real.log (Real.log x)) :
    (fun x : ℝ => ∑ d ∈ D x, T x d) =o[atTop] (fun x : ℝ => x / Real.log x) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (M * C) ?_) mellin_littleO
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hD, hT] with x hx hL hd ht
  have hlog := Real.log_nonneg hL
  have hpos := zero_lt_one.trans_le hL
  have h := sum_boxes (D x) (T x) x _ C M hx.le hL hC hd ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact h.trans_eq (by ring)


open MeasureTheory

/-- Pass a uniform estimate to a Mellin-weighted integral. Only points where the
weight is nonzero require a bound. The joint integrability assumption prevents
the zero-by-convention case for Bochner integrals. -/
theorem mellin_norm (μ : Measure ℝ) (w T : ℝ → ℂ) (U V : ℝ)
    (hU : 0 ≤ U) (hw : Integrable w μ) (hwT : Integrable (fun t => w t * T t) μ)
    (hV : (∫ t, ‖w t‖ ∂μ) ≤ V)
    (hT : ∀ᵐ t ∂μ, w t ≠ 0 → ‖T t‖ ≤ U) :
    ‖∫ t, w t * T t ∂μ‖ ≤ U * V := by
  calc
    _ ≤ ∫ t, ‖w t * T t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖w t‖ * U ∂μ := by
      refine integral_mono_ae hwT.norm (hw.norm.mul_const U) ?_
      filter_upwards [hT] with t ht
      change ‖w t * T t‖ ≤ ‖w t‖ * U
      rw [norm_mul]
      by_cases h : w t = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left (ht h) (norm_nonneg _)
    _ = U * ∫ t, ‖w t‖ ∂μ := by rw [integral_mul_const, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hV hU

/-- Expansion of one integrand into finitely many cofactor sums. The Y scale
index j is a natural number. It need not run through a contiguous interval. -/
def CofactorExpansion (x A B C : ℝ) (z : ℂ) : Prop :=
  ∃ (J : Finset ℕ) (Y : ℕ → ℝ) (H : ℕ → Finset ℤ) (γ S : ℕ → ℤ → ℂ),
    z = ∑ j ∈ J, ∑ h ∈ H j, γ j h * S j h ∧
    (J.card : ℝ) ≤ C * Real.log x ^ (1 / 100 : ℝ) ∧
    (∀ j ∈ J, 0 < Y j ∧ Y j ≤ Real.exp (A * Real.log x ^ (1 / 100 : ℝ))) ∧
    (∀ j ∈ J, ∀ h ∈ H j, ‖γ j h‖ ≤ 1) ∧
    (∀ j ∈ J, ∀ h ∈ H j, γ j h ≠ 0 → ∃ q : ℕ, q.Prime ∧ h = 2 * (q : ℤ)) ∧
    (∀ j ∈ J, ∀ h ∈ H j, S j h ≠ 0 → (h : ℝ) ≤ 5 * x / Y j) ∧
    (∀ j ∈ J, ∑ h ∈ H j, ‖S j h‖ ^ 2 ≤
      B * (x * Y j) * Real.log x ^ (-319 / 100 : ℝ))

/-- From a normalized second moment with exponent −3.19, a uniform expansion
on the Mellin support, O(log log x) weight mass and O(log x) dyadic boxes,
deduce the needed error term for the summed integrals. -/
theorem typeII_littleO {ι : Type*} (D : ℝ → Finset ι) (μ : Measure ℝ)
    (w T : ℝ → ι → ℝ → ℂ) (A B C M W : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hD : ∀ᶠ x : ℝ in atTop, ((D x).card : ℝ) ≤ M * Real.log x)
    (hbox : ∀ᶠ x : ℝ in atTop, ∀ d ∈ D x,
      Integrable (w x d) μ ∧ Integrable (fun t => w x d t * T x d t) μ ∧
      (∫ t, ‖w x d t‖ ∂μ) ≤ W * Real.log (Real.log x) ∧
      (∀ᵐ t ∂μ, w x d t ≠ 0 → CofactorExpansion x A B C (T x d t))) :
    (fun x : ℝ => ∑ d ∈ D x, ∫ t, w x d t * T x d t ∂μ) =o[atTop]
      (fun x : ℝ => x / Real.log x) := by
  refine boxes_littleO D (fun x d => ∫ t, w x d t * T x d t ∂μ)
    (W * (C * Real.sqrt (40 * B))) M (by positivity) hD ?_
  filter_upwards [hbox, prime_scales (ι := ℕ) A B C hB, eventually_gt_atTop (1 : ℝ)]
    with x hb hp hx
  intro d hd
  have hx' := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  obtain ⟨hw, hwT, hV, he⟩ := hb d hd
  have hm := mellin_norm μ (w x d) (T x d)
    (C * Real.sqrt (40 * B) * x * Real.log x ^ (-417 / 200 : ℝ)) _
    (by positivity) hw hwT hV
  refine le_trans (hm ?_) (le_of_eq (by ring))
  filter_upwards [he] with t ht
  intro hwt
  obtain ⟨J, Y, H, γ, S, hsum, hJ, hY, hγ, hprime, hcut, hQ⟩ := ht hwt
  rw [hsum]
  exact hp J Y H γ S hJ hY hγ hprime hcut hQ

end Layers.Sparse
