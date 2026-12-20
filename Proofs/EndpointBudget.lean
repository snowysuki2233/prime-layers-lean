import Proofs.Weights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Endpoint budget on the revised scales

Here L = log x, J = ⌊L^0.95⌋, R = ⌈L^0.97⌉. The trace on a single scale
may lose exp(H L^0.96) from the count of states above a slope interval.
The arithmetic second moment caps are K M L^(-0.995) and K N L^1.005.
We keep K, H and the overlap constant C fixed as L grows.
-/

noncomputable section
namespace Layers.Endpoint

open Filter Asymptotics Finset

/-- Absorb the scale count and the square of the coefficient bound along
with the subexponential count of states. -/
theorem absorb_scale_count (H : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (H * L ^ (96/100 : ℝ)) * L ^ (3 : ℕ) ≤
        Real.exp (2 * (⌈L ^ (97/100 : ℝ)⌉₊ : ℝ)) := by
  have ha := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).eventually_ge_atTop H
  have hb := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 97/100)).bound
    (by norm_num : (0 : ℝ) < 1/3)
  filter_upwards [ha, hb, eventually_ge_atTop (1 : ℝ)] with L h₁ h₂ hL
  have hp : 0 < L := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hL),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at h₂
  have h₃ : H * L ^ (96/100 : ℝ) ≤ L ^ (97/100 : ℝ) := by
    apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ L ^ (96/100 : ℝ))).trans_eq
    rw [← Real.rpow_add hp]
    norm_num
  have h₄ : L ^ (3 : ℕ) = Real.exp (3 * Real.log L) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hp]
  rw [h₄, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h₂, h₃, Nat.le_ceil (L ^ (97/100 : ℝ))]

/-- Exact telescoping of the three exponents. The saving L^(-2R·3.2)
in the trace becomes L^(-3.2) after taking the 2R-th root. -/
theorem interpolate_trace {E C L R T : ℝ}
    (hE : 0 < E) (hC : 0 < C) (hL : 0 < L) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (ht : T ≤ E * (Real.exp (2 * R) * L ^ (-(2 * R * (16/5))))) :
    (C * E) ^ (1/2 : ℝ) * E ^ ((R-1)/(2*R)) * T ^ (1/(2*R)) ≤
      C ^ (1/2 : ℝ) * E * Real.exp 1 * L ^ (-(16/5 : ℝ)) := by
  have hr : 0 < R := by linarith
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hT ht (by positivity : 0 ≤ 1/(2*R)))
    (by positivity : 0 ≤ (C * E) ^ (1/2 : ℝ) * E ^ ((R-1)/(2*R)))).trans_eq
  rw [Real.mul_rpow hC.le hE.le, Real.mul_rpow hE.le (by positivity),
    Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
    ← Real.rpow_mul hL.le,
    show 2 * R * (1/(2*R)) = 1 by field_simp,
    show -(2 * R * (16/5)) * (1/(2*R)) = -(16/5) by field_simp]
  have hw : E ^ (1/2 : ℝ) * E ^ ((R-1)/(2*R)) * E ^ (1/(2*R)) = E := by
    rw [← Real.rpow_add hE, ← Real.rpow_add hE,
      show 1/2 + (R-1)/(2*R) + 1/(2*R) = 1 by field_simp; ring, Real.rpow_one]
  calc
    _ = C ^ (1/2 : ℝ) * (E ^ (1/2 : ℝ) * E ^ ((R-1)/(2*R)) * E ^ (1/(2*R))) *
          Real.exp 1 * L ^ (-(16/5 : ℝ)) := by ring
    _ = _ := by rw [hw]

/-- The two rough-sieve bounds cost L^0.01 together. -/
theorem arithmetic_exponent {L : ℝ} (hL : 0 < L) (K Y M N : ℝ) :
    96 * Y * (K * M * L ^ (-199/200 : ℝ)) * (K * N * L ^ (201/200 : ℝ)) =
      96 * K ^ 2 * (M * N * Y) * L ^ (1/100 : ℝ) := by
  have h : L ^ (-199/200 : ℝ) * L ^ (201/200 : ℝ) = L ^ (1/100 : ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  rw [← h]
  ring

/-- Uniform arithmetic budget for the right side of endpoint_from_boxes. -/
theorem endpoint_budget (H : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (R : ℕ) (K C M N Y d T : ℝ),
      R = ⌈L ^ (97/100 : ℝ)⌉₊ → 0 < K → 0 < C → 0 < M → 0 < N → 0 < Y →
      0 ≤ d → d ≤ K * L → 0 ≤ T →
      T ≤ K * (M * N * Y) * Real.exp (H * L ^ (96/100 : ℝ)) *
        L ^ (2 - 2 * (R : ℝ) * (16/5)) →
      let E := 96 * Y * (K * M * L ^ (-199/200 : ℝ)) * (K * N * L ^ (201/200 : ℝ))
      (C * E) ^ (1/2 : ℝ) * E ^ (((R : ℝ) - 1)/(2*R)) * (d * T) ^ (1/(2*(R : ℝ))) ≤
        96 * K ^ 2 * C ^ (1/2 : ℝ) * Real.exp 1 *
          (M * N * Y) * L ^ (-319/100 : ℝ) := by
  filter_upwards [absorb_scale_count H, eventually_ge_atTop (1 : ℝ)] with L hscale hL
  intro R K C M N Y d T hR hK hC hM hN hY hd hd' hT hT'
  have hLp : 0 < L := by linarith
  have hR' : 1 ≤ (R : ℝ) := by
    rw [hR]
    exact (Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 97/100)).trans (Nat.le_ceil _)
  rw [← hR] at hscale
  dsimp only
  rw [arithmetic_exponent hLp]
  have htrace : d * T ≤ 96 * K ^ 2 * (M * N * Y) * L ^ (1/100 : ℝ) *
      (Real.exp (2 * (R : ℝ)) * L ^ (-(2 * (R : ℝ) * (16/5)))) := by
    calc
      _ ≤ K * L * (K * (M * N * Y) * Real.exp (H * L ^ (96/100 : ℝ)) *
          L ^ (2 - 2 * (R : ℝ) * (16/5))) := mul_le_mul hd' hT' hT (by positivity)
      _ = (K ^ 2 * (M * N * Y)) *
          (Real.exp (H * L ^ (96/100 : ℝ)) * L ^ (3 : ℕ)) *
          L ^ (-(2 * (R : ℝ) * (16/5))) := by
        rw [sub_eq_add_neg, Real.rpow_add hLp, Real.rpow_two]
        ring
      _ ≤ (96 * K ^ 2 * (M * N * Y) * L ^ (1/100 : ℝ)) *
          Real.exp (2 * (R : ℝ)) * L ^ (-(2 * (R : ℝ) * (16/5))) := by
        have hbig : K ^ 2 * (M * N * Y) ≤ 96 * K ^ 2 * (M * N * Y) * L ^ (1/100 : ℝ) := by
          calc
            _ ≤ 96 * K ^ 2 * (M * N * Y) := by gcongr; nlinarith [sq_nonneg K]
            _ ≤ _ := le_mul_of_one_le_right (by positivity)
              (Real.one_le_rpow hL (by norm_num))
        exact mul_le_mul_of_nonneg_right (mul_le_mul hbig hscale (by positivity)
          (by positivity)) (by positivity)
      _ = _ := mul_assoc _ _ _
  refine (interpolate_trace (by positivity) hC hLp hR' (mul_nonneg hd hT) htrace).trans_eq ?_
  have hpow : L ^ (1/100 : ℝ) * L ^ (-(16/5 : ℝ)) = L ^ (-319/100 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [← hpow]
  ring

variable {B ι I J U : Type*} [Fintype B]

/-- The full finite-sum conclusion on the good states. The second moments
of the arithmetic coefficients, interval overlap, spectral estimate, and
trace bound are hypotheses. No scale summation remains in the conclusion. -/
theorem boxes_decay (H : ℝ) :
    ∀ᶠ L : ℝ in atTop,
    ∀ (s : B → Finset ι) (p : ι → ℝ) (k : ℕ) (D : Finset ℕ)
      (Mset : Finset I) (Nset : Finset J) (m α : I → ℝ) (β : J → ℝ)
      (f : ℕ → (B → Finset ι) → I → J → ℝ)
      (V : ℕ → Finset U) (a b c q : ℕ → U → ℝ)
      (R : ℕ) (K C M N Y T : ℝ),
    R = ⌈L ^ (97/100 : ℝ)⌉₊ → 0 < K → 0 < C → 0 < M → 0 < N → 0 < Y → 0 < T →
    D.Nonempty → (D.card : ℝ) ≤ K * L →
    (∀ i, ∀ q ∈ s i, 0 < p q) → (∀ i, 0 < ∑ q ∈ s i, (p q)⁻¹) →
    (∀ i ∈ Mset, M ≤ m i ∧ m i ≤ 2 * M) →
    (∑ i ∈ Mset, α i ^ 2) ≤ K * M * L ^ (-199/200 : ℝ) →
    (∑ j ∈ Nset, β j ^ 2) ≤ K * N * L ^ (201/200 : ℝ) →
    (∀ n ∈ D, ∀ g ∈ registers s k, ∀ i ∈ Mset, ∀ j ∈ Nset,
      |f n g i j| ≤ |α i| * |β j|) →
    (∀ n ∈ D, ∀ g ∈ registers s k, ∀ i ∈ Mset, ∀ j ∈ Nset, f n g i j ≠ 0 →
      scale n * Y * M ≤ registerProduct p g * m i ∧
      registerProduct p g * m i ≤ 16 * (scale n * Y) * M) →
    (∀ n ∈ D, ∀ i ∈ V n, 0 ≤ a n i ∧ 0 ≤ b n i ∧ 0 ≤ c n i) →
    (∀ n ∈ D, ∀ i ∈ V n, q n i ≤ (a n i) ^ (1/2 : ℝ) *
      (b n i) ^ (((R : ℝ)-1)/(2*R)) * (c n i) ^ (1/(2*(R : ℝ)))) →
    (∀ n ∈ D, (∑ i ∈ V n, a n i) ≤ C * (∑ i ∈ V n, b n i)) →
    (∀ n ∈ D, (∑ i ∈ V n, b n i) ≤ energy s p k Mset Nset f n) →
    (∀ n ∈ D, (∑ i ∈ V n, c n i) ≤ scale n * T) →
    T ≤ K * (M * N * Y) * Real.exp (H * L ^ (96/100 : ℝ)) *
      L ^ (2 - 2 * (R : ℝ) * (16/5)) →
    (∑ n ∈ D, (∑ i ∈ V n, q n i) / scale n) ≤
      96 * K ^ 2 * C ^ (1/2 : ℝ) * Real.exp 1 * (M * N * Y) * L ^ (-319/100 : ℝ) := by
  filter_upwards [endpoint_budget H, eventually_gt_atTop (0 : ℝ)] with L hbudget hL
  intro s p k D Mset Nset m α β f V a b c q R K C M N Y T hr hK hC hM hN hY hT
    hD hd hp hV hm hα hβ hf hbox hn hq ha hb hc ht
  have hR : 1 ≤ R := by
    rw [hr]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL _)
  have h := endpoint_from_boxes s p k hp hV D Mset Nset m α β f hY hM
    (A := K * M * L ^ (-199/200 : ℝ)) (A' := K * N * L ^ (201/200 : ℝ))
    (by positivity) (by positivity) hm hα hβ hf hbox V a b c q R hR hD hC hT hn hq ha hb hc
  exact h.trans (hbudget R K C M N Y D.card T hr hK hC hM hN hY (by positivity) hd hT.le ht)

end Layers.Endpoint
