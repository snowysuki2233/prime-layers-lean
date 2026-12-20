/-
Adapted from src/RootA.lean and src/RootAProof.lean in
scottdhughes/chowla-shifted-primes-lean, release v1.0.0.
Copyright 2026 Scott D. Hughes. Apache-2.0. See third_party/Hughes.
Modifications: decouple the growth rates of J and R, reduce the spare exponent
from 1/2 to 1/10, prove the standard-start specialization at K ≥ 8.
This bounds the right-hand side of (4.5); it does not prove (4.5).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter Topology Asymptotics
namespace Layers.Moments

theorem general (K0 : ℕ) (j δ θ A0 E0 Cflat Cmain : ℝ) (hK0 : 1 ≤ K0) (hd : 0 < δ) (hδ : δ < 1)
    (hθ : θ ≤ 1/2) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 6 / 5 ≤ j * K0)
    (hC : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (J R : ℕ) (f : ℝ), J = ⌊L ^ j⌋₊ → R = ⌈L ^ δ⌉₊ →
      L ^ Cflat ≤ f →
      1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ 1 ∧
      L ^ (4 * (1 : ℝ) * K0 + 1) ≤ f ∧
      Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
        L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) ≤ L ^ (-E0) ∧
      Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0)) := by
  have hq0 : 0 < δ := hd
  have ha : 0 < 1 - δ := by linarith
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have ev1 : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have ev2 : ∀ᶠ L : ℝ in atTop, 2 ≤ L ^ (1 - δ) :=
    (tendsto_rpow_atTop ha).eventually_ge_atTop 2
  have ev3 : ∀ᶠ L : ℝ in atTop, 3 * |Cmain| * L ^ (-(1 / 10 : ℝ)) < 1 := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 / 10 by norm_num)).const_mul (3 * |Cmain|)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have ev4 : ∀ᶠ L : ℝ in atTop,
      ‖Real.log L‖ ≤ (1 / (16000 * E0)) * ‖L ^ (1 - δ)‖ :=
    (isLittleO_log_rpow_atTop ha).bound (div_pos one_pos (mul_pos (by norm_num) hE0))
  have ev : ∀ᶠ L : ℝ in atTop, ∀ (J R : ℕ) (f : ℝ), J = ⌊L ^ j⌋₊ → R = ⌈L ^ δ⌉₊ →
      L ^ Cflat ≤ f →
      1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ 1 ∧
      L ^ (4 * (1 : ℝ) * K0 + 1) ≤ f ∧
      Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
        L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) ≤ L ^ (-E0) ∧
      Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0)) := by
    filter_upwards [ev1, ev2, ev3, ev4] with L hL1 hL2 hL3 hL4
    intro J R f hJ hR hf
    have hLpos : 0 < L := by linarith
    have hL0 : 0 ≤ L := hLpos.le
    -- bounds on R
    have hRpos : 0 < R := by rw [hR]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hLpos _)
    have hRle : (R : ℝ) ≤ L ^ δ + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hL0 _)).le
    have hLq1 : 1 ≤ L ^ δ := Real.one_le_rpow hL1 hq0.le
    have hR2 : (R : ℝ) ≤ 2 * L ^ δ := by linarith
    have hqq : L ^ δ * L ^ (1 - δ) = L := by
      rw [← Real.rpow_add hLpos, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
    have h2Lq : 2 * L ^ δ ≤ L := by
      calc 2 * L ^ δ ≤ L ^ (1 - δ) * L ^ δ :=
            mul_le_mul_of_nonneg_right hL2 (Real.rpow_nonneg hL0 _)
        _ = L := by rw [mul_comm]; exact hqq
    have hRL : (R : ℝ) ≤ L := le_trans hR2 h2Lq
    -- bounds on J
    have hJ1 : L ^ j ≤ (J : ℝ) + 1 := by rw [hJ]; exact (Nat.lt_floor_add_one _).le
    have hJpow : L ^ (j * K0) ≤ ((J : ℝ) + 1) ^ K0 := by
      rw [Real.rpow_mul hL0, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hL0 _) hJ1 K0
    have hLK : 0 < L ^ (j * K0) := Real.rpow_pos_of_pos hLpos _
    have hJpos : 0 < ((J : ℝ) + 1) ^ K0 := by positivity
    -- the product R (J+1)^(-K0)
    have hprod : (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ L ^ (-2 * E0 - 1 / 5) := by
      calc (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ L * (L ^ (j * K0))⁻¹ :=
            mul_le_mul hRL (inv_anti₀ hLK hJpow) (inv_nonneg.mpr hJpos.le) hL0
        _ = L ^ (1 - j * K0) := by
            rw [Real.rpow_sub hLpos, Real.rpow_one, div_eq_mul_inv]
        _ ≤ L ^ (-2 * E0 - 1 / 5) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hprod1 : L ^ (-2 * E0 - 1 / 5) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have hfpos : 0 < f := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hf
    refine ⟨by omega, by rw [Real.rpow_one]; exact hRL, le_trans hprod hprod1, ?_, ?_, ?_⟩
    · -- L^(4K0+1) ≤ f
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hf
    · -- the bracket of eq:main
      have hT1 : L ^ (θ - A0) ≤ L ^ (-E0 - 1 / 10) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hT2 : Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) ≤ L ^ (-E0 - 1 / 10) := by
        calc Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) ≤ Real.sqrt (L ^ (-2 * E0 - 1 / 5)) :=
              Real.sqrt_le_sqrt hprod
          _ = L ^ (-E0 - 1 / 10) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
              congr 1
              ring
      have hT3 : L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)) ≤ L ^ (-E0 - 1 / 10) := by
        calc L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))
            ≤ L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * (L ^ Cflat) ^ (-(1 / 20 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hf (by norm_num))
                (Real.rpow_nonneg hL0 _)
          _ = L ^ ((1 : ℝ) * K0 + 3 * A0 + 1 + Cflat * (-(1 / 20 : ℝ))) := by
              rw [← Real.rpow_mul hL0, ← Real.rpow_add hLpos]
          _ ≤ L ^ (-E0 - 1 / 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hS0 : 0 ≤ L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
          L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)) := by positivity
      have hsplit : L ^ (-E0 - 1 / 10) = L ^ (-E0) * L ^ (-(1 / 10 : ℝ)) := by
        rw [← Real.rpow_add hLpos]
        congr 1
      have hE : 0 ≤ L ^ (-E0) := Real.rpow_nonneg hL0 _
      calc Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
            L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)))
          ≤ |Cmain| * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
            L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hS0
        _ ≤ |Cmain| * (3 * L ^ (-E0 - 1 / 10)) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = L ^ (-E0) * (3 * |Cmain| * L ^ (-(1 / 10 : ℝ))) := by rw [hsplit]; ring
        _ ≤ L ^ (-E0) * 1 := mul_le_mul_of_nonneg_left hL3.le hE
        _ = L ^ (-E0) := mul_one _
    · -- exp(L)^(-1/4000) ≤ L^(-2 R E0)
      have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hlog : Real.log L ≤ (1 / (16000 * E0)) * L ^ (1 - δ) := by
        have h := hL4
        rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg hL0 _)] at h
        exact h
      rw [← Real.exp_mul, Real.rpow_def_of_pos hLpos, Real.exp_le_exp]
      have hE0' : E0 ≠ 0 := hE0.ne'
      have key : Real.log L * (2 * (R : ℝ) * E0) ≤ L / 4000 := by
        calc Real.log L * (2 * (R : ℝ) * E0) ≤ Real.log L * (2 * (2 * L ^ δ) * E0) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) hE0.le) hlog0
          _ = 4 * E0 * L ^ δ * Real.log L := by ring
          _ ≤ 4 * E0 * L ^ δ * ((1 / (16000 * E0)) * L ^ (1 - δ)) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = (L ^ δ * L ^ (1 - δ)) / 4000 := by
              field_simp
              ring
          _ = L / 4000 := by rw [hqq]
      linarith [key]
  exact eventually_atTop.mp ev



/-- A standard start dominates every positive fixed power of the logarithm. -/
theorem start_growth (b : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, L ^ b ≤ Real.exp (L ^ (1/200 : ℝ)) := by
  have hh := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/200 by norm_num)).bound
    (inv_pos.mpr hb)
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with L h hL
  have hp : 0 < L := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hL),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at h
  rw [Real.rpow_def_of_pos hp, Real.exp_le_exp, mul_comm]
  exact (le_inv_mul_iff₀ hb).mp h

/-- The new parameters meet the numerical moment and trace-error budgets,
including the integer floor and ceiling. The kernel comparison is a separate step. -/
theorem budget (K : ℕ) (hk : 8 ≤ K) (M : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      let J := ⌊L ^ (95/100 : ℝ)⌋₊
      let R := ⌈L ^ (97/100 : ℝ)⌉₊
      let f := Real.exp (L ^ (1/200 : ℝ))
      1 ≤ R ∧ (R : ℝ) ≤ L ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 ∧
      L ^ (4 * (K : ℝ) + 1) ≤ f ∧
      M * (L ^ ((1/100 : ℝ) - 5) +
        Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹) +
        L ^ ((K : ℝ) + 3 * 5 + 1) * f ^ (-(1/20 : ℝ))) ≤ L ^ (-(16/5 : ℝ)) ∧
      Real.exp L ^ (-(1/4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * (16/5))) := by
  let b : ℝ := 20 * ((K : ℝ) + 3 * 5 + 16/5 + 2)
  have hkr : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
  obtain ⟨L₀, h⟩ := general K (95/100) (97/100) (1/100) 5 (16/5) b M
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) le_rfl
  filter_upwards [eventually_ge_atTop L₀, start_growth b (by unfold b; positivity)] with L hL hf
  simpa only [Real.rpow_one, mul_one, one_mul] using h L hL _ _ _ rfl rfl hf

/-- (4.5)'s middle term has exponent -3.315 or better, up to √2. -/
theorem middle {L : ℝ} (hL : 1 ≤ L) (K : ℕ) (hk : 8 ≤ K) :
    Real.sqrt ((⌈L ^ (97/100 : ℝ)⌉₊ : ℝ) / ((⌊L ^ (95/100 : ℝ)⌋₊ : ℝ) + 1) ^ K) ≤
      Real.sqrt 2 * L ^ (-663/200 : ℝ) := by
  have hp : 0 < L := by linarith
  have ha : (⌈L ^ (97/100 : ℝ)⌉₊ : ℝ) ≤ 2 * L ^ (97/100 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le (97/100)),
      Real.one_le_rpow hL (show (0 : ℝ) ≤ 97/100 by norm_num)]
  have hb : L ^ (95/100 * (K:ℝ)) ≤ ((⌊L ^ (95/100 : ℝ)⌋₊ : ℝ) + 1) ^ K := by
    rw [Real.rpow_mul hp.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le _
  have hkr : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
  have hs := div_le_div₀ (by positivity : 0 ≤ 2 * L ^ (97/100 : ℝ)) ha
    (Real.rpow_pos_of_pos hp _) hb
  rw [mul_div_assoc, ← Real.rpow_sub hp] at hs
  apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq, ← Real.rpow_add hp]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num))

end Layers.Moments
