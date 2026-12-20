import Proofs.Bridge

/-!
# Uniform per-selection mass implies the count with the log-log factor

We prove separation for the actual geometric bands and then sum over the
subsets of bands in one window. The analytic estimates must hold uniformly
over these subsets. No asymptotic count of primes in bands is assumed here.
-/

namespace Layers.Uniform

open Filter ArithmeticFunction Finset
open scoped Classical
noncomputable section

def intervals (x : ℝ) (i : ℕ) : Set ℕ := {r | Bridge.band x i r}

private theorem ordered {x : ℝ} (hx : 1 < x) {i j : ℕ} (hij : i < j)
    {r : ℕ} (hi : r ∈ intervals x i) (hj : r ∈ intervals x j) : False := by
  have hL := Real.log_pos hx
  have hu : 2 * (16 : ℝ)^i ≤ (16 : ℝ)^j := by
    calc
      _ ≤ (16 : ℝ)^(i+1) := by rw [pow_succ, mul_comm]; gcongr; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hij
  have hv := mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ Real.log x ^ (1/200 : ℝ))
  rw [mul_assoc] at hv
  exact (not_lt_of_ge ((hi.2).trans (Real.exp_le_exp.mpr hv))) hj.1

theorem separated {x : ℝ} (hx : 1 < x) : Counting.Separated (intervals x) := by
  intro i j r hi hj
  exact le_antisymm (le_of_not_gt (fun h => ordered hx h hj hi))
    (le_of_not_gt (fun h => ordered hx h hi hj))

/-- All integers of the indicated shape, without a primality condition on n. -/
def window (x : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊2*x⌋₊).filter (fun n : ℕ => x < (n : ℝ))

def candidates (x : ℝ) (T : Finset ℕ) : Finset ℕ :=
  (window x).filter fun n => ∃ (f : ℕ → ℕ) (q : ℕ),
    (∀ i ∈ T, f i ∈ intervals x i) ∧ Counting.Valid (T.image f) q ∧
      n = 1 + 2 * q * ∏ i ∈ T, f i

def squarefreePrimes (K : ℕ) (x : ℝ) : Finset ℕ :=
  (window x).filter fun p => p ∈ Counting.layer (K+2) ∧ Squarefree (p-1)

theorem choose_lower (s K : ℕ) {t : ℝ} (ht : 0 ≤ t) (hs : t + K ≤ (s : ℝ)) :
    t ^ K / (K.factorial : ℝ) ≤ (s.choose K : ℝ) := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < K.factorial), mul_comm]
  have hks : K ≤ s := by exact_mod_cast (show (K:ℝ) ≤ s by linarith)
  have hh : t ≤ ((s + 1 - K : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  have h := Nat.pow_sub_le_descFactorial s K
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact (pow_le_pow_left₀ ht hh K).trans (by exact_mod_cast h)

/-- Uniform input over the chosen band indices I x. The hypothesis concerns
Mangoldt mass, i.e. it still includes higher powers and is not a prime count. -/
theorem uniform_count (K : ℕ) (I : ℝ → Finset ℕ) (c u : ℝ) (hc : 0 < c) (hu : 0 < u)
    (hsize : ∀ᶠ x : ℝ in atTop, u * Real.log (Real.log x) + K ≤ ((I x).card : ℝ))
    (hmass : ∀ᶠ x : ℝ in atTop, ∀ T ∈ (I x).powersetCard K,
      c * (x / Real.log x) ≤ ∑ n ∈ candidates x T, vonMangoldt n) :
    ∀ᶠ x : ℝ in atTop,
      (u * Real.log (Real.log x)) ^ K / (K.factorial : ℝ) *
        (c / 4 * (x / Real.log x ^ 2)) ≤ ((squarefreePrimes K x).card : ℝ) := by
  filter_upwards [hsize, hmass, Powers.eventually_prime_card c hc,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 1]
    with x hs hm hp hL hx
  have hx' := zero_lt_one.trans hx
  have hll := Real.log_nonneg hL
  let D := (I x).powersetCard K
  let F := fun T => (candidates x T).filter Nat.Prime
  have hcan (T : Finset ℕ) (p : ℕ) (h : p ∈ F T) :
      p ∈ window x ∧ Counting.BandCandidate (intervals x) T p := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    exact ⟨h3,h2,h4⟩
  have hd : (D : Set (Finset ℕ)).PairwiseDisjoint F := by
    intro T _ U _ hne
    apply Finset.disjoint_left.mpr
    intro p hT hU
    exact hne ((hcan _ _ hT).2.unique_bands (hcan _ _ hU).2 (separated hx))
  have hsub : D.biUnion F ⊆ squarefreePrimes K x := by
    intro p h
    obtain ⟨T,hT,hpT⟩ := mem_biUnion.mp h
    have hr := (hcan _ _ hpT).2.result (separated hx)
    rw [(mem_powersetCard.mp hT).2] at hr
    exact mem_filter.mpr ⟨(hcan _ _ hpT).1, hr⟩
  have hdcard : D.card = (I x).card.choose K := card_powersetCard ..
  calc
    _ ≤ (D.card : ℝ) * (c / 4 * (x / Real.log x ^ 2)) := by
      rw [hdcard]
      exact mul_le_mul_of_nonneg_right (choose_lower _ _ (by positivity) hs) (by positivity)
    _ = ∑ _T ∈ D, c / 4 * (x / Real.log x ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ T ∈ D, ((F T).card : ℝ) := by
      apply sum_le_sum
      intro T hT
      apply hp (candidates x T) _ (hm T hT)
      intro n hn
      have h := mem_filter.mp (mem_filter.mp hn).1
      exact ⟨h.2, (Nat.cast_le.mpr (mem_Icc.mp h.1).2).trans (Nat.floor_le (by positivity))⟩
    _ = ((D.biUnion F).card : ℝ) := by rw [card_biUnion hd, Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)

/-- Use half of the asymptotically available indices to avoid any endpoint
ambiguity. The constant of the count is immaterial here. -/
def gain : ℝ := 1 / (800 * Real.log 16)
theorem gain_pos : 0 < gain := by
  have hl : 0 < Real.log 16 := Real.log_pos (by norm_num)
  unfold gain
  positivity

def indices (x : ℝ) := range ⌊2 * gain * Real.log (Real.log x)⌋₊

theorem enough_indices (K : ℕ) :
    ∀ᶠ x : ℝ in atTop, gain * Real.log (Real.log x) + K ≤ ((indices x).card : ℝ) := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (((K : ℝ) + 1) / gain)] with x h
  change ((K : ℝ) + 1) / gain ≤ Real.log (Real.log x) at h
  rw [indices, card_range]
  have h' := (div_le_iff₀ gain_pos).mp h
  linarith [Nat.lt_floor_add_one (2 * gain * Real.log (Real.log x))]

theorem admissible_indices :
    ∀ᶠ x : ℝ in atTop, ∀ i ∈ indices x,
      2 * (16 ^ i * Real.log x ^ (1/200 : ℝ)) ≤ Real.log x ^ (1/100 : ℝ) := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (400 * Real.log 2),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h hL
  change 400 * Real.log 2 ≤ Real.log (Real.log x) at h
  have hpos : 0 < Real.log x := zero_lt_one.trans_le hL
  have hll := Real.log_nonneg hL
  have hu := gain_pos
  have hl : 0 < Real.log 16 := Real.log_pos (by norm_num)
  intro i hi
  have hi' := (Nat.cast_lt.mpr (mem_range.mp hi) :
    (i : ℝ) < ↑⌊2 * gain * Real.log (Real.log x)⌋₊).le.trans (Nat.floor_le (by positivity))
  have hi'' := mul_le_mul_of_nonneg_right hi' hl.le
  have he : 2 * gain * Real.log (Real.log x) * Real.log 16 = Real.log (Real.log x)/400 := by
    unfold gain
    field_simp
    ring
  rw [he] at hi''
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num)
    (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow hpos, Real.log_rpow hpos]
  linarith

/-- No hypothesis about the supply or separation of band indices remains.
The uniform per-selection analytic estimate still has to be proved. -/
theorem loglog_count (K : ℕ) (c : ℝ) (hc : 0 < c)
    (hmass : ∀ᶠ x : ℝ in atTop, ∀ T : Finset ℕ, T.card = K →
      (∀ i ∈ T, 2 * (16 ^ i * Real.log x ^ (1/200 : ℝ)) ≤ Real.log x ^ (1/100 : ℝ)) →
      c * (x / Real.log x) ≤ ∑ n ∈ candidates x T, vonMangoldt n) :
    ∀ᶠ x : ℝ in atTop,
      (gain * Real.log (Real.log x)) ^ K / (K.factorial : ℝ) *
        (c / 4 * (x / Real.log x ^ 2)) ≤ ((squarefreePrimes K x).card : ℝ) := by
  apply uniform_count K indices c gain hc gain_pos (enough_indices K)
  filter_upwards [hmass, admissible_indices] with x h ha
  intro T hT
  obtain ⟨hs, hcard⟩ := mem_powersetCard.mp hT
  exact h T hcard (fun i hi => ha i (hs hi))

end
end Layers.Uniform
