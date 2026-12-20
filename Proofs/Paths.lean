import Proofs.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Counting supported paths in the trace argument

A list is a finite set of sites (one can tag each prime with its band).
An edge drops exactly K sites and inserts exactly K sites. We encode the
two differences separately, paying at most the number of sites to the
power 2K per edge, independently of J.

Only paths with a common real witness enter this bound. It does not
bound the total over an unrestricted vertex box. The link from the
trace integrals to paths with such witnesses is an additional step.
-/

namespace Layers.Paths

open Filter

noncomputable section

variable {α : Type} [DecidableEq α]

/-- An enumeration may have unused slots. -/
private theorem enumerate {β : Type} [Inhabited β] (s : Finset β) (b : ℕ)
    (h : s.card ≤ b) : ∃ f : Fin b → β, ∀ a ∈ s, ∃ i, f i = a := by
  classical
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let fallback := fun _ : Fin b => (default : β)
  refine ⟨Function.extend e Subtype.val fallback, fun a ha => ⟨e ⟨a, ha⟩, ?_⟩⟩
  exact e.injective.extend_apply Subtype.val fallback ⟨a, ha⟩

/-- A transition is determined by its removed and inserted sites. -/
private theorem recover (s t : Finset α) :
    (s \ (s \ t)) ∪ (t \ s) = t := by
  ext a
  by_cases h : a ∈ s <;> simp [h]

/-- A start list and subsequent moves are codeable over the finite
alphabet of sites. The divisor can be any function of consecutive lists. -/
theorem list_codes (sites : Finset α) (W K : ℕ) :
    ∃ first : Fin (sites.card ^ W) → Finset α,
    ∃ step : Finset α → Fin (sites.card ^ K * sites.card ^ K) → Finset α,
      (∀ s ⊆ sites, s.card = W → ∃ b, first b = s) ∧
      ∀ s ⊆ sites, ∀ t ⊆ sites, (s \ t).card = K → (t \ s).card = K →
        ∃ c, step s c = t := by
  classical
  obtain ⟨f, hf⟩ := enumerate (sites.powersetCard W) (sites.card ^ W)
    (by rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _)
  let moves := (sites.powersetCard K) ×ˢ (sites.powersetCard K)
  obtain ⟨g, hg⟩ := enumerate moves (sites.card ^ K * sites.card ^ K) (by
    unfold moves
    rw [Finset.card_product, Finset.card_powersetCard]
    exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _))
  refine ⟨f, fun s c => (s \ (g c).1) ∪ (g c).2, ?_, ?_⟩
  · intro s hs he
    exact hf s (Finset.mem_powersetCard.mpr ⟨hs, he⟩)
  · intro s hs t ht hd ha
    obtain ⟨c, hc⟩ := hg (s \ t, t \ s) (Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hs, hd⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans ht, ha⟩⟩)
    refine ⟨c, ?_⟩
    dsimp only
    rw [hc]
    exact recover _ _

/-- Conditions on the contributing paths. The determinant at an edge
is a prescribed multiple of an integer from a finite set. The same root
r witnesses all the positions. -/
def Supported (sites : Finset α) (K j : ℕ) (ds : Finset ℤ)
    (D : Finset α → Finset α → ℤ) (ν T : ℝ) {n : ℕ}
    (p : Grid.Path (Finset α) n) : Prop :=
  (p 0).1 = (1, 0) ∧ (p 0).2.card = K * (j+1) ∧
  (∀ i, (p i).2 ⊆ sites) ∧
  (∀ i, Grid.Primitive (p i).1 ∧ |((p i).1.2 : ℝ)| ≤ T) ∧
  (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, 1 / 16 ≤ Grid.tau (ν * r) (p i).1 ∧
    Grid.tau (ν * r) (p i).1 ≤ 16) ∧
  ∀ i : Fin n, ((p i.castSucc).2 \ (p i.succ).2).card = K ∧
    ((p i.succ).2 \ (p i.castSucc).2).card = K ∧
    ∃ t ∈ ds, Grid.det (p i.castSucc).1 (p i.succ).1 =
      D (p i.castSucc).2 (p i.succ).2 * t

/-- The grid size and the long initial list are both paid for just once.
The base of the exponential in n is independent of the list length j+1. -/
theorem supported_card_le (sites : Finset α) (K j : ℕ) (ds : Finset ℤ)
    (D : Finset α → Finset α → ℤ) {ν T : ℝ} {G n : ℕ}
    (hG : 0 < G) (hmesh : 32 * (|ν| * T) ≤ (G : ℝ))
    (S : Finset (Grid.Path (Finset α) n))
    (hs : ∀ p ∈ S, Supported sites K j ds D ν T p) :
    S.card ≤ G * sites.card ^ (K * (j+1)) *
      ((sites.card ^ K * sites.card ^ K) * ds.card * 545) ^ n := by
  obtain ⟨f, g, hf, hg⟩ := list_codes sites (K * (j+1)) K
  obtain ⟨label, hl⟩ := enumerate ds ds.card le_rfl
  let data : Grid.Data (Finset α) (sites.card ^ (K * (j+1)))
      (sites.card ^ K * sites.card ^ K) ds.card :=
    ⟨f, g, fun s c => D s (g s c), label⟩
  apply Grid.card_paths_le data hG hmesh S
  intro p hp
  obtain ⟨h0, hsize, hsub, hv, hr, hstep⟩ := hs p hp
  obtain ⟨b, hb⟩ := hf _ (hsub 0) hsize
  refine ⟨⟨b, Prod.ext h0 hb.symm⟩, hv, hr, ?_⟩
  intro i
  obtain ⟨hdrop, hadd, t, ht, hdet⟩ := hstep i
  obtain ⟨c, hc⟩ := hg _ (hsub i.castSucc) _ (hsub i.succ) hdrop hadd
  obtain ⟨u, hu⟩ := hl t ht
  refine ⟨c, u, hc.symm, ?_⟩
  change Grid.det _ _ = D _ (g _ c) * label u
  rw [hc, hu, hdet]

/-- P absorbs the per-step factors and the cost per initial entry.
The coefficient C2 represents the square of the normalization factor. -/
theorem supported_mass_le (sites : Finset α) (K j : ℕ) (ds : Finset ℤ)
    (D : Finset α → Finset α → ℤ) {ν T : ℝ} {G n : ℕ}
    (hG : 0 < G) (hmesh : 32 * (|ν| * T) ≤ (G : ℝ))
    (S : Finset (Grid.Path (Finset α) n))
    (hs : ∀ p ∈ S, Supported sites K j ds D ν T p)
    (w : Grid.Path (Finset α) n → ℝ) (C2 P : ℝ)
    (hp : 545 ≤ P) (hc : 0 ≤ C2) (hc' : C2 ≤ P ^ (j+1))
    (hg : (G : ℝ) ≤ P ^ (j+1)) (ha : (sites.card : ℝ) ^ K ≤ P)
    (hd : (ds.card : ℝ) ≤ P) (hw : ∀ p ∈ S, w p ≤ P ^ n) :
    C2 * ∑ p ∈ S, w p ≤ P ^ (3 * (j+1) + 5 * n) := by
  have hpos : 0 ≤ P := by linarith
  have hcard : (S.card : ℝ) ≤ (G : ℝ) * (sites.card : ℝ) ^ (K * (j+1)) *
      (((sites.card : ℝ) ^ K * (sites.card : ℝ) ^ K) * (ds.card : ℝ) * 545) ^ n := by
    exact_mod_cast supported_card_le sites K j ds D hG hmesh S hs
  have hstep : ((sites.card : ℝ) ^ K * (sites.card : ℝ) ^ K) *
      ds.card * 545 ≤ P ^ 4 := by
    have h₁ := mul_le_mul ha ha (by positivity) hpos
    have h₂ := mul_le_mul h₁ hd (by positivity) (mul_nonneg hpos hpos)
    have h₃ := mul_le_mul h₂ hp (by norm_num) (by positivity)
    exact h₃.trans_eq (by ring)
  have hcount : (S.card : ℝ) ≤ P ^ (j+1) * P ^ (j+1) * (P ^ 4) ^ n := by
    apply hcard.trans
    rw [pow_mul]
    exact mul_le_mul
      (mul_le_mul hg (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) hstep _) (by positivity) (by positivity)
  calc
    C2 * ∑ p ∈ S, w p ≤ C2 * ∑ _p ∈ S, P ^ n :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw) hc
    _ = C2 * ((S.card : ℝ) * P ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ P ^ (j+1) * (P ^ (j+1) * P ^ (j+1) * (P ^ 4) ^ n * P ^ n) :=
      mul_le_mul hc' (mul_le_mul_of_nonneg_right hcount (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

/-- The natural choices of the two integer parameters in the refinement. -/
def J (x : ℝ) : ℕ := ⌊(Real.log x) ^ (95 / 100 : ℝ)⌋₊
def R (x : ℝ) : ℕ := ⌈(Real.log x) ^ (97 / 100 : ℝ)⌉₊

/-- Floor and ceiling do not affect the logarithmic saving. -/
theorem budget_le {x : ℝ} (hx : 1 ≤ Real.log x) :
    ((3 * (J x + 1) + 5 * (2 * R x) : ℕ) : ℝ) ≤
      26 * (Real.log x) ^ (97 / 100 : ℝ) := by
  have h0 : 0 ≤ Real.log x := le_trans zero_le_one hx
  have hj : (J x : ℝ) ≤ (Real.log x) ^ (97 / 100 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg h0 (95 / 100 : ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hr : (R x : ℝ) < (Real.log x) ^ (97 / 100 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg h0 _)
  have h1 : (1 : ℝ) ≤ (Real.log x) ^ (97 / 100 : ℝ) :=
    Real.one_le_rpow hx (by norm_num)
  push_cast
  linarith

/-- A polylogarithmic factor per step, and also per initial list entry,
costs less than any fixed positive power of x. -/
theorem envelope_subpower (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      ((Real.log x) ^ c) ^ (3 * (J x + 1) + 5 * (2 * R x)) ≤ x ^ ε := by
  have hs := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).comp_tendsto
    Real.tendsto_log_atTop).bound (c := ε / (26 * c)) (by positivity)
  filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with x h hL hx
  have hL0 : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
  have hlog := Real.log_nonneg hL
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg (Real.rpow_nonneg hL0.le (3 / 100 : ℝ))] at h
  rw [← Real.rpow_mul_natCast hL0.le, Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos hx,
    Real.exp_le_exp]
  calc
    _ ≤ (ε / (26 * c) * (Real.log x) ^ (3 / 100 : ℝ)) *
        (c * (26 * (Real.log x) ^ (97 / 100 : ℝ))) := by
          exact mul_le_mul h (mul_le_mul_of_nonneg_left (budget_le hL) hc.le)
            (by positivity) (by positivity)
    _ = ε * ((Real.log x) ^ (3 / 100 : ℝ) * (Real.log x) ^ (97 / 100 : ℝ)) := by
          field_simp
    _ = _ := by
          rw [← Real.rpow_add hL0, show (3 / 100 : ℝ) + 97 / 100 = 1 by norm_num,
            Real.rpow_one, mul_comm]

/-- For each fixed polylogarithmic allowance and each positive ε, all
supported paths satisfying the displayed local bounds have total
normalized mass at most x^ε, uniformly in the finite alphabet. -/
theorem supported_mass_subpower (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (α : Type) [DecidableEq α]
      (sites : Finset α) (K : ℕ) (ds : Finset ℤ)
      (D : Finset α → Finset α → ℤ) (ν T : ℝ) (G : ℕ)
      (S : Finset (Grid.Path (Finset α) (2 * R x)))
      (w : Grid.Path (Finset α) (2 * R x) → ℝ) (C2 : ℝ),
      0 < G → 32 * (|ν| * T) ≤ (G : ℝ) →
      (∀ p ∈ S, Supported sites K (J x) ds D ν T p) →
      0 ≤ C2 → C2 ≤ ((Real.log x) ^ c) ^ (J x + 1) →
      (G : ℝ) ≤ ((Real.log x) ^ c) ^ (J x + 1) →
      (sites.card : ℝ) ^ K ≤ (Real.log x) ^ c →
      (ds.card : ℝ) ≤ (Real.log x) ^ c →
      (∀ p ∈ S, w p ≤ ((Real.log x) ^ c) ^ (2 * R x)) →
      C2 * ∑ p ∈ S, w p ≤ x ^ ε := by
  have hlarge := ((tendsto_rpow_atTop hc).comp Real.tendsto_log_atTop).eventually_ge_atTop 545
  filter_upwards [envelope_subpower c ε hc he, hlarge] with x h hl
  intro α _ sites K ds D ν T G S w C2 hG hm hs h0 hC hg ha hd hw
  exact (supported_mass_le sites K (J x) ds D hG hm S hs w C2 ((Real.log x) ^ c)
    hl h0 hC hg ha hd hw).trans h

/-- The larger allowance for bands whose primes may grow faster than
any fixed power of log x. -/
def budget (c x : ℝ) : ℝ := Real.exp (c * (Real.log x) ^ (1 / 100 : ℝ))

theorem budget_tendsto {c : ℝ} (hc : 0 < c) : Tendsto (budget c) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    ((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
      Real.tendsto_log_atTop)).const_mul_atTop hc)

theorem budget_pow (c x : ℝ) (k : ℕ) :
    budget c x ^ k = budget (k * c) x := by
  unfold budget
  rw [← Real.exp_nat_mul, mul_assoc]

theorem budget_mul (a b x : ℝ) :
    budget a x * budget b x = budget (a + b) x := by
  unfold budget
  rw [← Real.exp_add, add_mul]

/-- This allowance absorbs every fixed power of log x. -/
theorem polylog_le_budget {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ budget c x := by
  have hs := (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp_tendsto
    Real.tendsto_log_atTop).const_mul_left (k : ℝ)).bound hc
  filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h hL
  have hL0 : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
  have hlog := Real.log_nonneg hL
  have hm : 0 ≤ (k : ℝ) * Real.log (Real.log x) := mul_nonneg (by positivity) hlog
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hm,
    abs_of_nonneg (Real.rpow_nonneg hL0.le (1 / 100 : ℝ))] at h
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL0, budget, Real.exp_le_exp, mul_comm]
  exact h

/-- Even with exponentially many available sites, the logarithm of
the mass bound grows at most on the scale (log x)^(98/100). -/
theorem envelope_subpower_exp (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (budget c x) ^ (3 * (J x + 1) + 5 * (2 * R x)) ≤ x ^ ε := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 100)).comp
    Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (26 * c / ε),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with x h hL hx
  have hL0 : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
  have h₁ : 26 * c ≤ (Real.log x) ^ (2 / 100 : ℝ) * ε := (div_le_iff₀ he).mp h
  rw [budget, ← Real.exp_nat_mul, Real.rpow_def_of_pos hx, Real.exp_le_exp]
  calc
    _ ≤ (26 * (Real.log x) ^ (97 / 100 : ℝ)) *
        (c * (Real.log x) ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right (budget_le hL) (by positivity)
    _ = 26 * c * ((Real.log x) ^ (97 / 100 : ℝ) * (Real.log x) ^ (1 / 100 : ℝ)) := by ring
    _ ≤ ((Real.log x) ^ (2 / 100 : ℝ) * ε) *
        ((Real.log x) ^ (97 / 100 : ℝ) * (Real.log x) ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by
      rw [mul_right_comm, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      norm_num

/-- For each fixed exponential allowance and each positive ε, all
supported paths satisfying the displayed local bounds have total
normalized mass at most x^ε, uniformly in the finite alphabet. -/
theorem supported_mass_subpower_exp (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (α : Type) [DecidableEq α]
      (sites : Finset α) (K : ℕ) (ds : Finset ℤ)
      (D : Finset α → Finset α → ℤ) (ν T : ℝ) (G : ℕ)
      (S : Finset (Grid.Path (Finset α) (2 * R x)))
      (w : Grid.Path (Finset α) (2 * R x) → ℝ) (C2 : ℝ),
      0 < G → 32 * (|ν| * T) ≤ (G : ℝ) →
      (∀ p ∈ S, Supported sites K (J x) ds D ν T p) →
      0 ≤ C2 → C2 ≤ (budget c x) ^ (J x + 1) →
      (G : ℝ) ≤ (budget c x) ^ (J x + 1) →
      (sites.card : ℝ) ^ K ≤ budget c x →
      (ds.card : ℝ) ≤ budget c x →
      (∀ p ∈ S, w p ≤ (budget c x) ^ (2 * R x)) →
      C2 * ∑ p ∈ S, w p ≤ x ^ ε := by
  have hlarge := (budget_tendsto hc).eventually_ge_atTop 545
  filter_upwards [envelope_subpower_exp c ε hc he, hlarge] with x h hl
  intro α _ sites K ds D ν T G S w C2 hG hm hs h0 hC hg ha hd hw
  exact (supported_mass_le sites K (J x) ds D hG hm S hs w C2 (budget c x)
    hl h0 hC hg ha hd hw).trans h

/-- At fixed k and with band masses bounded below by v, the standard
factorial majorant for the square of the normalizer fits the allowance. -/
theorem eventually_normalizer {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ((v⁻¹) ^ (J x + 1) * ((J x + 1).factorial : ℝ)) ^ k ≤
        budget c x ^ (J x + 1) := by
  filter_upwards [polylog_le_budget hc (2 * k), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * v⁻¹)] with x hb hL hvL
  have hL0 : 0 ≤ Real.log x := le_trans zero_le_one hL
  have hj : (J x : ℝ) ≤ Real.log x :=
    (Nat.floor_le (Real.rpow_nonneg hL0 (95 / 100 : ℝ))).trans
      (Real.rpow_le_self_of_one_le hL (by norm_num))
  have hj' : ((J x + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by push_cast; linarith
  have hvj : v⁻¹ * ((J x + 1 : ℕ) : ℝ) ≤ (Real.log x) ^ 2 := by
    calc
      _ ≤ v⁻¹ * (2 * Real.log x) := mul_le_mul_of_nonneg_left hj' (by positivity)
      _ = 2 * v⁻¹ * Real.log x := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hvL hL0
  have hfact : ((J x + 1).factorial : ℝ) ≤ ((J x + 1 : ℕ) : ℝ) ^ (J x + 1) := by
    exact_mod_cast Nat.factorial_le_pow (J x + 1)
  have hstep : v⁻¹ ^ (J x + 1) * ((J x + 1).factorial : ℝ) ≤
      ((Real.log x) ^ 2) ^ (J x + 1) := by
    apply le_trans (mul_le_mul_of_nonneg_left hfact (show 0 ≤ v⁻¹ ^ (J x + 1) by positivity))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hvj _
  calc
    _ ≤ (((Real.log x) ^ 2) ^ (J x + 1)) ^ k :=
      pow_le_pow_left₀ (by positivity) hstep _
    _ = ((Real.log x) ^ (2 * k)) ^ (J x + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb _

/-- An edge determinant bound of size exp(d (J+1) L^0.01) allows an
integer grid at cost exp((d+1) (J+1) L^0.01), including the coordinate
growth and the rounding of the mesh. -/
theorem eventually_mesh {d : ℝ} (hd : 0 ≤ d) (ν : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ A : ℝ, 0 ≤ A → A ≤ budget d x ^ (J x + 1) →
      ∃ G : ℕ, 0 < G ∧
        32 * (|ν| * (4096 * ((2 * R x : ℕ) : ℝ) * A)) ≤ (G : ℝ) ∧
        (G : ℝ) ≤ budget (d + 1) x ^ (J x + 1) := by
  filter_upwards [polylog_le_budget (by norm_num : (0 : ℝ) < 1) 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (524288 * |ν| + 1)] with x hb hL
  have hL1 : 1 ≤ Real.log x := by linarith [abs_nonneg ν]
  have hL0 : 0 ≤ Real.log x := le_trans zero_le_one hL1
  have hr : (R x : ℝ) ≤ 2 * Real.log x := by
    have hr₁ : (R x : ℝ) < (Real.log x) ^ (97 / 100 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hL0 _)
    have hr₂ := Real.rpow_le_self_of_one_le hL1 (by norm_num : (97 / 100 : ℝ) ≤ 1)
    linarith
  have hr' : ((2 * R x : ℕ) : ℝ) ≤ 4 * Real.log x := by push_cast; linarith
  have hp : 1 ≤ budget d x ^ (J x + 1) := one_le_pow₀
    (Real.one_le_exp (mul_nonneg hd (Real.rpow_nonneg hL0 _)))
  have hp' : 1 ≤ budget 1 x :=
    Real.one_le_exp (mul_nonneg zero_le_one (Real.rpow_nonneg hL0 _))
  intro A hA hbound
  let m := 32 * (|ν| * (4096 * ((2 * R x : ℕ) : ℝ) * A))
  have hm : 0 ≤ m := by unfold m; positivity
  refine ⟨⌊m⌋₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one m).le
  have hm' : m ≤ 524288 * |ν| * Real.log x * budget d x ^ (J x + 1) := by
    calc
      _ ≤ 32 * (|ν| * (4096 * (4 * Real.log x) * budget d x ^ (J x + 1))) := by
        unfold m
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hr' (by norm_num)) hbound hA
            (by positivity)) (abs_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hL₂ : 524288 * |ν| * Real.log x + 1 ≤ budget 1 x := by
    apply le_trans _ hb
    nlinarith [mul_le_mul_of_nonneg_right hL hL0]
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (524288 * |ν| * Real.log x + 1) * budget d x ^ (J x + 1) := by
      rw [add_mul, one_mul]
      exact add_le_add ((Nat.floor_le hm).trans hm') hp
    _ ≤ budget 1 x ^ (J x + 1) * budget d x ^ (J x + 1) :=
      mul_le_mul_of_nonneg_right (hL₂.trans (le_self_pow₀ hp' (Nat.succ_ne_zero _)))
        (le_trans zero_le_one hp)
    _ = _ := by rw [← mul_pow, budget_mul, add_comm (1 : ℝ)]

/-- Each new list adds at most K fresh sites to the entire history,
including when a path revisits some sites after dropping them. -/
theorem union_card_le {n K : ℕ} (u : Fin (n+1) → Finset α)
    (hedge : ∀ i : Fin n, (u i.succ \ u i.castSucc).card ≤ K) :
    (Finset.univ.biUnion u).card ≤ (u 0).card + n * K := by
  let added (i : Fin n) := u i.succ \ u i.castSucc
  have hs : Finset.univ.biUnion u ⊆ u 0 ∪ Finset.univ.biUnion added := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    induction i using Fin.induction with
    | zero => exact Finset.mem_union_left _ hi
    | succ i ih =>
      by_cases h : a ∈ u i.castSucc
      · exact ih (Finset.mem_univ _) h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩)
  have ha := Finset.card_biUnion_le_card_mul Finset.univ added K (fun i _ => hedge i)
  rw [Finset.card_univ, Fintype.card_fin] at ha
  exact (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ha _))

/-- The product of the sites appearing anywhere on the path is also
subpolynomial. This controls the squarefree modulus used in the
equidistribution step when sites carry the corresponding primes. -/
theorem sites_product_subpower (K : ℕ) (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (α : Type) [DecidableEq α]
      (u : Fin (2 * R x + 1) → Finset α)
      (q : α → ℝ),
      (u 0).card ≤ K * (J x + 1) →
      (∀ i : Fin (2 * R x), (u i.succ \ u i.castSucc).card ≤ K) →
      (∀ a ∈ Finset.univ.biUnion u, 0 ≤ q a ∧ q a ≤ budget c x) →
      (∏ a ∈ Finset.univ.biUnion u, q a) ≤ x ^ ε := by
  let δ := ε / ((K : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [envelope_subpower_exp c δ hc hd, (budget_tendsto hc).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with x hsub hb hx
  intro α _ u q h0 hs hq
  have hc' : (Finset.univ.biUnion u).card ≤ (3 * (J x + 1) + 5 * (2 * R x)) * K := by
    refine (union_card_le u hs).trans ?_
    apply le_trans (Nat.add_le_add_right h0 _)
    rw [Nat.mul_comm K, ← Nat.add_mul]
    exact Nat.mul_le_mul_right K (by omega)
  calc
    _ ≤ ∏ _a ∈ Finset.univ.biUnion u, budget c x :=
      Finset.prod_le_prod₀ (fun a ha => (hq a ha).1) (fun a ha => (hq a ha).2)
    _ = budget c x ^ (Finset.univ.biUnion u).card := Finset.prod_const _
    _ ≤ budget c x ^ ((3 * (J x + 1) + 5 * (2 * R x)) * K) :=
      pow_le_pow_right₀ hb hc'
    _ ≤ x ^ (δ * K) := by
      rw [pow_mul, Real.rpow_mul_natCast (zero_le_one.trans hx)]
      exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hb) _) hsub _
    _ ≤ x ^ ε := by
      apply Real.rpow_le_rpow_of_exponent_le hx
      calc
        _ ≤ δ * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
        _ = _ := div_mul_cancel₀ ε (by positivity)

/-- In particular a factor exp(c (J+1) L^0.01) costs exp(o(R)).
This scale is adequate before taking the 2R-th root in the pairing. -/
theorem initial_cost {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, budget c x ^ (J x + 1) ≤ Real.exp (ε * (R x : ℝ)) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (2 * c / ε),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h hL
  have hL0 : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
  have h₁ : 2 * c ≤ (Real.log x) ^ (1 / 100 : ℝ) * ε := (div_le_iff₀ he).mp h
  have hj : ((J x + 1 : ℕ) : ℝ) ≤ 2 * (Real.log x) ^ (95 / 100 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add (Nat.floor_le (Real.rpow_nonneg hL0.le _))
      (Real.one_le_rpow hL (by norm_num))).trans_eq (two_mul _).symm
  have hr : (Real.log x) ^ (97 / 100 : ℝ) ≤ (R x : ℝ) := Nat.le_ceil _
  rw [budget, ← Real.exp_nat_mul, Real.exp_le_exp]
  calc
    _ ≤ (2 * (Real.log x) ^ (95 / 100 : ℝ)) *
        (c * (Real.log x) ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    _ = 2 * c * ((Real.log x) ^ (95 / 100 : ℝ) * (Real.log x) ^ (1 / 100 : ℝ)) := by ring
    _ ≤ ((Real.log x) ^ (1 / 100 : ℝ) * ε) *
        ((Real.log x) ^ (95 / 100 : ℝ) * (Real.log x) ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = ε * (Real.log x) ^ (97 / 100 : ℝ) := by
      rw [mul_comm _ ε, mul_assoc, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hr he.le

/-- The two subpower estimates in (U3) for supported paths. The alphabet,
paths and all local data may vary with x. The integral root modulus is
represented by the product over the union of the lists. The weights can
in particular be absolute values of complex weights. -/
theorem u3 {d v ε : ℝ} (hd : 0 ≤ d) (hv : 0 < v) (he : 0 < ε) (K : ℕ) (ν : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (α : Type) [DecidableEq α]
      (sites : Finset α) (ds : Finset ℤ) (D : Finset α → Finset α → ℤ)
      (A T C2 : ℝ) (q : α → ℝ)
      (S : Finset (Grid.Path (Finset α) (2 * R x)))
      (w : Grid.Path (Finset α) (2 * R x) → ℝ),
      0 ≤ A → A ≤ budget d x ^ (J x + 1) →
      T ≤ 4096 * ((2 * R x : ℕ) : ℝ) * A →
      (∀ p ∈ S, Supported sites K (J x) ds D ν T p) →
      0 ≤ C2 → C2 ≤ ((v⁻¹) ^ (J x + 1) * ((J x + 1).factorial : ℝ)) ^ K →
      (sites.card : ℝ) ^ K ≤ budget (d + 1) x →
      (ds.card : ℝ) ≤ budget (d + 1) x →
      (∀ a ∈ sites, 0 ≤ q a ∧ q a ≤ budget (d + 1) x) →
      (∀ p ∈ S, w p ≤ budget (d + 1) x ^ (2 * R x)) →
      C2 * ∑ p ∈ S, w p ≤ x ^ ε ∧
        ∀ p ∈ S, (∏ a ∈ Finset.univ.biUnion (fun i => (p i).2), q a) ≤ x ^ ε := by
  have hc : 0 < d + 1 := by linarith
  filter_upwards [supported_mass_subpower_exp _ ε hc he, sites_product_subpower K _ ε hc he,
    eventually_mesh hd ν, eventually_normalizer hc hv K] with x hmass hprod hmesh hnorm
  intro α inst sites ds D A T C2 q S w hA hA' hT hs h0 hC ha hds hq hw
  obtain ⟨G, hG, hG', hG''⟩ := hmesh A hA hA'
  have hm : 32 * (|ν| * T) ≤ (G : ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (abs_nonneg ν))
      (by norm_num : (0 : ℝ) ≤ 32)).trans hG'
  refine ⟨hmass α sites K ds D ν T G S w C2 hG hm hs h0 (hC.trans hnorm) hG'' ha hds hw, ?_⟩
  intro p hp
  obtain ⟨_, hj, hsites, _, _, hedge⟩ := hs p hp
  refine hprod α (fun i => (p i).2) q hj.le (fun i => (hedge i).2.1.le) ?_
  intro a ha'
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha'
  exact hq _ (hsites i hi)

end
end Layers.Paths
