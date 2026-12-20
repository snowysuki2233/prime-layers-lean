import Proofs.Paths
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Basic

/-!
# A support-sensitive comparison of the two finite path expansions

The arithmetic expansion counts a finite set of samples per path. The
comparison expansion uses a density times the measure of a region. An
arithmetic sample must give a point of that region on a coherent path.
This file proves that only coherent paths of nonzero weight with a nonempty
region need to be counted. It does not assume that every nonempty region
has positive measure.

The last theorem uses the determinant bound and the actual strip of each
region to invoke the grid argument. The arithmetic and integral trace
expansions, and the local approximation for a single region, are external
to this finite comparison.
-/

namespace Layers.Supported

open MeasureTheory
open scoped Classical

noncomputable section

variable {ι β σ : Type} [MeasurableSpace β]

/-- The constant in front of the model expansion can be included in density. -/
structure Trace (ι β σ : Type) [MeasurableSpace β] where
  w : ι → ℂ
  coherent : ι → Prop
  region : ι → Set β
  samples : ι → Finset σ
  root : σ → β
  μ : Measure β
  density : ι → ℝ
  valid : ∀ p q, q ∈ samples p → coherent p ∧ root q ∈ region p

namespace Trace

variable (t : Trace ι β σ)

def main (p : ι) : ℝ := t.density p * (t.μ (t.region p)).toReal

def actual (s : Finset ι) : ℂ :=
  ∑ p ∈ s, t.w p * ((t.samples p).card : ℂ)

def model (s : Finset ι) : ℝ :=
  ∑ p ∈ s.filter t.coherent, (t.w p).re * t.main p

def Active (p : ι) : Prop := t.coherent p ∧ t.w p ≠ 0 ∧ (t.region p).Nonempty

def active (s : Finset ι) := s.filter t.Active

theorem mem_active {s : Finset ι} {p : ι} :
    p ∈ t.active s ↔ p ∈ s ∧ t.Active p := Finset.mem_filter

theorem actual_active (s : Finset ι) : t.actual (t.active s) = t.actual s := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hno
  by_cases hw : t.w p = 0
  · simp [hw]
  have hnil : t.samples p = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq => hno ?_
    obtain ⟨hc, hr⟩ := t.valid p q hq
    exact t.mem_active.mpr ⟨hp, hc, hw, t.root q, hr⟩
  simp [hnil]

theorem model_active (s : Finset ι) :
    (∑ p ∈ t.active s, (t.w p).re * t.main p) = t.model s := by
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hm, hc, _⟩ := t.mem_active.mp hp
    exact Finset.mem_filter.mpr ⟨hm, hc⟩
  intro p hp hno
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hp
  by_cases hw : t.w p = 0
  · simp [hw]
  have hnil : t.region p = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h =>
    hno (t.mem_active.mpr ⟨hm, hc, hw, h⟩)
  simp [main, hnil]

/-- Both expansions can be reduced to precisely the same active paths. -/
theorem difference (s : Finset ι) :
    (t.actual s).re - t.model s =
      ∑ p ∈ t.active s, (t.w p).re * ((t.samples p).card - t.main p) := by
  rw [← t.actual_active s, ← t.model_active s, actual, Complex.re_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp [Complex.mul_re, mul_sub]

/-- The only local error needed is for an active path. In particular,
there is no product of a uniform error and the size of the entire box. -/
theorem comparison (s : Finset ι) {C₂ err : ℝ} (hc : 0 ≤ C₂)
    (hreal : (t.actual s).im = 0)
    (he : ∀ p ∈ s, t.Active p → |((t.samples p).card : ℝ) - t.main p| ≤ err) :
    ‖(C₂ : ℂ) * t.actual s - ((C₂ * t.model s : ℝ) : ℂ)‖ ≤
      (C₂ * ∑ p ∈ t.active s, ‖t.w p‖) * err := by
  have hr : t.actual s = ((t.actual s).re : ℂ) := by
    apply Complex.ext <;> simp [hreal]
  calc
    _ = C₂ * |(t.actual s).re - t.model s| := by
      conv_lhs => rw [hr, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hc]
    _ ≤ C₂ * ∑ p ∈ t.active s, ‖t.w p‖ * err := by
      rw [t.difference]
      apply mul_le_mul_of_nonneg_left _ hc
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro p hp
      obtain ⟨hm, ha⟩ := t.mem_active.mp hp
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_re_le_norm _) (he p hm ha) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

end Trace

variable {α : Type} [DecidableEq α] {n G : ℕ}

/-- The vertex and edge restrictions only need to hold on contributing
paths. There is no coordinate bound in these hypotheses. -/
structure Geometry (t : Trace (Grid.Path (Finset α) n) β σ)
    (s : Finset (Grid.Path (Finset α) n)) (sites : Finset α)
    (K j : ℕ) (ds : Finset ℤ) (D : Finset α → Finset α → ℤ) (ν A : ℝ) where
  r : β → ℝ
  start : ∀ p ∈ s, t.Active p → (p 0).1 = (1, 0) ∧ (p 0).2.card = K * (j+1)
  vertices : ∀ p ∈ s, t.Active p → ∀ i,
    (p i).2 ⊆ sites ∧ Grid.Primitive (p i).1
  realRoot : ∀ p ∈ s, t.Active p → ∀ q ∈ t.region p,
    0 ≤ r q ∧ r q < 1 ∧ ∀ i, 1 / 16 ≤ Grid.tau (ν * r q) (p i).1 ∧
      Grid.tau (ν * r q) (p i).1 ≤ 16
  edge : ∀ p ∈ s, t.Active p → ∀ i : Fin n,
    |(Grid.det (p i.castSucc).1 (p i.succ).1 : ℝ)| ≤ A ∧
    ((p i.castSucc).2 \ (p i.succ).2).card = K ∧
    ((p i.succ).2 \ (p i.castSucc).2).card = K ∧
    ∃ u ∈ ds, Grid.det (p i.castSucc).1 (p i.succ).1 =
      D (p i.castSucc).2 (p i.succ).2 * u

variable {t : Trace (Grid.Path (Finset α) n) β σ}
  {s : Finset (Grid.Path (Finset α) n)} {sites : Finset α}
  {K j : ℕ} {ds : Finset ℤ} {D : Finset α → Finset α → ℤ} {ν A : ℝ}

/-- Nonempty support supplies the shared grid witness. The bound for the
second coordinate follows from all edge determinants and the initial point. -/
theorem active_supported (geom : Geometry t s sites K j ds D ν A) (hA : 0 ≤ A) :
    ∀ p ∈ t.active s, Paths.Supported sites K j ds D ν (4096 * n * A) p := by
  intro p hp
  obtain ⟨hm, ha⟩ := t.mem_active.mp hp
  obtain ⟨q, hq⟩ := ha.2.2
  obtain ⟨hr, hr', hstrip⟩ := geom.realRoot p hm ha q hq
  obtain ⟨h₀, hcard⟩ := geom.start p hm ha
  have hbound := Grid.coordinate_bound p hA h₀ hstrip (fun i => (geom.edge p hm ha i).1)
  exact ⟨h₀, hcard, fun i => (geom.vertices p hm ha i).1,
    fun i => ⟨(geom.vertices p hm ha i).2, hbound i⟩, ⟨geom.r q, hr, hr', hstrip⟩,
    fun i => (geom.edge p hm ha i).2⟩

/-- Pathwise error times an explicit bound for the normalized active mass.
The number of mesh cells is charged only once, even for paths with 2R steps. -/
theorem weighted_trace_bound (geom : Geometry t s sites K j ds D ν A)
    (hA : 0 ≤ A) (hG : 0 < G) (hmesh : 32 * (|ν| * (4096 * n * A)) ≤ (G : ℝ))
    {C₂ P err : ℝ} (hp : 545 ≤ P) (hc : 0 ≤ C₂) (hc' : C₂ ≤ P ^ (j+1))
    (hg : (G : ℝ) ≤ P ^ (j+1)) (ha : (sites.card : ℝ) ^ K ≤ P)
    (hd : (ds.card : ℝ) ≤ P) (hw : ∀ p ∈ s, t.Active p → ‖t.w p‖ ≤ P ^ n)
    (hreal : (t.actual s).im = 0) (herr : 0 ≤ err)
    (he : ∀ p ∈ s, t.Active p → |((t.samples p).card : ℝ) - t.main p| ≤ err) :
    ‖(C₂ : ℂ) * t.actual s - ((C₂ * t.model s : ℝ) : ℂ)‖ ≤
      P ^ (3 * (j+1) + 5 * n) * err := by
  apply (t.comparison s hc hreal he).trans
  apply mul_le_mul_of_nonneg_right _ herr
  exact Paths.supported_mass_le sites K j ds D hG hmesh (t.active s)
    (active_supported geom hA) (fun p => ‖t.w p‖) C₂ P hp hc hc' hg ha hd
    (fun p h => hw p (t.mem_active.mp h).1 (t.mem_active.mp h).2)

open Filter

/-- A lower bound on each band mass suffices to control the normalizer. -/
theorem product_normalizer {v : ℝ} (hv : 0 < v) (k : ℕ) (V : Fin K → ℝ)
    (hV : ∀ i, v ≤ V i) :
    0 < (∏ i, (k.factorial : ℝ) / V i ^ k) ∧
    (∏ i, (k.factorial : ℝ) / V i ^ k) ≤ (v⁻¹ ^ k * (k.factorial : ℝ)) ^ K := by
  have hpos : ∀ i, 0 < (k.factorial : ℝ) / V i ^ k :=
    fun i => div_pos (by positivity) (pow_pos (hv.trans_le (hV i)) _)
  refine ⟨Finset.prod_pos fun i _ => hpos i, ?_⟩
  calc
    _ ≤ ∏ _i : Fin K, (k.factorial : ℝ) / v ^ k := by
      refine Finset.prod_le_prod₀ (fun i _ => (hpos i).le) fun i _ => ?_
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hv _)
        (pow_le_pow_left₀ hv.le (hV i) _)
    _ = _ := by simp [div_eq_mul_inv, mul_comm]

/-- For fixed K and shift, the total error is at most x^ε times the
single-region error. Neither a mesh nor a bound for the number of paths
is required as an input. The realness condition is imposed on the
normalized arithmetic moment, as in the trace expansion. -/
theorem weighted_trace_subpower {d v ε : ℝ} (hd : 0 ≤ d) (hv : 0 < v)
    (heps : 0 < ε) (K : ℕ) (ν : ℝ) :
    ∀ᶠ x : ℝ in atTop,
    ∀ (t : Trace (Grid.Path (Finset α) (2 * Paths.R x)) β σ)
      (s : Finset (Grid.Path (Finset α) (2 * Paths.R x)))
      (sites : Finset α) (ds : Finset ℤ) (D : Finset α → Finset α → ℤ)
      (V : Fin K → ℝ) (C₂ A err : ℝ),
    Geometry t s sites K (Paths.J x) ds D ν A →
    0 ≤ A → A ≤ Paths.budget d x ^ (Paths.J x + 1) →
    (∀ i, v ≤ V i) →
    C₂ = ∏ i, ((Paths.J x + 1).factorial : ℝ) / V i ^ (Paths.J x + 1) →
    (sites.card : ℝ) ^ K ≤ Paths.budget (d + 1) x →
    (ds.card : ℝ) ≤ Paths.budget (d + 1) x →
    (∀ p ∈ s, t.Active p → ‖t.w p‖ ≤ Paths.budget (d + 1) x ^ (2 * Paths.R x)) →
    ((C₂ : ℂ) * t.actual s).im = 0 → 0 ≤ err →
    (∀ p ∈ s, t.Active p → |((t.samples p).card : ℝ) - t.main p| ≤ err) →
    ‖(C₂ : ℂ) * t.actual s - ((C₂ * t.model s : ℝ) : ℂ)‖ ≤ x ^ ε * err := by
  have hc : 0 < d + 1 := by linarith
  filter_upwards [Paths.envelope_subpower_exp (d + 1) ε hc heps,
    (Paths.budget_tendsto hc).eventually_ge_atTop 545, Paths.eventually_mesh hd ν,
    Paths.eventually_normalizer hc hv K] with x hbudget hp hm hn
  intro t s sites ds D V C₂ A err geom hA hb hV hC hs hd' hw hreal herr he
  obtain ⟨G, hG, hmesh, hg⟩ := hm A hA hb
  obtain ⟨hc₂, hc₂'⟩ := product_normalizer hv (Paths.J x + 1) V hV
  rw [← hC] at hc₂ hc₂'
  have hIm : (t.actual s).im = 0 := by
    simpa [Complex.mul_im, hc₂.ne'] using hreal
  exact (weighted_trace_bound geom hA hG hmesh hp hc₂.le (hc₂'.trans hn)
    hg hs hd' hw hIm herr he).trans (mul_le_mul_of_nonneg_right hbudget herr)

end
end Layers.Supported
