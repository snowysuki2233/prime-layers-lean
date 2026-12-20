import Proofs.Domain
import Proofs.ActualPaths
import Proofs.Supported

/-!
# Applying the common-root count to the finite path expansions

Hughes's arithmetic sum and model sum use different domains. We identify
them with the two sums of Supported.Trace and use the determinant bound
from the kernel for every contributing path. The final estimate assumes
an error bound for each active path and an upper bound for its weight.
It does not assume any bound on the total number of such paths.
-/

namespace Layers.Trace

open Count Dirty EngineRoot RootDecomp479
open scoped Classical

noncomputable section

variable {X : Data} {k : Kern} {ν : ℤ} {A B T T₀ : ℝ} {R : ℕ}

/-- The sample set and density are exactly those in Ncount and mainN. -/
def data (X : Data) (k : Kern) (ν : ℤ) (R : ℕ) (hA : 0 < A) (hB : 0 < B) :
    Supported.Trace (PathV X R) (ℝ × ℝ × ℝ) Vec where
  w := pathW X k R
  coherent := Coherent X R
  region := Vset X k ν A B R
  samples := fun p => (boxPts A B).filter fun Q =>
    Vcond X k ν A B R p ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∧
      LineCond X ν R p Q
  root := fun Q => ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1)
  μ := MeasureTheory.volume
  density := fun p => A * B / (Real.pi ^ 2 / 6) *
    ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹
  valid := by
    intro p Q hQ
    obtain ⟨hb, hv, hl⟩ := Finset.mem_filter.mp hQ
    refine ⟨?_, Domain.point_mem_rootBox hA hB hb, hv⟩
    intro i j q hi hj
    exact (hl i q hi).symm.trans (hl j q hj)

theorem actual_eq (hA : 0 < A) (hB : 0 < B) (s : Finset (PathV X R)) :
    (data X k ν R hA hB).actual s =
      ∑ p ∈ s, pathW X k R p * (Ncount X k ν A B R p : ℂ) := rfl

theorem model_eq (hA : 0 < A) (hB : 0 < B) (s : Finset (PathV X R)) :
    (data X k ν R hA hB).model s =
      ∑ p ∈ s.filter (Coherent X R), (pathW X k R p).re * mainN X k ν A B R p := rfl

/-- The geometry uses the very same root throughout each path. The
determinant scale only uses the support of the comparison cutoff. -/
def geometry (X : Data) (ν : ℤ) (R : ℕ) (T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hT : 0 ≤ T₀) (hY : 0 < k.Y) (hψ : ∀ x, T₀ < |x| → k.ψ1 x = 0) :
    Supported.Geometry (α := Site X) (n := 2 * R)
      (data X k ν R hA hB) (closedPaths X ν T R) Finset.univ X.K X.J
      (Actual.detLabels k T₀) (Actual.divisor X) (ν : ℝ) (2 * k.d0 * (T₀ * k.Y)) where
  r := fun q => q.2.2
  start := by
    intro p hp ha
    have h := Actual.supported_of_closed (B := B) hA hY hψ hp ha.2.1 ha.2.2
    exact ⟨h.1, h.2.1⟩
  vertices := by
    intro p hp ha i
    have h := Actual.supported_of_closed (B := B) hA hY hψ hp ha.2.1 ha.2.2
    exact ⟨h.2.2.1 i, (h.2.2.2.1 i).1⟩
  realRoot := by
    intro p _ _ q hq
    exact Domain.strip_of_mem (k := k) (ν := ν) (B := B) (p := p) hA hq
  edge := by
    intro p hp ha i
    have h := Actual.supported_of_closed (B := B) hA hY hψ hp ha.2.1 ha.2.2
    exact ⟨Actual.path_det_bound (p := p) hT hY hψ ha.2.1 i, h.2.2.2.2.2 i⟩

/-- The comparison estimate for the original finite sums. The error
uses the mesh size only once, even when a path has many steps. -/
theorem weighted_bound (hA : 0 < A) (hB : 0 < B) (hT : 0 ≤ T₀) (hY : 0 < k.Y)
    (hd₀ : 0 ≤ k.d0) (hψ : ∀ x, T₀ < |x| → k.ψ1 x = 0)
    {G : ℕ} {P err : ℝ} (hG : 0 < G)
    (hmesh : 32 * (|(ν : ℝ)| * (4096 * ((2 * R : ℕ) : ℝ) *
      (2 * k.d0 * (T₀ * k.Y)))) ≤ (G : ℝ))
    (hp : 545 ≤ P) (hc : Reg.C (setup X) ^ 2 ≤ P ^ (X.J + 1))
    (hg : (G : ℝ) ≤ P ^ (X.J + 1))
    (ha : ((Finset.univ : Finset (Site X)).card : ℝ) ^ X.K ≤ P)
    (hd : 2 * (T₀ * k.Y) + 1 ≤ P)
    (hw : ∀ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤ P ^ (2 * R))
    (hreal : (((Reg.C (setup X) ^ 2 : ℝ) : ℂ) *
      ∑ p ∈ closedPaths X ν T R, pathW X k R p * (Ncount X k ν A B R p : ℂ)).im = 0)
    (herr : 0 ≤ err)
    (he : ∀ p ∈ closedPaths X ν T R, Coherent X R p → pathW X k R p ≠ 0 →
      (Vset X k ν A B R p).Nonempty →
      |(Ncount X k ν A B R p : ℝ) - mainN X k ν A B R p| ≤ err) :
    ‖((Reg.C (setup X) ^ 2 : ℝ) : ℂ) *
      (∑ p ∈ closedPaths X ν T R, pathW X k R p * (Ncount X k ν A B R p : ℂ)) -
      ((Reg.C (setup X) ^ 2 * ∑ p ∈ (closedPaths X ν T R).filter (Coherent X R),
        (pathW X k R p).re * mainN X k ν A B R p : ℝ) : ℂ)‖ ≤
      P ^ (3 * (X.J + 1) + 5 * (2 * R)) * err := by
  by_cases hzero : Reg.C (setup X) ^ 2 = 0
  · have hpos : 0 ≤ P := by linarith
    simp only [hzero, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (pow_nonneg hpos _) herr
  have hr : ((data X k ν R hA hB).actual (closedPaths X ν T R)).im = 0 := by
    rw [actual_eq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hreal
    exact (mul_eq_zero.mp hreal).resolve_left hzero
  have hdet := (Actual.detLabels_card hY.le hT).trans hd
  exact Supported.weighted_trace_bound (geometry X ν R T hA hB hT hY hψ)
    (by positivity) hG hmesh hp (sq_nonneg _) hc hg ha hdet
    (fun p h _ => hw p h) hr herr (fun p h a => he p h a.1 a.2.1 a.2.2)

/-- Each diagonal entry of the Hermitian matrix power is real. -/
theorem moment_real (X : Data) (k : Kern) (L A₀ : ℝ) (ν : ℤ) (A B : ℝ) (R : ℕ) :
    (momentA X k L A₀ ν A B R).im = 0 := by
  have h := (Matrix.isHermitian_mul_conjTranspose_self (AAnu X k L A₀ ν A B)).pow R
  rw [momentA, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  have hdiag := congrArg Complex.im (h.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at hdiag
  linarith

/-- The two expansion identities are the arithmetic and model inputs
of Hughes's path comparison. Only active mass is charged here. -/
theorem moment_compare {L A₀ err mass : ℝ} {Xf : ℝ → ℝ → ℝ → Data}
    (hA : 0 < A) (hB : 0 < B) (herr : 0 ≤ err)
    (hAr : momentA X k L A₀ ν A B R = ((Reg.C (setup X) ^ 2 : ℝ) : ℂ) *
      ∑ p ∈ closedPaths X ν T R, pathW X k R p * (Ncount X k ν A B R p : ℂ))
    (hMo : (∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R) =
      Reg.C (setup X) ^ 2 * ∑ p ∈ (closedPaths X ν T R).filter (Coherent X R),
        (pathW X k R p).re * (∏ u ∈ sitesOf X R p, ((val u : ℝ) + 1)⁻¹) *
          (MeasureTheory.volume (Vset X k ν A B R p)).toReal)
    (hmass : Reg.C (setup X) ^ 2 *
      ∑ p ∈ (data X k ν R hA hB).active (closedPaths X ν T R), ‖pathW X k R p‖ ≤ mass)
    (he : ∀ p ∈ closedPaths X ν T R, Coherent X R p → pathW X k R p ≠ 0 →
      (Vset X k ν A B R p).Nonempty →
      |(Ncount X k ν A B R p : ℝ) - mainN X k ν A B R p| ≤ A * B * err) :
    ‖momentA X k L A₀ ν A B R -
      ((A * B / (Real.pi ^ 2 / 6) *
        ∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R : ℝ) : ℂ)‖ ≤
      A * B * (mass * err) := by
  let t := data X k ν R hA hB
  let s := closedPaths X ν T R
  have hm : A * B / (Real.pi ^ 2 / 6) *
      (∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R) = Reg.C (setup X) ^ 2 * t.model s := by
    rw [hMo, mul_left_comm, Finset.mul_sum]
    apply congrArg (Reg.C (setup X) ^ 2 * ·)
    rw [model_eq]
    apply Finset.sum_congr rfl
    intro p _
    unfold mainN
    ring
  have hh := moment_real X k L A₀ ν A B R
  rw [hAr] at hh
  rw [hAr, hm]
  by_cases hz : Reg.C (setup X) ^ 2 = 0
  · rw [hz, Complex.ofReal_zero, zero_mul, zero_mul, Complex.ofReal_zero, sub_zero, norm_zero]
    rw [hz, zero_mul] at hmass
    positivity
  have hr : (t.actual s).im = 0 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hz
  have h := t.comparison s (sq_nonneg (Reg.C (setup X))) hr (err := A * B * err)
    (fun p hp a => he p hp a.1 a.2.1 a.2.2)
  exact h.trans ((mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ A * B * err)).trans_eq
    (by ring))

open Filter

/-- Uniformly in the bands and kernel at this scale, the loss from
combining the individual local errors is at most x to any fixed positive
power. The local estimate only needs moduli in this same range. -/
theorem moment_subpower (K : ℕ) (ν : ℤ) {v T₀ ηm ψm ε : ℝ}
    (hv : 0 < v) (hT : 0 ≤ T₀) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (X : Data) (k : Kern) (A B T L A₀ err : ℝ)
      (Xf : ℝ → ℝ → ℝ → Data),
      X.K = K → X.J = Paths.J x → 0 < A → 0 < B → 0 < k.Y → k.Y ≤ Paths.budget K x →
      0 ≤ k.d0 → k.d0 ≤ Paths.budget K x ^ X.J →
      (∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Paths.budget 1 x) → (∀ i, v ≤ Vb X i) →
      k.cmp = cmpM1 L A₀ k.Y → (∀ t, |k.η t| ≤ ηm) → (∀ t, |k.ψ1 t| ≤ ψm) →
      (∀ t, T₀ < |t| → k.ψ1 t = 0) → 0 ≤ err →
      momentA X k L A₀ ν A B (Paths.R x) = ((Reg.C (setup X) ^ 2 : ℝ) : ℂ) *
        (∑ p ∈ closedPaths X ν T (Paths.R x),
          pathW X k (Paths.R x) p * (Ncount X k ν A B (Paths.R x) p : ℂ)) →
      (∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k (Paths.R x)) =
        Reg.C (setup X) ^ 2 *
        (∑ p ∈ (closedPaths X ν T (Paths.R x)).filter (Coherent X (Paths.R x)),
          (pathW X k (Paths.R x) p).re *
          (∏ u ∈ sitesOf X (Paths.R x) p, ((val u : ℝ) + 1)⁻¹) *
          (MeasureTheory.volume (Vset X k ν A B (Paths.R x) p)).toReal) →
      (∀ p ∈ closedPaths X ν T (Paths.R x), Coherent X (Paths.R x) p →
        pathW X k (Paths.R x) p ≠ 0 → (Vset X k ν A B (Paths.R x) p).Nonempty →
        (modulus (primesOf X (Paths.R x) p) : ℝ) ≤ x ^ ε →
        |(Ncount X k ν A B (Paths.R x) p : ℝ) - mainN X k ν A B (Paths.R x) p| ≤
          A * B * err) →
      ‖momentA X k L A₀ ν A B (Paths.R x) -
        ((A * B / (Real.pi ^ 2 / 6) *
          ∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k (Paths.R x) : ℝ) : ℂ)‖ ≤
        A * B * (x ^ ε * err) := by
  filter_upwards [Actual.actual_u3 K ν (ηm := ηm) (ψm := ψm) hv hT he] with x hu
  intro X k A B T L A₀ err Xf hK hJ hA hB hY hYu hd hdu hb hV hc hη hψ hs herr hAr hMo hl
  let t := data X k ν (Paths.R x) hA hB
  let s := closedPaths X ν T (Paths.R x)
  obtain ⟨hm, hm'⟩ := hu X k A B T L A₀ (t.active s) hK hJ hA hY hYu hd hdu hb hV
    hc hη hψ hs (by
      intro p hp
      obtain ⟨hp', _, hw, hr⟩ := t.mem_active.mp hp
      exact ⟨hp', hw, hr⟩)
  apply moment_compare hA hB herr hAr hMo hm
  intro p hp hco hw hr
  exact hl p hp hco hw hr (hm' p (t.mem_active.mpr ⟨hp, hco, hw, hr⟩))

end

end Layers.Trace
