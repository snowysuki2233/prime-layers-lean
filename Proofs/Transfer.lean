import Proofs.Trace
import Proofs.Moments

/-!
# From a per-region error and a model moment to the arithmetic trace

Here we require explicit power savings in a single-region estimate, the two
expansions and the pointwise model moment. The proof pays for the total
path mass with 1/72000 and derives the exponent 16/5, including rounding.
-/

namespace Layers.Transfer
open Filter Count Dirty EngineRoot RootDecomp479 MeasureTheory
open scoped Classical
noncomputable section

def rhs (K : ℕ) (M x : ℝ) : ℝ :=
  let L := Real.log x
  M * (L ^ ((1/100 : ℝ) - 5) +
    Real.sqrt ((Paths.R x : ℝ) * (((Paths.J x : ℝ) + 1) ^ K)⁻¹) +
    L ^ ((K : ℝ) + 3 * 5 + 1) * Real.exp (L ^ (1/200 : ℝ)) ^ (-(1/20 : ℝ)))

theorem finite_box : volume rootBox < ⊤ := by
  let bigger : Set (ℝ × ℝ × ℝ) := Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ Set.Icc 0 1
  have h : rootBox ⊆ bigger := Set.prod_mono_right (Set.prod_mono_right Set.Ico_subset_Icc_self)
  have hc : IsCompact bigger := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact lt_of_le_of_lt (measure_mono h) hc.measure_lt_top

/-- All large x, on the original arithmetic matrix, with the explicitly
stated hypotheses. No global path count is assumed. -/
theorem trace_decay (K : ℕ) (ν : ℤ) {v T₀ ηm ψm : ℝ} (M : ℝ) (hk : 8 ≤ K)
    (hv : 0 < v) (hT : 0 ≤ T₀) (hM : 0 ≤ M) :
    ∀ᶠ x : ℝ in atTop, ∀ (X : Data) (k : Kern) (A B T : ℝ)
      (Xf : ℝ → ℝ → ℝ → Data),
      X.K = K → X.J = Paths.J x → 0 < A → 0 < B → 0 < k.Y → k.Y ≤ Paths.budget K x →
      0 ≤ k.d0 → k.d0 ≤ Paths.budget K x ^ X.J →
      (∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Paths.budget 1 x) → (∀ i, v ≤ Vb X i) →
      k.cmp = cmpM1 (Real.log x) 5 k.Y → (∀ t, |k.η t| ≤ ηm) → (∀ t, |k.ψ1 t| ≤ ψm) →
      (∀ t, T₀ < |t| → k.ψ1 t = 0) →
      momentA X k (Real.log x) 5 ν A B (Paths.R x) = ((Reg.C (setup X) ^ 2 : ℝ) : ℂ) *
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
        (modulus (primesOf X (Paths.R x) p) : ℝ) ≤ x ^ (1 / 72000 : ℝ) →
        |(Ncount X k ν A B (Paths.R x) p : ℝ) - mainN X k ν A B (Paths.R x) p| ≤
          A * B * x ^ (-(1 / 3700 : ℝ))) →
      (∀ q ∈ rootBox, ‖sumG (Xf q.1 q.2.1 q.2.2) k (Paths.R x)‖ ≤
        rhs K M x ^ (2 * Paths.R x)) →
      ‖momentA X k (Real.log x) 5 ν A B (Paths.R x)‖ ≤
        (1 + volume.real rootBox / (Real.pi ^ 2 / 6)) * (A * B) *
          Real.log x ^ (-(2 * (Paths.R x : ℝ) * (16 / 5))) := by
  filter_upwards [Trace.moment_subpower K ν (ηm := ηm) (ψm := ψm) hv hT
      (show (0 : ℝ) < 1/72000 by norm_num),
      Real.tendsto_log_atTop.eventually (Moments.budget K hk M), eventually_gt_atTop (1 : ℝ)]
    with x htrace hbgt hx
  intro X k A B T Xf hK hJ hA hB hY hYu hd hdu hb hV hc hη hψ hs hAr hMo hl hg
  have hx0 := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have h := htrace X k A B T (Real.log x) 5 (x ^ (-(1 / 3700 : ℝ))) Xf hK hJ
    hA hB hY hYu hd hdu hb hV hc hη hψ hs (by positivity) hAr hMo (by
      intro p hp hp' hn he hh
      simpa only [mul_assoc] using hl p hp hp' hn he hh)
  let Z := Real.log x ^ (-(2 * (Paths.R x : ℝ) * (16 / 5)))
  have hp : x ^ (1/72000 : ℝ) * x ^ (-(1/3700 : ℝ)) ≤ Z := by
    rw [← Real.rpow_add hx0]
    apply le_trans (Real.rpow_le_rpow_of_exponent_le hx.le
      (show (1/72000 : ℝ) + -(1/3700 : ℝ) ≤ -(1/4000 : ℝ) by norm_num))
    have he := hbgt.2.2.2.2.2
    rw [Real.exp_log hx0] at he
    exact he
  have hpow : rhs K M x ^ (2 * Paths.R x) ≤ Z := by
    have hnn : 0 ≤ rhs K M x := by unfold rhs; dsimp; positivity
    have hle : rhs K M x ≤ Real.log x ^ (-(16/5 : ℝ)) := hbgt.2.2.2.2.1
    apply le_trans (pow_le_pow_left₀ hnn hle (2 * Paths.R x))
    unfold Z
    rw [← Real.rpow_mul_natCast hL.le]
    push_cast
    exact le_of_eq (congrArg ((Real.log x) ^ ·) (by ring : -(16/5 : ℝ) *
      (2 * Paths.R x) = -(2 * (Paths.R x : ℝ) * (16 / 5))))
  have hi := norm_setIntegral_le_of_norm_le_const
    (f := fun q : ℝ × ℝ × ℝ => sumG (Xf q.1 q.2.1 q.2.2) k (Paths.R x))
    finite_box (fun q hq => (hg q hq).trans hpow)
  have hab : 0 ≤ A * B := by positivity
  have hdiv : 0 ≤ A * B / (Real.pi ^ 2 / 6) := by positivity
  have hh := norm_le_norm_sub_add (momentA X k (Real.log x) 5 ν A B (Paths.R x))
    ((A * B / (Real.pi ^ 2 / 6) *
        ∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k (Paths.R x) : ℝ) : ℂ)
  apply le_trans hh
  rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg hdiv]
  apply (add_le_add (h.trans (mul_le_mul_of_nonneg_left hp hab))
    (mul_le_mul_of_nonneg_left hi hdiv)).trans
  unfold Z
  exact le_of_eq (by ring)

end
end Layers.Transfer
