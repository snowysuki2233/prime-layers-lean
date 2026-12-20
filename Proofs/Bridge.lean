import Proofs.Sparse
import Proofs.Powers
import Proofs.Counting

/-!
A conditional implication for one fixed selection of K bands.
The unresolved inputs are data and estimates, NOT axioms. This file does not
show that the data in AnalyticInputs exist for any K. The arbitrary Mellin
arrays make this an interface, not a substitute for constructing the sums.
-/

namespace Layers.Bridge

open ArithmeticFunction Filter Asymptotics MeasureTheory
noncomputable section

def band (x : ℝ) (i r : ℕ) : Prop :=
  let u : ℝ := 16 ^ i * Real.log x ^ (1 / 200 : ℝ)
  Real.exp u < (r : ℝ) ∧ (r : ℝ) ≤ Real.exp (2 * u)

/-- The first K intervals suffice for infinitude. The stronger count in the
draft needs uniformity over all choices of K intervals. -/
def sample (K : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊2*x⌋₊).filter fun n =>
    (x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) ∧
    ∃ (s : Finset ℕ) (q : ℕ), s.card = K ∧ Counting.Valid s q ∧
      n = Counting.value s q ∧ ∃ f : Fin K → ℕ,
        s = Finset.univ.image f ∧ ∀ i, band x i.val (f i)

theorem in_interval {K n : ℕ} {x : ℝ} (hn : n ∈ sample K x) :
    x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
  classical
  exact (Finset.mem_filter.mp hn).2.1

def model (w : ℝ) (n : ℕ) : ℝ :=
  ∏ ℓ ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime,
    if ℓ ∣ n then 0 else (ℓ : ℝ) / (ℓ - 1 : ℝ)

def mainMass (K : ℕ) (b x : ℝ) : ℝ :=
  ∑ n ∈ sample K x, model (Real.log x ^ b) n

def primeMass (K : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ sample K x, vonMangoldt n

/-- Explicit analytic obligations for one fixed K. The boxes require the
second moment on the actual cofactor sums, and the residual requires the
comparison with the actual Mangoldt discrepancy. -/
structure AnalyticInputs (K : ℕ) where
  b : ℝ
  c : ℝ
  hc : 0 < c
  lower : ∀ᶠ x : ℝ in atTop, c * (x / Real.log x) ≤ mainMass K b x
  D : ℝ → Finset ℕ
  μ : Measure ℝ
  w : ℝ → ℕ → ℝ → ℂ
  T : ℝ → ℕ → ℝ → ℂ
  A : ℝ
  B : ℝ
  C : ℝ
  M : ℝ
  W : ℝ
  hB : 0 ≤ B
  hC : 0 ≤ C
  hW : 0 ≤ W
  count : ∀ᶠ x : ℝ in atTop, ((D x).card : ℝ) ≤ M * Real.log x
  boxes : ∀ᶠ x : ℝ in atTop, ∀ d ∈ D x,
    Integrable (w x d) μ ∧ Integrable (fun t => w x d t * T x d t) μ ∧
    (∫ t, ‖w x d t‖ ∂μ) ≤ W * Real.log (Real.log x) ∧
    (∀ᵐ t ∂μ, w x d t ≠ 0 → Sparse.CofactorExpansion x A B C (T x d t))
  residual : (fun x : ℝ => ((primeMass K x - mainMass K b x : ℝ) : ℂ) -
    ∑ d ∈ D x, ∫ t, w x d t * T x d t ∂μ) =o[atTop] (fun x : ℝ => x / Real.log x)

variable {K : ℕ}

theorem discrepancy (a : AnalyticInputs K) :
    (fun x : ℝ => ((primeMass K x - mainMass K a.b x : ℝ) : ℂ)) =o[atTop]
    (fun x : ℝ => x / Real.log x) := by
  have h := a.residual.add (Sparse.typeII_littleO a.D a.μ a.w a.T
    a.A a.B a.C a.M a.W a.hB a.hC a.hW a.count a.boxes)
  apply h.congr' _ (EventuallyEq.refl _ _)
  filter_upwards with x
  exact sub_add_cancel _ _

theorem eventually_mass (a : AnalyticInputs K) :
    ∀ᶠ x : ℝ in atTop, a.c / 2 * (x / Real.log x) ≤ primeMass K x := by
  filter_upwards [a.lower, (discrepancy a).bound (half_pos a.hc),
    eventually_gt_atTop (1 : ℝ)] with x hm he hx
  have hx' := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg
    (show 0 ≤ x / Real.log x by positivity)] at he
  linarith [(abs_le.mp he).1]

theorem fixed_bands_count (a : AnalyticInputs K) :
    ∀ᶠ x : ℝ in atTop,
      a.c / 2 / 4 * (x / Real.log x ^ 2) ≤
        (((sample K x).filter Nat.Prime).card : ℝ) := by
  filter_upwards [eventually_mass a, Powers.eventually_prime_card _ (half_pos a.hc)]
    with x hm hp
  exact hp (sample K x) (fun _ hn => in_interval hn) hm

theorem layer_if (a : AnalyticInputs K) :
    {p : ℕ | p ∈ Counting.layer (K+2) ∧ Squarefree (p-1)}.Infinite := by
  classical
  apply Counting.infinite_squarefree_layer
  intro N
  obtain ⟨x, hx, hm, hp⟩ := ((eventually_gt_atTop (N : ℝ)).and
    ((eventually_mass a).and (Powers.eventually_exists_prime _ (half_pos a.hc)))).exists
  obtain ⟨p, hn, hprime⟩ := hp (sample K x) (fun _ h => in_interval h) hm
  have hnp : (N : ℝ) < p := hx.trans (in_interval hn).1
  obtain ⟨s, q, hcard, hv, he, _⟩ := (Finset.mem_filter.mp hn).2.2
  subst p
  exact ⟨s, q, hcard, hv, hprime, by exact_mod_cast hnp⟩

/-- Conditional. Instantiating the first argument is open in this project. -/
theorem ten_and_above (input : ∀ K : ℕ, 8 ≤ K → Nonempty (AnalyticInputs K))
    (k : ℕ) (hk : 10 ≤ k) : (Counting.layer k).Infinite := by
  obtain ⟨a⟩ := input (k-2) (by omega)
  have h := layer_if a
  rw [Nat.sub_add_cancel (show 2 ≤ k by omega)] at h
  exact h.mono (fun _ hp => hp.1)

end
end Layers.Bridge
