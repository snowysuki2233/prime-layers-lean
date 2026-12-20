import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen PathMass; source/hypothesis/edge map and proof price: REPORT479.md. -/
def PathMass : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (T L A0 ηm ψm v0 Pmax : ℝ) (R : ℕ),
    k.cmp = cmpM1 L A0 k.Y → (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) →
    0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ Pmax → (∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) → 0 ≤ T →
    C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤
      massExpl X.K X.J R v0 Pmax T ηm ψm

end RootDecomp479
