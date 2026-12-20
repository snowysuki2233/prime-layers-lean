import RegDefs
import CountDefs
import DirtyGen
import DirtyDefs

/-!
# Frozen shared definitions for EngineDet (the paper lines 881-958)

Imports the frozen `RegDefs` (sha256 cb2fcd4e...), `CountDefs` (fa53b88b...), `DirtyGen` (dffee1ae...)
and `DirtyDefs` (760cc6d8...) by name, byte for byte. Only definitions and one closed pin proposition
`Engine.DefsPins`; no proofs.

* `Cnu ν z` : the set `𝒞` of line 904, `z` primitive with `(z_1, ν) = 1` (`Int.gcd`, so signs do not matter).
* `gE ν u c v d z` : `g E z` for `g = (u c; v d)` and `E = diag(1, -ν)` (line 904).
* `lineZ p x y` : the chart `P^1(F_p) = F_p ∪ {∞}` at residues, `none = ∞`; `Dirty.lineP p z` is
 `lineZ p z_1 z_2` by `rfl`. The guard `y = 0` keeps the junk inverse `0⁻¹ = 0` of `ZMod p` out.
* `ellP p ν u c = [νc : u] = ker(u, -νc)` (line 913); `ellSL p ν g0` is the same for `g0 ∈ SL_2(ZMod p)`.
* `M1nu L A0 Y ν = {θ ∈ [0,1) : fract(-νθ) ∈ M_1}`, the set `M_ν` of line 889 as a subset of `[0,1)`.
* `cmpNu L A0 Y ν n = ∫_{M_ν} e(θ n) dθ`, Lebesgue measure restricted to `M_ν` (line 889).
* `envNu`, `PsiRawNu`, `PsiCompNu`, `PsiNu` : the kernel `Ψ_ν` of lem:positions (v) (line 920), that is
 (eq:kernel) with `ψ_ν(u) = ψ_1(-u/ν)`, `1_{t = ν(a-b)}` and `∫_{M_ν} e(θ(t - ν(a-b)))`.
 As in `Dirty.env`, `t = det(z,z')/Dd` is integer division, used only under the guard `Dd ∣ det`, and the
 factor `d_0/Dd` is real division, so the common factor is `0` at `Dd = 0` (pinned).
* `uG D G`, `uomG D ω G`, `momentG D AAA R G` : the start vector `u_G` restricted to the list `G`, its
 model-space form and the per-list moment `M_R^{(G)}` (line 958, (eq:modelpath)).
* `Test1r X k G r`, `Test2r X G r` : the bodies of `Dirty.Test1` and `Dirty.Test2` with `grp s` replaced
 by `G` and `rz X s` by `r` (pinned by `Iff.rfl`).
Every statement that uses these assumes `ν ≠ 0`.
-/

namespace Engine

open Reg Count Dirty Matrix

/-- The set `𝒞` of line 904. -/
def Cnu (ν : ℤ) (z : Vec) : Prop := Primitive z ∧ Int.gcd z.1 ν = 1

/-- `g E z` for `g = (u c; v d)`, `E = diag(1, -ν)`. -/
def gE (ν u c v d : ℤ) (z : Vec) : Vec := (u * z.1 - ν * c * z.2, v * z.1 - ν * d * z.2)

/-- The chart of `P^1(F_p)` at residues: `[x : y] = x/y` if `y ≠ 0`, and `∞ = none` if `y = 0`. -/
def lineZ (p : ℕ) (x y : ZMod p) : Option (ZMod p) := if y = 0 then none else some (x * y⁻¹)

/-- `ℓ_p(g) = ker(u, -νc) = [νc : u]`, line 913. -/
def ellP (p : ℕ) (ν u c : ℤ) : Option (ZMod p) := lineP p (ν * c, u)

/-- `ℓ_p(g_0)` for `g_0 ∈ SL_2(F_p)`: the line `[ν g0_{01} : g0_{00}]`. -/
def ellSL (p : ℕ) (ν : ℤ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : Option (ZMod p) :=
  lineZ p ((ν : ZMod p) * g0 0 1) (g0 0 0)

/-- `M_ν = {θ ∈ T : -νθ ∈ M_1}` (line 889), as a subset of `[0,1)`. -/
def M1nu (L A0 Y : ℝ) (ν : ℤ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ M1 L A0 Y}

/-- `∫_{M_ν} e(θ n) dθ`, Lebesgue measure. -/
noncomputable def cmpNu (L A0 Y : ℝ) (ν n : ℤ) : ℂ :=
  ∫ θ in M1nu L A0 Y ν, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

/-- The common factor of `Ψ_ν`: the body of `Dirty.env` with `ψ_1(t/Y)` replaced by
`ψ_ν(t/Y) = ψ_1(-(t/Y)/ν)` (line 889). -/
noncomputable def envNu (k : Kern) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℝ :=
  if (Dd : ℤ) ∣ det z z' then
    k.d0 / Dd * (if k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 then 1 else 0) *
      k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) *
        k.ψ1 (-((((det z z' / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ)))
  else 0

/-- The raw term of `Ψ_ν`: the common factor times `1_{t = ν(a-b)}`. -/
noncomputable def PsiRawNu (k : Kern) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (envNu k ν z z' Dd a b : ℂ) * (if det z z' / Dd = ν * ((a : ℤ) - b) then 1 else 0)

/-- The comparison term of `Ψ_ν`: the common factor times `∫_{M_ν} e(θ(t - ν(a-b))) dθ`. -/
noncomputable def PsiCompNu (k : Kern) (L A0 : ℝ) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (envNu k ν z z' Dd a b : ℂ) * cmpNu L A0 k.Y ν (det z z' / Dd - ν * ((a : ℤ) - b))

/-- `Ψ_ν` of lem:positions (v). -/
noncomputable def PsiNu (k : Kern) (L A0 : ℝ) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  PsiRawNu k ν z z' Dd a b - PsiCompNu k L A0 ν z z' Dd a b

/-- `u_G`, line 958: the part of `bold u` on the states with list `G`. -/
noncomputable def uG (D : Setup) (G : Finset D.S) : RegBasis D → ℂ :=
  fun x => if grp x.1.1 = G then bu D x else 0

/-- `u_{ω,G} = C_G Π_ω δ_{(e_1,G)}`, the part of `u_ω` on the list `G`. -/
noncomputable def uomG (D : Setup) (ω : Omega D) (G : Finset D.S) : State D → ℂ :=
  ∑ s : State D, if pos s = D.root ∧ grp s = G then (C D : ℂ) • (PiOm D ω *ᵥ Pi.single s 1) else 0

/-- `M_R^{(G)} = E_ω ⟨u_{ω,G}, (A_ω A_ω^*)^R u_{ω,G}⟩`, line 958 and (eq:modelpath). -/
noncomputable def momentG (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (R : ℕ)
    (G : Finset D.S) : ℂ :=
  (Fintype.card (Omega D) : ℂ)⁻¹ *
    ∑ ω : Omega D, star (uomG D ω G) ⬝ᵥ ((Aom D AAA ω * (Aom D AAA ω)ᴴ) ^ R *ᵥ uomG D ω G)

/-- The body of `Dirty.Test1` with `grp s` replaced by `G` and `rz X s` by `r`. -/
def Test1r (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) : Prop :=
  ∀ Dd : ℕ, IsOmission X G Dd → k.d0 ≤ Dd → (Dd : ℝ) < 2 * k.d0 →
    ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
      k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r)

/-- The body of `Dirty.Test2` with `grp s` replaced by `G` and `rz X s` by `r`. -/
def Test2r (X : Data) (G : Finset (Site X)) (r : ℝ) : Prop :=
  ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E →
        ∀ Dd Dd' : ℕ, IsOmission X G Dd → IsOmission X G Dd' →
        ∀ y ∈ ZTuples X I (I.max' hI), ∀ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i →
            100 * Real.exp (-(X.w (I.max' hI))) ≤
              dZ ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
                (∏ i, x i : ℕ) * r)

/-- Closed pins.
(1) `Dirty.lineP` is `lineZ` at the residues of the coordinates (`rfl`); `lineZ` at `y = 0` is `∞` for
every `x`, and `lineZ 5 3 2 = 3 · 2⁻¹ = 4`; `ellP` at one point off and one point on `p ∣ u`.
(2) `Test1`, `Test2` are `Test1r`, `Test2r` at `(grp s, rz X s)` (`Iff.rfl`).
(3) `M_{-1} = M_1 = M_ν` at `ν = ±1`, for all real `L, A0, Y` (`M_1` is symmetric under `θ ↦ -θ`).
(4) `gE` at three points (`ν = 5`, `g = (7 2; 3 1)`; `ν = 2`, `g = (3 1; 2 1)` at `e_1` and `(1,1)`).
(5) `Cnu` true at two points (one with negative entries) and false at two (one for each conjunct).
(6) In `SL_2(ZMod 3)` (24 elements), 6 = 3·2 matrices have `ellSL 3 1 g0 = ∞`.
(7) Edges at 0: the common factor `envNu` is `0` at `Dd = 0` and `0` when `Dd ∤ det`; one value with
`Dd ∣ det` that fixes `t = det/Dd` and the sign of `ψ_ν(u) = ψ_1(-u/ν)`; `cmpNu` at `n = 0` is the
Lebesgue measure of `M_ν`; `M_1` and every `M_ν` are measurable. -/
def DefsPins : Prop :=
  (∀ (p : ℕ) (z : Vec), lineP p z = lineZ p (z.1 : ZMod p) (z.2 : ZMod p)) ∧
  (∀ (p : ℕ) (x : ZMod p), lineZ p x 0 = none) ∧ lineZ 5 3 2 = some 4 ∧
  ellP 5 2 7 3 = some 3 ∧ ellP 7 2 7 3 = none ∧
  (∀ (X : Data) (k : Kern) (s : State (setup X)), Test1 X k s ↔ Test1r X k (grp s) (rz X s)) ∧
  (∀ (X : Data) (s : State (setup X)), Test2 X s ↔ Test2r X (grp s) (rz X s)) ∧
  (∀ L A0 Y : ℝ, M1nu L A0 Y (-1) = M1 L A0 Y) ∧
  (∀ L A0 Y : ℝ, M1nu L A0 Y 1 = M1 L A0 Y) ∧
  gE 5 7 2 3 1 (2, 3) = (-16, -9) ∧ gE 2 3 1 2 1 e1 = (3, 2) ∧ gE 2 3 1 2 1 (1, 1) = (1, 0) ∧
  Cnu 2 (1, 1) ∧ Cnu (-3) (-2, 5) ∧ ¬ Cnu 2 (2, 1) ∧ ¬ Cnu 3 (2, 4) ∧
  Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
  (Finset.univ.filter
      (fun g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) => ellSL 3 1 g0 = none)).card = 6 ∧
  (∀ (k : Kern) (ν : ℤ) (z z' : Vec) (a b : ℕ), envNu k ν z z' 0 a b = 0) ∧
  (∀ (k : Kern) (ν : ℤ) (a b : ℕ), envNu k ν (1, 0) (0, 3) 2 a b = 0) ∧
  envNu ⟨1, 2, fun _ => 1, id, fun _ => 0⟩ 2 (1, 0) (0, 6) 2 1 1 = -3 / 2 ∧
  (∀ (L A0 Y : ℝ) (ν : ℤ),
    cmpNu L A0 Y ν 0 = ((MeasureTheory.volume (M1nu L A0 Y ν)).toReal : ℂ)) ∧
  (∀ L A0 Y : ℝ, MeasurableSet (M1 L A0 Y)) ∧
  (∀ (L A0 Y : ℝ) (ν : ℤ), MeasurableSet (M1nu L A0 Y ν))

end Engine
