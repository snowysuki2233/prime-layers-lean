import EngineDefs

/-!
# Frozen shared definitions for Root (the paper lines 928-1006)

Imports the frozen `EngineDefs` (and through it `RegDefs`, `CountDefs`, `DirtyGen`, `DirtyDefs`) by name,
byte for byte. Only definitions; no proofs.

The arithmetic side uses only the fields `K`, `J`, `band`, `w` of `X : Dirty.Data`; its `ρ`, `Zz`, `W` are
not used. Here `A` stands for `d_0 Y M` and `B` for `N'` (line 928).
-/

namespace EngineRoot

open Reg Count Dirty Engine Matrix

open Classical in
/-- The primitive integer vectors of `𝒲' = [A, 16A] × [B, 2B]` (line 928). -/
noncomputable def boxPts (A B : ℝ) : Finset Vec :=
  ((Finset.Icc ⌈A⌉ ⌊16 * A⌋) ×ˢ (Finset.Icc ⌈B⌉ ⌊2 * B⌋)).filter Primitive

/-- Arithmetic states `(P, G)` (line 928): `P ∈ 𝒲'` primitive, `G` a list with `J + 1` primes in each band,
all dividing `P_1`. -/
abbrev AState (X : Data) (A B : ℝ) : Type :=
  {x : {P : Vec // P ∈ boxPts A B} × Finset (Site X) //
    IsG (setup X) x.2 ∧ ∀ q ∈ x.2, ((val q : ℕ) : ℤ) ∣ x.1.1.1}

open Classical in
noncomputable instance instFintypeAState (X : Data) (A B : ℝ) : Fintype (AState X A B) :=
  Subtype.fintype _

/-- The position of an arithmetic state. -/
def posA {X : Data} {A B : ℝ} (x : AState X A B) : Vec := x.1.1.1

/-- The list of an arithmetic state. -/
def grpA {X : Data} {A B : ℝ} (x : AState X A B) : Finset (Site X) := x.1.2

/-- Joined lists (line 661): `|G_i ∩ G'_i| = J` for every band. -/
def JoinedG (X : Data) (G G' : Finset (Site X)) : Prop :=
  ∀ i : Fin X.K, ((G ∩ G').filter (fun q => q.1 = i)).card = X.J

/-- `D = ∏ (G ∩ G')`, `a = ∏ (G' \ G)`, `b = ∏ (G \ G')` (line 661), for lists. -/
noncomputable def DprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G ∩ G', val (X := X) q

noncomputable def aprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G' \ G, val (X := X) q

noncomputable def bprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G \ G', val (X := X) q

/-- Goodness of `(P, G)` (line 928): the two tests hold at `r_P = -ν c_P / P_1` (line 904), for a
completion `P_1 d_P - P_2 c_P = 1`. The tests depend only on `r_P` modulo 1. -/
def GoodA (X : Data) (k : Kern) (ν : ℤ) (P : Vec) (G : Finset (Site X)) : Prop :=
  ∃ cP dP : ℤ, P.1 * dP - P.2 * cP = 1 ∧
    Test1r X k G (-(ν : ℝ) * cP / P.1) ∧ Test2r X G (-(ν : ℝ) * cP / P.1)

/-- The factor `∏_i (V_i (J+1))^{-1}` of line 930 and (eq:A). -/
noncomputable def edgeC (X : Data) : ℝ := ∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹

open Classical in
/-- `𝒦^raw` (line 930). -/
noncomputable def kNuRaw (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℂ :=
  if JoinedG X (grpA x) (grpA y) then
    (edgeC X : ℂ) * PsiRawNu k ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
      (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
  else 0

open Classical in
/-- `𝒦^comp` (line 930). -/
noncomputable def kNuComp (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℂ :=
  if JoinedG X (grpA x) (grpA y) then
    (edgeC X : ℂ) * PsiCompNu k L A0 ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
      (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
  else 0

/-- `𝒦 = 𝒦^raw - 𝒦^comp` (line 930), as a matrix on arithmetic states. -/
noncomputable def KK (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) :
    Matrix (AState X A B) (AState X A B) ℂ :=
  fun x y => kNuRaw X k ν A B x y - kNuComp X k L A0 ν A B x y

open Classical in
/-- The indicator `1 - 1_good(x) 1_good(y)` of (eq:rootedge). -/
noncomputable def badPair (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℝ :=
  if GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) then 0 else 1

open Classical in
/-- `𝒜 = 1_good 𝒦 1_good` (line 930). -/
noncomputable def AAnu (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) :
    Matrix (AState X A B) (AState X A B) ℂ :=
  fun x y =>
    if GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) then KK X k L A0 ν A B x y else 0

/-- The left side of (eq:rootmoment): `∑_{(P,G)} C_*^2 [(𝒜𝒜^*)^R]_{(P,G),(P,G)}`. -/
noncomputable def momentA (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (R : ℕ) : ℂ :=
  ((C (setup X) ^ 2 : ℝ) : ℂ) *
    ∑ x : AState X A B, ((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R) x x

/-- The left side of (eq:rootedge) for a kernel `κ` (`kNuRaw` or `kNuComp`). -/
noncomputable def edgeMass (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ)
    (κ : AState X A B → AState X A B → ℂ) : ℝ :=
  C (setup X) ^ 2 * ∑ x : AState X A B, ∑ y : AState X A B, ‖κ x y‖ * badPair X k ν A B x y

/-- `g E z` at the real root `(u, v, r) = (A s, B t_0, r)` (line 958): by lem:positions (ii),
`(u τ(z), v τ(z) - ν z_2 / u)` with `τ(z) = z_1 - ν r z_2`. -/
noncomputable def gEr (ν : ℤ) (A B s t0 r : ℝ) (z : Vec) : ℝ × ℝ :=
  (A * s * tau ((ν : ℝ) * r) z, B * t0 * tau ((ν : ℝ) * r) z - (ν : ℝ) * (z.2 : ℝ) / (A * s))

open Classical in
/-- The position set `𝒵` at a real root (line 958): `z ∈ 𝒞`, `|z_1|, |z_2| ≤ T` and `g E z ∈ 𝒲'`, where
`T` stands for `C_pos R d_0 Y`. -/
noncomputable def Zset (ν : ℤ) (A B T s t0 r : ℝ) : Finset Vec :=
  ((Finset.Icc (-⌊T⌋) ⌊T⌋) ×ˢ (Finset.Icc (-⌊T⌋) ⌊T⌋)).filter (fun z =>
    Cnu ν z ∧ A ≤ (gEr ν A B s t0 r z).1 ∧ (gEr ν A B s t0 r z).1 ≤ 16 * A ∧
      B ≤ (gEr ν A B s t0 r z).2 ∧ (gEr ν A B s t0 r z).2 ≤ 2 * B)

/-- `Xr` is the model data at the real root `(s, t_0, r)`: the bands of `X`, `ρ = ν r`, positions `Zset`,
and any companion choice. -/
def IsRootData (X : Data) (ν : ℤ) (A B T s t0 r : ℝ) (Xr : Data) : Prop :=
  ∃ (Z : PositionSet ((ν : ℝ) * r)) (W : CompanionChoice Z),
    Z.points = Zset ν A B T s t0 r ∧ Xr = ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩

/-- `∑_G Re M_R^{(G)}` for the paper's model matrix (line 1008). -/
noncomputable def sumG (X : Data) (k : Kern) (R : ℕ) : ℝ :=
  ∑ G ∈ Finset.univ.filter (IsG (setup X)),
    (momentG (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R G).re

/-- The box of real roots, `[1,16] × [1,2] × [0,1)` (line 958). -/
def rootBox : Set (ℝ × ℝ × ℝ) := Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ Set.Ico 0 1

end EngineRoot
