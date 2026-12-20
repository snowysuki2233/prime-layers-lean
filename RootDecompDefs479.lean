import RootDefs

/-! Shared definitions for the decomposition of EngineRoot.R, unit.
Imports only the inherited RootDefs chain. No new mathematical object is defined in
any statement file. RootSet, used only in ClassPartition, is inherited separately.
Path conventions retain n24/n43-n46; all pins below are conclusions, not assumptions.
-/

namespace RootDecomp479

open Reg Count Dirty Engine EngineRoot Matrix

/-- The integer points `z` with `|z_1|, |z_2| ≤ T` (the box used by `Zset`). -/
noncomputable def boxT (T : ℝ) : Finset Vec :=
  (Finset.Icc (-⌊T⌋) ⌊T⌋) ×ˢ (Finset.Icc (-⌊T⌋) ⌊T⌋)

/-- Canonical companion: `det z (wc z) = gcd(z_1, z_2)`, which is `1` for primitive `z`. -/
def wc (z : Vec) : Vec := (-(Int.gcdB z.1 z.2), Int.gcdA z.1 z.2)

/-- `ρ_j(r) = τ(w_j)/τ(z_j)`, `τ = tau (ν r)`, `w_j = wc z_j` (line 977). -/
noncomputable def rhoR (ν : ℤ) (r : ℝ) (z : Vec) : ℝ :=
  tau ((ν : ℝ) * r) (wc z) / tau ((ν : ℝ) * r) z

open Classical in
/-- The admissible vertices of a path: `z ∈ 𝒞`, `|z| ≤ T`, `G` a list (line 977). -/
noncomputable def nodeSet (X : Data) (ν : ℤ) (T : ℝ) : Finset (Vec × Finset (Site X)) :=
  ((boxT T).filter (Cnu ν)) ×ˢ (Finset.univ.filter (IsG (setup X)))

/-- Sequences `((z_j, G_j))_{0 ≤ j ≤ 2R}`. -/
abbrev PathV (X : Data) (R : ℕ) : Type := Fin (2 * R + 1) → Vec × Finset (Site X)

open Classical in
/-- Closed paths of length `2R` (line 979): `z_0 = e_1`, `(z_{2R}, G_{2R}) = (z_0, G_0)`, every vertex in
`nodeSet`, consecutive lists joined. -/
noncomputable def closedPaths (X : Data) (ν : ℤ) (T : ℝ) (R : ℕ) : Finset (PathV X R) :=
  (Fintype.piFinset (fun _ => nodeSet X ν T)).filter (fun p =>
    (p 0).1 = e1 ∧ p (Fin.last (2 * R)) = p 0 ∧
      ∀ j : Fin (2 * R), JoinedG X (p j.castSucc).2 (p j.succ).2)

/-- One step `(z, G) → (z', G')`: `∏_i (V_i (J+1))^{-1} Ψ(z, z'; D, a, b)` (line 977). -/
noncomputable def stepW (X : Data) (k : Kern) (z z' : Vec) (G G' : Finset (Site X)) : ℂ :=
  (edgeC X : ℂ) * Psi k z z' (DprodG X G G') (aprodG X G G') (bprodG X G G')

/-- `w(𝔭)` (line 977): even steps `𝒜(x_j, x_{j+1})`, odd steps `𝒜^*(x_j, x_{j+1}) = conj 𝒜(x_{j+1}, x_j)`. -/
noncomputable def pathW (X : Data) (k : Kern) (R : ℕ) (p : PathV X R) : ℂ :=
  ∏ j : Fin (2 * R),
    if (j : ℕ) % 2 = 0 then
      stepW X k (p j.castSucc).1 (p j.succ).1 (p j.castSucc).2 (p j.succ).2
    else
      star (stepW X k (p j.succ).1 (p j.castSucc).1 (p j.succ).2 (p j.castSucc).2)

/-- `S(𝔭)`, the sites of the lists of the path. -/
noncomputable def sitesOf (X : Data) (R : ℕ) (p : PathV X R) : Finset (Site X) :=
  Finset.univ.biUnion (fun j => (p j).2)

/-- Coherence (line 977), per site: the lines `[z_j]_q` with `q ∈ G_j` coincide. -/
def Coherent (X : Data) (R : ℕ) (p : PathV X R) : Prop :=
  ∀ (j j' : Fin (2 * R + 1)) (q : Site X), q ∈ (p j).2 → q ∈ (p j').2 →
    lineP (val q) (p j).1 = lineP (val q) (p j').1

/-- `Q ∈ 𝒲' = [A, 16A] × [B, 2B]`, for a real point. -/
def InW (A B : ℝ) (Q : ℝ × ℝ) : Prop := A ≤ Q.1 ∧ Q.1 ≤ 16 * A ∧ B ≤ Q.2 ∧ Q.2 ≤ 2 * B

/-- The conditions of `𝒱(𝔭)` at `q = (s, t_0, r)` (line 977): `g E z_j ∈ 𝒲'` and `(z_j, G_j)` good at
`ρ_j(r)`, for all `j`. -/
def Vcond (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R) (q : ℝ × ℝ × ℝ) : Prop :=
  ∀ j : Fin (2 * R + 1),
    InW A B (gEr ν A B q.1 q.2.1 q.2.2 (p j).1) ∧
      Test1r X k (p j).2 (rhoR ν q.2.2 (p j).1) ∧ Test2r X (p j).2 (rhoR ν q.2.2 (p j).1)

/-- `𝒱(𝔭) ⊆ [1,16] × [1,2] × [0,1)` (line 977). -/
def Vset (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ rootBox ∧ Vcond X k ν A B R p q}

/-- The completion `c` of `Q = (u, v)` (line 904): for coprime `u ≥ 1`, `0 ≤ c < u` and
`u d - c v = 1` for some integer `d`. Junk elsewhere. -/
def cOf (Q : Vec) : ℤ := (-(Int.gcdB Q.1 Q.2)) % Q.1

/-- The prescribed lines (line 984, by lem:positions (iv)): `ℓ_q(g) = [z_j]_q` for every `q ∈ G_j`. -/
def LineCond (X : Data) (ν : ℤ) (R : ℕ) (p : PathV X R) (Q : Vec) : Prop :=
  ∀ j : Fin (2 * R + 1), ∀ q ∈ (p j).2, ellP (val q) ν Q.1 (cOf Q) = lineP (val q) (p j).1

open Classical in
/-- `N(𝔭)` (line 984): the coprime `(u, v)` with `(u/A, v/B, c/u) ∈ 𝒱(𝔭)` and the prescribed lines. -/
noncomputable def Ncount (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R) : ℕ :=
  ((boxPts A B).filter (fun Q =>
    Vcond X k ν A B R p ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∧
      LineCond X ν R p Q)).card

/-- The main term of `N(𝔭)` (line 996): `A B / ζ(2) · ∏_{q ∈ S(𝔭)} (q+1)^{-1} · vol 𝒱(𝔭)`. -/
noncomputable def mainN (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R) : ℝ :=
  A * B / (Real.pi ^ 2 / 6) * (∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹) *
    (MeasureTheory.volume (Vset X k ν A B R p)).toReal

/-- Line 960 at size `T`: every sequence `z_0 = e_1, …, z_n` with `1 ≤ n ≤ 2R`, first coordinates
`(g E z_j)_1 ∈ [A, 16A]` at a real root, and a nonzero kernel factor on every step (in either
orientation, for the steps of `𝒜^*`) has `|z_j| ≤ T`. -/
def PathBoundAt (ν : ℤ) (k : Kern) (A B T : ℝ) (R : ℕ) : Prop :=
  ∀ (s t0 r : ℝ) (n : ℕ) (z : ℕ → Vec) (Dd a b : ℕ → ℕ),
    1 ≤ s → s ≤ 16 → 0 ≤ r → r < 1 → 1 ≤ n → n ≤ 2 * R → z 0 = e1 →
    (∀ j ≤ n, A ≤ (gEr ν A B s t0 r (z j)).1 ∧ (gEr ν A B s t0 r (z j)).1 ≤ 16 * A) →
    (∀ j < n, env k (z j) (z (j + 1)) (Dd j) (a j) (b j) ≠ 0 ∨
      env k (z (j + 1)) (z j) (Dd j) (a j) (b j) ≠ 0) →
    ∀ j ≤ n, |((z j).1 : ℝ)| ≤ T ∧ |((z j).2 : ℝ)| ≤ T

/-- The number of slabs `[k/M, (k+1)/M)` on which `1_{𝒱(𝔭)}` can fail to be a product set (line 994):
`(2R+1)` positions, multipliers `|n| ≤ Nmax`, `K+1` thresholds, `≤ 2(256|ν||n|+1)` breakpoints each,
plus `4` slabs at the ends of the interval `{r : τ_j(r) ∈ [1/16, 16] ∀ j}`. -/
def nbBound (ν : ℤ) (K R Nmax : ℕ) : ℕ :=
  (2 * R + 1) * ((2 * Nmax + 1) * (K + 1) * (2 * (256 * ν.natAbs * Nmax + 1))) + 4

/-- The per-path error of the slab count (lines 994-996), divided by `A B`, for `M` slabs, `S ≤ Smax`,
`|z_{j,2}| ≤ Z2` and at most `NB` boundary slabs; `C0` is the constant of the class count. -/
noncomputable def slabErr (C0 A B Smax Z2 : ℝ) (M NB : ℕ) (ν : ℤ) : ℝ :=
  2 * M * C0 * Smax ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) +
    4 * (4096 * |(ν : ℝ)| * Z2 / M) +
    60 * (512 * |(ν : ℝ)| * Z2 / M + 16 * |(ν : ℝ)| * Z2 / (A * B)) +
    16 * (4096 * |(ν : ℝ)| * Z2 / M) * (512 * |(ν : ℝ)| * Z2 / M + 16 * |(ν : ℝ)| * Z2 / (A * B)) +
    15 * NB / M

/-- The explicit absolute path mass bound (U3): `C_*^2 (#box · #lists)^{2R+1} (edge · 2 η_m^2 ψ_m)^{2R}`
with `V_i ≥ v0`, at most `K·Pmax` sites, `T` the size of the box. -/
noncomputable def massExpl (K J R : ℕ) (v0 Pmax T ηm ψm : ℝ) : ℝ :=
  (v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ)) ^ K *
    ((2 * T + 1) ^ 2 * (K * Pmax) ^ (K * (J + 1))) ^ (2 * R + 1) *
      (v0⁻¹ ^ K * (2 * ηm ^ 2 * ψm)) ^ (2 * R)

/-- The actual primes appearing on a path; distinct from sites when bands overlap. -/
noncomputable def primesOf (X : Data) (R : ℕ) (p : PathV X R) : Finset ℕ :=
  (sitesOf X R p).image val

/-- A common line chosen at an occurrence. Under coherence and injectivity of site values
this equals the line at every occurrence of the prime. Junk at primes not used. -/
noncomputable def lambdaOf (X : Data) (R : ℕ) (p : PathV X R) (q : ℕ) : Option (ZMod q) := by
  classical
  exact if h : ∃ j : Fin (2 * R + 1), ∃ t ∈ (p j).2, val t = q then
    lineP q (p (Classical.choose h)).1 else none

/-- Squarefree modulus once every member of Sp is prime. Empty product is one. -/
def modulus (Sp : Finset ℕ) : ℕ := ∏ p ∈ Sp, p

/-- The prescribed-line residue classes g0 mod S. The integer representatives reduce
correctly mod every p in Sp since p divides S. Defined as a set to avoid a fictitious
Fintype for SL2(ZMod 0) when Sp contains zero outside the hypotheses. -/
def classes (Sp : Finset ℕ) (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p)) :
    Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) :=
  {g0 | ∀ p ∈ Sp, ellP p ν (g0 0 0).val (g0 0 1).val = lam p}

/-- Box count with prescribed lines, before imposing the path-specific V(p). -/
noncomputable def lineCount (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (I1 I2 I3 : Set ℝ) : ℕ := by
  classical
  exact ((boxPts A B).filter (fun Q => (Q.1 : ℝ) / A ∈ I1 ∧ (Q.2 : ℝ) / B ∈ I2 ∧
    (cOf Q : ℝ) / Q.1 ∈ I3 ∧ ∀ p ∈ Sp, ellP p ν Q.1 (cOf Q) = lam p)).card

open Classical in
/-- Closed finite and boundary conclusions for every new definition. -/
def DefsPins : Prop :=
  -- boxT, wc, rhoR, including the singular denominator and negative cutoff.
  (boxT 1).card = 9 ∧ boxT (1 / 2) = {(0, 0)} ∧ boxT (-1) = ∅ ∧
  wc e1 = (0, 1) ∧ wc (-3, 5) = (1, -2) ∧ det (2, 3) (wc (2, 3)) = 1 ∧
  (∀ (ν : ℤ) (r : ℝ), rhoR ν r e1 = -((ν : ℝ) * r)) ∧
  rhoR 1 1 (1, 1) = 0 ∧
  -- nodeSet and PathV, at a cutoff too small for any primitive point and at R=0.
  (∀ (X : Data) (ν : ℤ), nodeSet X ν 0 = ∅) ∧
  (∀ X : Data, PathV X 0 = (Fin 1 → Vec × Finset (Site X))) ∧
  (∀ (X : Data) (ν : ℤ) (R : ℕ), closedPaths X ν 0 R = ∅) ∧
  (∀ (X : Data) (ν : ℤ) (G : Finset (Site X)), IsG (setup X) G →
    (fun _ => (e1, G) : PathV X 0) ∈ closedPaths X ν 1 0) ∧
  -- stepW at the empty omission window; pathW at R=0 and the first adjoint.
  (∀ (X : Data) (k : Kern), stepW X {k with d0 := 0} e1 e1 ∅ ∅ = 0) ∧
  (∀ (X : Data) (k : Kern) (p : PathV X 0), pathW X k 0 p = 1) ∧
  (∀ (X : Data) (k : Kern) (p : PathV X 1),
    pathW X k 1 p = stepW X k (p 0).1 (p 1).1 (p 0).2 (p 1).2 *
      star (stepW X k (p 2).1 (p 1).1 (p 2).2 (p 1).2)) ∧
  -- sitesOf, Coherent and InW; the empty list is allowed in the definitions.
  (∀ X : Data, sitesOf X 0 (fun _ => (e1, ∅)) = ∅) ∧
  (∀ X : Data, Coherent X 0 (fun _ => (e1, ∅))) ∧
  InW 1 1 (1, 1) ∧ InW 1 1 (16, 2) ∧ ¬ InW 1 1 (17, 2) ∧
  InW 0 0 (0, 0) ∧
  -- Vcond and Vset at a single e1, with vacuous tests and a nonempty box.
  (∀ (X : Data) (k : Kern),
    Vcond X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) (1, 1, 0)) ∧
  (∀ (X : Data) (k : Kern),
    Vset X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = rootBox) ∧
  -- Canonical c uses Euclidean remainder; its junk at u=0 is recorded exactly.
  cOf (3, 2) = 1 ∧ cOf (5, 3) = 3 ∧ cOf (1, 7) = 0 ∧ cOf (0, 0) = -1 ∧
  (∀ Q : Vec, 1 ≤ Q.1 → Primitive Q →
    0 ≤ cOf Q ∧ cOf Q < Q.1 ∧ ∃ d : ℤ, Q.1 * d - cOf Q * Q.2 = 1) ∧
  (∀ (X : Data) (ν : ℤ) (Q : Vec), LineCond X ν 0 (fun _ => (e1, ∅)) Q) ∧
  -- Ncount and mainN at the same single-root path; boxPts(1,1) has 24 points.
  (∀ (X : Data) (k : Kern),
    Ncount X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = 24) ∧
  (∀ (X : Data) (k : Kern),
    mainN X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = 90 / Real.pi ^ 2) ∧
  -- PathBoundAt deliberately has no positive n when R=0.
  (∀ (ν : ℤ) (k : Kern) (A B T : ℝ), PathBoundAt ν k A B T 0) ∧
  nbBound 0 0 0 0 = 6 ∧ nbBound 1 1 1 1 = 9256 ∧
  slabErr 0 1 1 1 0 1 0 0 = 0 ∧ slabErr 0 1 1 1 0 1 1 1 = 15 ∧
  slabErr 0 1 1 1 1 0 0 1 = 960 ∧
  massExpl 0 0 0 1 1 0 1 1 = 1 ∧ massExpl 1 0 1 1 1 1 1 1 = 2916 ∧
  -- Actual primes, the unused-prime convention, modulus, classes and lineCount.
  (∀ X : Data, primesOf X 0 (fun _ => (e1, ∅)) = ∅) ∧
  (∀ (X : Data) (q : ℕ), lambdaOf X 0 (fun _ => (e1, ∅)) q = none) ∧
  modulus ∅ = 1 ∧ modulus {2, 3} = 6 ∧ modulus {2, 3, 5} = 30 ∧
  (∀ (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p)), classes ∅ ν lam = Set.univ) ∧
  Nat.card (classes {2} 1 (fun _ => none)) = 2 ∧
  lineCount 2 2 1 ∅ (fun _ => none) (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = 1 ∧
  lineCount 2 2 1 ∅ (fun _ => none) (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) ∅ = 0 ∧
  -- Totalized operations used in the bounds, pinned at forbidden endpoints too.
  (7 : ℤ) / 0 = 0 ∧ (-7 : ℤ) / 2 = -4 ∧ (3 : ℝ) / 0 = 0 ∧
  (0 : ℝ) ^ (-(1/100 : ℝ)) = 0 ∧ (0 : ℝ) ^ (0 : ℝ) = 1 ∧
  (⌊(-1 : ℝ)⌋ : ℤ) = -1 ∧ (⌊(-1 : ℝ)⌋₊ : ℕ) = 0 ∧
  (⌈(-1 : ℝ)⌉₊ : ℕ) = 0 ∧ (⌈(3/2 : ℝ)⌉₊ : ℕ) = 2

end RootDecomp479
