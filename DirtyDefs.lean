import DirtyGen
import CountDefs

/-!
# The paper's instance for sec:dirty (the paper lines 638-665, 774-813), frozen definitions.
Imports `DirtyGen` (over Core's `RegDefs`) and `CountDefs` (T1) by name. No proofs.

* `Data` : `K`, `J`, the bands `P_i` (finite sets of naturals; the sites are their primes), the band
 parameters `w_i`, `ρ`, the position set `Zz : Count.PositionSet ρ` and a companion choice `w_z` (line 650).
* `setup X : Reg.Setup` : sites = `(i, p)` with `p` a prime of `P_i`; `band (i,p) = i`; `L (i,p) = P^1(F_p)`
 in the chart `F_p ∪ {∞}` (`Option (ZMod p)`); `Pos = Zz`; `root = e_1`; `line z (i,p) = [z]_p`;
 `V_i = ∑_{p ∈ P_i} 1/p` (line 640).
* `Kern` : `Y`, `d_0`, `η`, `ψ_1` and the comparison coefficient `cmp n` (for the paper
 `cmp n = ∫_{M_1} e(θ n) dθ`, `cmpM1`, line 646).
* `env`, `PsiRaw`, `PsiComp`, `Psi` : (eq:kernel), line 644 (`Psi = PsiRaw - PsiComp` is its bracket).
* `kRaw`, `kComp`, `kPsi` : the kernels on pairs of states, with `D, a, b` of line 661.
* `Test1`, `Test2`, `Good` : the goodness tests of line 655, (4.14) and (4.15) with (eq:sep), in the
 quantifier order of line 655.
The paper's matrices are `Reg.MB (setup X) (Dirty.AAAof (setup X) (Good X k) (kPsi X k)) St I B`.
-/

namespace Dirty

open Reg Count

/-- The paper's data (lines 640, 650). -/
structure Data where
  K : ℕ
  J : ℕ
  band : Fin K → Finset ℕ
  w : Fin K → ℝ
  ρ : ℝ
  Zz : PositionSet ρ
  W : CompanionChoice Zz

variable (X : Data)

/-- The primes of the band `P_i`. -/
def P (i : Fin X.K) : Finset ℕ := (X.band i).filter Nat.Prime

/-- The sites: pairs `(i, p)` with `p` a prime of `P_i` (line 640). -/
abbrev Site : Type := (i : Fin X.K) × {p : ℕ // p ∈ P X i}

/-- The prime of a site. -/
def val {X : Data} (q : Site X) : ℕ := q.2.1

/-- The line `[z]_p ∈ P^1(F_p)` (line 667) in the chart `P^1(F_p) = F_p ∪ {∞}`:
`[z_1 : z_2] = z_1/z_2` if `p ∤ z_2`, and `∞ = none` if `p ∣ z_2`. -/
def lineP (p : ℕ) (z : Vec) : Option (ZMod p) :=
  if ((z.2 : ℤ) : ZMod p) = 0 then none else some ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹)

/-- `V_i = ∑_{p ∈ P_i} 1/p` (line 640). -/
noncomputable def Vb (i : Fin X.K) : ℝ := ∑ p ∈ P X i, (1 : ℝ) / p

/-- The paper's `Reg.Setup` (lines 640, 650, 655, 667). -/
noncomputable def setup : Setup where
  K := X.K
  J := X.J
  S := Site X
  band := fun q => q.1
  L := fun q => Option (ZMod q.2.1)
  fL := fun q => by
    haveI : NeZero q.2.1 := ⟨(Finset.mem_filter.1 q.2.2).2.ne_zero⟩
    infer_instance
  Pos := X.Zz.Pos
  root := ⟨e1, X.Zz.root_mem⟩
  line := fun z q => lineP q.2.1 z.1
  V := Vb X

/-- `D = ∏_{q ∈ G ∩ G'} q` (line 661) for `s = (z,G)`, `t = (z',G')`. -/
noncomputable def Dprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp s ∩ grp t, val (X := X) q

/-- `a = ∏_{q ∈ G' \ G} q` (line 661). -/
noncomputable def aprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp t \ grp s, val (X := X) q

/-- `b = ∏_{q ∈ G \ G'} q` (line 661). -/
noncomputable def bprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp s \ grp t, val (X := X) q

/-- The analytic parameters of (eq:kernel): the scales `Y`, `d_0`, the cutoffs `η`, `ψ_1`, and the
comparison coefficient `cmp n` (the paper's is `cmpM1`). -/
structure Kern where
  Y : ℝ
  d0 : ℝ
  η : ℝ → ℝ
  ψ1 : ℝ → ℝ
  cmp : ℤ → ℂ

/-- The common factor of (eq:kernel), line 644: `0` if `D ∤ det(z,z')`, and otherwise, with
`t = det(z,z')/D`, `(d_0/D) 1_{d_0 ≤ D < 2d_0} η(a/Y) η(b/Y) ψ_1(t/Y)`. -/
noncomputable def env (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℝ :=
  if (Dd : ℤ) ∣ det z z' then
    k.d0 / Dd * (if k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 then 1 else 0) *
      k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) * k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)
  else 0

/-- The raw term of (eq:kernel): the common factor times `1_{t = b - a}`. -/
noncomputable def PsiRaw (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (env k z z' Dd a b : ℂ) * (if det z z' / Dd = (b : ℤ) - a then 1 else 0)

/-- The comparison term of (eq:kernel): the common factor times `∫_{M_1} e(θ(t-b+a)) dθ = cmp (t-b+a)`. -/
noncomputable def PsiComp (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (env k z z' Dd a b : ℂ) * k.cmp (det z z' / Dd - b + a)

/-- (eq:kernel), line 644: `Ψ = (common factor) · {1_{t=b-a} - ∫_{M_1} e(θ(t-b+a)) dθ}`. -/
noncomputable def Psi (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (env k z z' Dd a b : ℂ) *
    ((if det z z' / Dd = (b : ℤ) - a then 1 else 0) - k.cmp (det z z' / Dd - b + a))

/-- The kernels on pairs of states `s = (z,G)`, `t = (z',G')`, with `D, a, b` of line 661. -/
noncomputable def kRaw (k : Kern) (s t : State (setup X)) : ℂ :=
  PsiRaw k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t)

noncomputable def kComp (k : Kern) (s t : State (setup X)) : ℂ :=
  PsiComp k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t)

noncomputable def kPsi (k : Kern) (s t : State (setup X)) : ℂ :=
  Psi k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t)

/-- `‖x‖`, the distance from `x` to the nearest integer. -/
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

/-- The paper's `M_1 ⊆ T`, as a subset of `[0,1)` (line 646). -/
def M1 (L A0 Y : ℝ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}

/-- The paper's comparison coefficient `∫_{M_1} e(θ n) dθ` (line 644), Lebesgue measure on `[0,1)`. -/
noncomputable def cmpM1 (L A0 Y : ℝ) (n : ℤ) : ℂ :=
  ∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

/-- `Dd` is an omission product of `G` (line 655): `∏ G` with one element of each `G_i` removed. -/
def IsOmission (G : Finset (Site X)) (Dd : ℕ) : Prop :=
  ∃ o : Fin X.K → Site X, (∀ i, o i ∈ G ∧ (o i).1 = i) ∧
    Dd = ∏ q ∈ G \ Finset.univ.image o, val (X := X) q

/-- The real lift `r_z = τ(w_z)/τ(z)` of the position of a state (line 650, CountDefs). -/
noncomputable def rz (s : State (setup X)) : ℝ := r_z X.W (pos s)

/-- The first test (4.14), line 655: `‖ℓ D r_z‖ > Y^{-0.7}` for `1 ≤ ℓ ≤ Y^{0.2}` and every omission
product `D ∈ [d_0, 2d_0)` of `G`. -/
def Test1 (k : Kern) (s : State (setup X)) : Prop :=
  ∀ Dd : ℕ, IsOmission X (grp s) Dd → k.d0 ≤ Dd → (Dd : ℝ) < 2 * k.d0 →
    ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
      k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * rz X s)

/-- The tuples `(p_i)_{i ∉ I}` with `p_i ∈ P_i`, as functions on `Fin K` equal to `1` on `I`. -/
def TfTuples (I : Finset (Fin X.K)) : Finset (Fin X.K → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ I then ({1} : Finset ℕ) else P X i)

/-- The tuples `(p_i)_{i ∈ I \ {i_*}}` with `p_i ∈ P_i` (their products are the `Z` of line 655), as
functions on `Fin K` equal to `1` off `I \ {i_*}`. -/
def ZTuples (I : Finset (Fin X.K)) (istar : Fin X.K) : Finset (Fin X.K → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ I ∧ i ≠ istar then P X i else ({1} : Finset ℕ))

/-- The second test (4.15) with (eq:sep), line 655, in its quantifier order: for every nonempty `I`, with
`i_* = max I`, there is a set `E` of tuples `(p_i)_{i ∉ I}` (depending on the state and on `I`) of weight
`∑_{x ∈ E} ∏_{i ∉ I} (p_i V_i)^{-1} ≤ exp(-w_{i_*}/4)` such that for every tuple outside `E`, with
`T_f = ∏_{i ∉ I} p_i`, and for all omission products `D, D'` of `G` and all products `Z, Z'` of one prime
from each `P_i`, `i ∈ I \ {i_*}`: `DZ ≠ D'Z' → ‖(DZ - D'Z') T_f r_z‖ ≥ 100 exp(-w_{i_*})`. -/
def Test2 (s : State (setup X)) : Prop :=
  ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E →
        ∀ Dd Dd' : ℕ, IsOmission X (grp s) Dd → IsOmission X (grp s) Dd' →
        ∀ y ∈ ZTuples X I (I.max' hI), ∀ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i →
            100 * Real.exp (-(X.w (I.max' hI))) ≤
              dZ ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
                (∏ i, x i : ℕ) * rz X s)

/-- Goodness (line 655): both tests hold at `r_z`. -/
def Good (k : Kern) (s : State (setup X)) : Prop := Test1 X k s ∧ Test2 X s

/-- The hypotheses on the bands that sec:dirty uses (line 640): every element of `P_i` is a prime
`> e^{w_i}`, and the bands are pairwise disjoint. -/
def BandHyp : Prop :=
  (∀ i, ∀ p ∈ X.band i, p.Prime ∧ Real.exp (X.w i) < p) ∧
  (∀ i j, i ≠ j → Disjoint (X.band i) (X.band j))

/-- Pins: the chart of `P^1(F_5)` on three vectors; `V_i` of a two-prime band; the omission products of
a pinned `K = 1` state are its two primes; `‖·‖` on two values; `n_p = p + 1` at every site. -/
def DefsPins : Prop :=
  lineP 5 (1, 0) = none ∧ lineP 5 (2, 1) = some 2 ∧ lineP 5 (1, 2) = some 3 ∧ lineP 5 (5, 1) = some 0 ∧
  dZ (3 / 10) = 3 / 10 ∧ dZ (7 / 10) = 3 / 10 ∧
  (∀ X : Data, ∀ q : (setup X).S, n (setup X) q = val (X := X) q + 1) ∧
  (∀ X : Data, ∀ i, (X.band i = {211, 223}) → Vb X i = 1 / 211 + 1 / 223)

end Dirty
