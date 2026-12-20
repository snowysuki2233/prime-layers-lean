import Mathlib

/-!
# Frozen shared definitions for T2 and T3 of Core (the paper lines 638-733)

Abstract data `Setup` (see the statement-map node for the line-by-line map to the paper):
* `K`, `J` : the numbers of bands and the group size minus one (line 640, 655);
* `S` : a finite type of sites, the primes of the bands; `band p : Fin K` is the band of `p`, so the
 bands `P_i = {p | band p = i}` are pairwise disjoint and cover `S` (line 640);
* `L p` : a finite nonempty type, the lines at `p` (the paper's `P^1(F_p)`, of size `p+1`, line 667);
 `n p = card (L p)` replaces the paper's `p+1` everywhere;
* `Pos` : a finite type of positions (the paper's `Zz`, line 650) with a root `root` (the paper's
 `e_1`) and `line z p : L p` (the paper's `[z]_p`, line 667);
* `V i` : a real for each band (the paper's `V_i`, line 640).

A state is `(z, G)` with `G` meeting each band in exactly `J+1` sites (line 655).
All operators are complex matrices in orthonormal bases. A register vector at the state `s = (z,G)`
(line 691) is indexed by `(s, ω)` with `ω : (p : S) → L p` and `ω p = line z p` for `p ∈ G`: the basis
vector `(s, ω)` is `δ_s ⊗ (⊗_{p ∉ G} |ω_p⟩)` with `|l⟩ = sqrt(n_p) 1_{l}` (line 685), the values of `ω`
on `G` being pinned (they carry no information). Quadruples `(z,G,E,λ)` (line 722) are indexed by
`(s, f)` with `f : (p : S) → Option (L p)`, `f p = none` for `p ∈ G`; `E = {p | f p ≠ none}`,
`λ_p = f p`. Only definitions and pins; no proofs.
-/

namespace Reg

open Matrix

/-- The abstract data. -/
structure Setup where
  K : ℕ
  J : ℕ
  S : Type
  [fS : Fintype S]
  [dS : DecidableEq S]
  band : S → Fin K
  L : S → Type
  [fL : ∀ p, Fintype (L p)]
  [dL : ∀ p, DecidableEq (L p)]
  [neL : ∀ p, Nonempty (L p)]
  Pos : Type
  [fPos : Fintype Pos]
  [dPos : DecidableEq Pos]
  root : Pos
  line : Pos → (p : S) → L p
  V : Fin K → ℝ

attribute [instance] Setup.fS Setup.dS Setup.fL Setup.dL Setup.neL Setup.fPos Setup.dPos

variable (D : Setup)

/-- `G` meets every band in exactly `J+1` sites (line 655). -/
def IsG (G : Finset D.S) : Prop :=
  ∀ i : Fin D.K, (G.filter (fun p => D.band p = i)).card = D.J + 1

instance (G : Finset D.S) : Decidable (IsG D G) := by unfold IsG; infer_instance

/-- States `(z, G)` (line 655). -/
abbrev State : Type := {x : D.Pos × Finset D.S // IsG D x.2}

/-- The position `z` of a state. -/
def pos {D : Setup} (s : State D) : D.Pos := s.1.1

/-- The set `G` of a state, identified with `⋃ G_i` (line 655). -/
def grp {D : Setup} (s : State D) : Finset D.S := s.1.2

/-- `n_p = card (L p)`, the paper's `p + 1`. -/
def n (p : D.S) : ℕ := Fintype.card (D.L p)

/-- The space `Ω = ∏_p L p` (line 667). -/
abbrev Omega : Type := (p : D.S) → D.L p

/-- `Π_ω` (line 667): diagonal, entry `∏_{p ∈ G} 1_{ω_p = [z]_p}` at `(z, G)`. -/
def PiOm (ω : Omega D) : Matrix (State D) (State D) ℂ :=
  diagonal (fun s => if ∀ p ∈ grp s, ω p = D.line (pos s) p then 1 else 0)

/-- `C_G = ∏_i (V_i^{-(J+1)} (J+1)!)^{1/2}` (line 667). -/
noncomputable def C : ℝ :=
  ∏ i : Fin D.K, Real.sqrt ((D.V i ^ (D.J + 1))⁻¹ * ((D.J + 1).factorial : ℝ))

/-- `A_ω = Π_ω AAA Π_ω` (line 669). -/
def Aom (AAA : Matrix (State D) (State D) ℂ) (ω : Omega D) : Matrix (State D) (State D) ℂ :=
  PiOm D ω * AAA * PiOm D ω

/-- `u_ω = ∑_G C_G Π_ω δ_{(e_1,G)}` (line 669), the sum over the states `(e_1, G)`. -/
noncomputable def uom (ω : Omega D) : State D → ℂ :=
  ∑ s : State D, if pos s = D.root then (C D : ℂ) • (PiOm D ω *ᵥ Pi.single s 1) else 0

/-- `M_R = E_ω ⟨u_ω, (A_ω A_ω^*)^R u_ω⟩` (line 669), `E_ω` the uniform average over `Ω`. -/
noncomputable def moment (AAA : Matrix (State D) (State D) ℂ) (R : ℕ) : ℂ :=
  (Fintype.card (Omega D) : ℂ)⁻¹ *
    ∑ ω : Omega D, star (uom D ω) ⬝ᵥ ((Aom D AAA ω * (Aom D AAA ω)ᴴ) ^ R *ᵥ uom D ω)

/-- Register basis vectors `(s, ω)`, `ω` pinned to the lines of `z` on `G` (line 691, 701). -/
abbrev RegBasis : Type := {x : State D × Omega D // ∀ p ∈ grp x.1, x.2 p = D.line (pos x.1) p}

/-- `⟨l|0⟩ = n_p^{-1/2}` (eq:overlap, line 687): the coordinates of the vacuum `|0⟩ = 1`. -/
noncomputable def ov (p : D.S) : ℂ := ((Real.sqrt (n D p : ℝ))⁻¹ : ℝ)

/-- `P_p = |0⟩⟨0|` in the basis `|l⟩` (line 689): entry `⟨l|0⟩⟨0|l'⟩`. -/
noncomputable def Pvac (p : D.S) : Matrix (D.L p) (D.L p) ℂ := fun _ _ => ov D p * ov D p

/-- `Q_p = 1 - P_p` (line 689). -/
noncomputable def Qvac (p : D.S) : Matrix (D.L p) (D.L p) ℂ := 1 - Pvac D p

/-- Kronecker delta `⟨a|b⟩`. -/
def kd {α : Type} [DecidableEq α] (a b : α) : ℂ := if a = b then 1 else 0

/-- `X_{s,t}` (line 691), entry from `y = (t, ω')` to `x = (s, ω)`: evaluate each register
`b ∈ G_s \ G_t` against `⟨[z_s]_b|`, create each register `a ∈ G_t \ G_s` in `|[z_t]_a⟩`, the identity
on the registers outside `G_s ∪ G_t`. For joined `s, t` these are the `b_i` and `a_i` of line 661. -/
def Xent (x y : RegBasis D) : ℂ :=
  (∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ, kd (x.1.2 p) (y.1.2 p)) *
  (∏ p ∈ grp x.1.1 \ grp y.1.1, kd (D.line (pos x.1.1) p) (y.1.2 p)) *
  (∏ p ∈ grp y.1.1 \ grp x.1.1, kd (x.1.2 p) (D.line (pos y.1.1) p))

/-- `bold A` (line 691): the blocks `AAA(s,t) X_{s,t}`. -/
def bA (AAA : Matrix (State D) (State D) ℂ) : Matrix (RegBasis D) (RegBasis D) ℂ :=
  fun x y => AAA x.1.1 y.1.1 * Xent D x y

/-- `bold u` (line 693): `∑_G C_G ∏_{p∈G} (p+1)^{-1/2} δ_{(e_1,G)} ⊗ vac^⊗`; the coordinate of
`vac^⊗` at `(s, ω)` is `∏_{p ∉ G} ⟨ω_p|0⟩`. -/
noncomputable def bu : RegBasis D → ℂ := fun x =>
  if pos x.1.1 = D.root then
    (C D : ℂ) * (∏ p ∈ grp x.1.1, ov D p) * (∏ p ∈ (grp x.1.1)ᶜ, ov D p)
  else 0

/-- The registers at `s`: the sites outside `G` (line 691). -/
def regs {D : Setup} (s : State D) : Finset D.S := (grp s)ᶜ

/-- Entry of the projection onto the sector `E` at `s` (line 709):
`⊗_{p ∈ E} Q_p ⊗ ⊗_{p ∈ regs s \ E} P_p`. -/
noncomputable def secEnt (s : State D) (E : Finset D.S) (ω ω' : Omega D) : ℂ :=
  (∏ p ∈ E, Qvac D p (ω p) (ω' p)) * ∏ p ∈ regs s \ E, Pvac D p (ω p) (ω' p)

/-- `Π_B` (line 713): the projection onto the sum of the sectors with `|E| ≤ B`. -/
noncomputable def PiB (B : ℕ) : Matrix (RegBasis D) (RegBasis D) ℂ := fun x y =>
  if x.1.1 = y.1.1 then
    ∑ E ∈ (regs x.1.1).powerset.filter (fun E => E.card ≤ B), secEnt D x.1.1 E x.1.2 y.1.2
  else 0

/-- `bold A^{St,I}` (eq:split, line 711), entry from `y = (t, ω')` to `x = (s, ω)`: for
`b ∈ G_s \ G_t`, `⟨[z_s]_b| Q_b` if `band b ∈ I`, else `⟨0|_b / sqrt(n_b)`; for `a ∈ G_t \ G_s`,
`Q_a |[z_t]_a⟩` if `band a ∈ St`, else `|0⟩_a / sqrt(n_a)`; the identity on the other registers. -/
noncomputable def ASI (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) :
    Matrix (RegBasis D) (RegBasis D) ℂ := fun x y =>
  AAA x.1.1 y.1.1 *
  (∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ, kd (x.1.2 p) (y.1.2 p)) *
  (∏ p ∈ grp x.1.1 \ grp y.1.1,
      if D.band p ∈ I then Qvac D p (D.line (pos x.1.1) p) (y.1.2 p) else ov D p * ov D p) *
  (∏ p ∈ grp y.1.1 \ grp x.1.1,
      if D.band p ∈ St then Qvac D p (x.1.2 p) (D.line (pos y.1.1) p) else ov D p * ov D p)

/-- Quadruples `(z, G, E, λ)` (line 722) as `(s, f)`, `f p = none` on `G`. -/
abbrev Quad : Type :=
  {x : State D × ((p : D.S) → Option (D.L p)) // ∀ p ∈ grp x.1, x.2 p = none}

/-- The excited set `E = {p | f p ≠ none}` of a quadruple. -/
def exc {D : Setup} (q : Quad D) : Finset D.S := Finset.univ.filter (fun p => (q.1.2 p).isSome)

/-- `ι` (line 722): `(z,G,E,λ) ↦ δ_{(z,G)} ⊗ ⊗_{q ∈ E} Q_q|λ_q⟩ ⊗ vac^⊗`, entry at `(s, ω)`. -/
noncomputable def iota : Matrix (RegBasis D) (Quad D) ℂ := fun x q =>
  if x.1.1 = q.1.1 then
    ∏ p ∈ regs x.1.1, (q.1.2 p).elim (ov D p) (fun l => Qvac D p (x.1.2 p) l)
  else 0

/-- `bold M^{St,I}` (eq:lift, lines 724-728), entry from `t = (t, f')` to `s = (s, f)`. -/
noncomputable def MSI (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) :
    Matrix (Quad D) (Quad D) ℂ := fun q q' =>
  AAA q.1.1 q'.1.1 *
  (∏ p ∈ (grp q.1.1 ∪ grp q'.1.1)ᶜ, if q.1.2 p = q'.1.2 p then 1 else 0) *
  (∏ p ∈ grp q.1.1 \ grp q'.1.1,
      if D.band p ∈ I then (if q'.1.2 p = some (D.line (pos q.1.1) p) then 1 else 0)
      else (if q'.1.2 p = none then ov D p else 0)) *
  (∏ p ∈ grp q'.1.1 \ grp q.1.1,
      if D.band p ∈ St then (if q.1.2 p = some (D.line (pos q'.1.1) p) then 1 else 0)
      else (if q.1.2 p = none then ov D p else 0))

/-- The coordinate projection onto `𝔅_B` (quadruples with `|E| ≤ B`). -/
def FB (B : ℕ) : Matrix (Quad D) (Quad D) ℂ :=
  diagonal (fun q => if (exc q).card ≤ B then 1 else 0)

/-- `𝔅_B` (line 722). -/
abbrev QuadB (B : ℕ) : Type := {q : Quad D // (exc q).card ≤ B}

/-- `bold M_B^{St,I}`: the restriction of `bold M^{St,I}` to `𝔅_B` on both sides (line 728). -/
noncomputable def MB (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) (B : ℕ) :
    Matrix (QuadB D B) (QuadB D B) ℂ :=
  (MSI D AAA St I).submatrix Subtype.val Subtype.val

/-- `ν_i(p) = (V_i (p+1))^{-1}` for `p ∈ P_i` (line 640). -/
noncomputable def nu (p : D.S) : ℝ := (D.V (D.band p) * (n D p : ℝ))⁻¹

/-- Joined states (line 661): `|G_i ∩ G'_i| = J` for every `i`. -/
def Joined (s t : State D) : Prop :=
  ∀ i : Fin D.K, ((grp s ∩ grp t).filter (fun p => D.band p = i)).card = D.J

/-- Hypothesis: `AAA` vanishes off joined pairs (line 665). -/
def JoinedSupport (AAA : Matrix (State D) (State D) ℂ) : Prop :=
  ∀ s t : State D, AAA s t ≠ 0 → Joined D s t

/-- Hypothesis: a nonzero `AAA(s,t)` forces `[z]_p = [z']_p` at every common site (line 701). -/
def LinesAgree (AAA : Matrix (State D) (State D) ℂ) : Prop :=
  ∀ s t : State D, AAA s t ≠ 0 → ∀ p ∈ grp s ∩ grp t, D.line (pos s) p = D.line (pos t) p

/-- Squared Euclidean norm. -/
noncomputable def normSq {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- `c ≥ 0` bounds the operator norm of `M` (from `ℓ²` to `ℓ²`): `‖M x‖ ≤ c ‖x‖` for every `x`.
The operator norm is the least such `c`. -/
def IsBound {m k : Type} [Fintype m] [Fintype k] (M : Matrix m k ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ x : k → ℂ, normSq (M *ᵥ x) ≤ c ^ 2 * normSq x

/-- A tiny instance for the pins: `K = 1`, `J = 0`, two sites in one band, three lines at each site,
two positions with root `0`, `line z p = z` (read in `Fin 3`), `V = 1`. -/
def tiny : Setup where
  K := 1
  J := 0
  S := Fin 2
  band := fun _ => 0
  L := fun _ => Fin 3
  Pos := Fin 2
  root := 0
  line := fun z _ => Fin.castLE (by decide) z
  V := fun _ => 1

/-- Pins on `tiny`: 4 states, 9 points of `Ω`, 12 register vectors, 16 quadruples, `n = 3`,
`C = 1`, two joined and one non-joined pair, and `AAA` with `LinesAgree` and `JoinedSupport` exists
with a nonzero entry. -/
def DefsPins : Prop :=
  Fintype.card (State tiny) = 4 ∧ Fintype.card (Omega tiny) = 9 ∧
  Fintype.card (RegBasis tiny) = 12 ∧ Fintype.card (Quad tiny) = 16 ∧
  (∀ p, n tiny p = 3) ∧ C tiny = 1 ∧
  (∀ s t : State tiny, Joined tiny s t ↔ grp s ≠ grp t) ∧
  Fintype.card (QuadB tiny 0) = 4 ∧ Fintype.card (QuadB tiny 1) = 16

end Reg
