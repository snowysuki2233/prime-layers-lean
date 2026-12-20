import Mathlib

/-!
Shared arithmetic definitions for Dirty, the paper line 650.
`PositionSet` has exactly the stated position hypotheses. `CompanionChoice`
records a chosen determinant-one companion separately. All ratios are real
numbers, not elements of R/Z. This module contains definitions, not proofs.
-/

namespace Count

abbrev Vec : Type := ℤ × ℤ

def e1 : Vec := (1, 0)

/-- The determinant of the two column vectors. -/
def det (z w : Vec) : ℤ := z.1 * w.2 - z.2 * w.1

/-- Primitivity includes vectors with negative coordinates. -/
def Primitive (z : Vec) : Prop := Int.gcd z.1 z.2 = 1

noncomputable def tau (rho : ℝ) (z : Vec) : ℝ :=
  (z.1 : ℝ) - rho * (z.2 : ℝ)

/-- Exactly the position assumptions on line 650; nonvanishing is not a field. -/
structure PositionSet (rho : ℝ) where
  points : Finset Vec
  primitive : ∀ z ∈ points, Primitive z
  root_mem : e1 ∈ points
  ratio_bounds : ∀ z ∈ points, ∀ z' ∈ points,
    (1 : ℝ) / 16 ≤ tau rho z' / tau rho z ∧
      tau rho z' / tau rho z ≤ 16

/-- The finite type of actual integer-vector positions. -/
abbrev PositionSet.Pos {rho : ℝ} (P : PositionSet rho) : Type :=
  {z : Vec // z ∈ P.points}

/-- The choice allowed on line 650, separate from the position assumptions. -/
structure CompanionChoice {rho : ℝ} (P : PositionSet rho) where
  w : P.Pos → Vec
  det_one : ∀ z : P.Pos, det z.val (w z) = 1

def w_z {rho : ℝ} {P : PositionSet rho}
    (W : CompanionChoice P) (z : P.Pos) : Vec := W.w z

/-- The real lift associated to an arbitrary companion `w`. -/
noncomputable def r (rho : ℝ) (z w : Vec) : ℝ :=
  tau rho w / tau rho z

/-- The real lift for the chosen family of companions. -/
noncomputable def r_z {rho : ℝ} {P : PositionSet rho}
    (W : CompanionChoice P) (z : P.Pos) : ℝ :=
  r rho z.val (w_z W z)

/-- The exact finite determinant fibre in (eq:count). -/
def detFiber {rho : ℝ} (P : PositionSet rho) (z : Vec) (j : ℤ) : Finset Vec :=
  P.points.filter (fun z' => det z z' = j)

/-- A three-position pin instance, at rho = 1/2. -/
def tinyPoints : Finset Vec := {e1, (1, 1), (2, 1)}

def tinyCompanion (z : Vec) : Vec :=
  if z = e1 then (0, 1) else if z = (1, 1) then (-1, 0) else (1, 1)

/- Closed pins include the existence of an actual PositionSet and companion
choice. Thus no proof of validity is smuggled into a definition of the fixture. -/
def DefsPins : Prop :=
  e1 = (1, 0) ∧
  det (2, 1) (1, 1) = 1 ∧ det (1, 1) (2, 1) = -1 ∧
  Primitive (2, 1) ∧ Primitive (-2, -1) ∧ ¬ Primitive (2, 2) ∧
  ¬ Primitive (0, 0) ∧
  tau ((1 : ℝ) / 2) e1 = 1 ∧
  tau ((1 : ℝ) / 2) (1, 1) = (1 : ℝ) / 2 ∧
  tau ((1 : ℝ) / 2) (2, 1) = (3 : ℝ) / 2 ∧
  (∃ P : PositionSet ((1 : ℝ) / 2),
    P.points = tinyPoints ∧ P.points.card = 3 ∧
    (detFiber P e1 1).card = 2 ∧
    (∃ W : CompanionChoice P,
      (∀ z : P.Pos, w_z W z = tinyCompanion z.val) ∧
      (∀ z : P.Pos, z.val = e1 → r_z W z = -(1 : ℝ) / 2) ∧
      (∀ z : P.Pos, z.val = (1, 1) → r_z W z = -2) ∧
      (∀ z : P.Pos, z.val = (2, 1) → r_z W z = (1 : ℝ) / 3)))

end Count
