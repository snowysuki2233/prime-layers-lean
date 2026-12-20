import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting integer paths by one real grid and successive determinant fibres

This is a standalone finite lemma for the path count used in the modification
of §8 of S. D. Hughes, arXiv:2612.15815. Coordinates, primitivity and the
determinant have the conventions of the paper.

A single real parameter r witnesses all positions of a path. The first code
coordinate records the cell of r just once. Subsequent coordinates record the
list operation, the determinant index, and a slot in a strip of bounded width.
The path-count theorem requires no independence assumption.

The finite list model is abstract. Its initial choices, transition choices,
determinant labels and determinant bound are inputs to the theorem.
-/

namespace Layers.Grid

noncomputable section

abbrev Vec := ℤ × ℤ

def det (z u : Vec) : ℤ := z.1 * u.2 - z.2 * u.1

def Primitive (z : Vec) : Prop := Int.gcd z.1 z.2 = 1

def tau (ρ : ℝ) (z : Vec) : ℝ := (z.1 : ℝ) - ρ * (z.2 : ℝ)

def Strip (ρ : ℝ) (z : Vec) : Prop := 1 / 32 ≤ tau ρ z ∧ tau ρ z ≤ 17

/-- Two integer successors of the same determinant differ by an integer
multiple of the primitive source vector. -/
theorem same_det {z a b : Vec} (hz : Primitive z) (he : det z a = det z b) :
    ∃ k : ℤ, a.1 - b.1 = k * z.1 ∧ a.2 - b.2 = k * z.2 := by
  obtain ⟨u, v, h⟩ : ∃ u v : ℤ, z.1 * u + z.2 * v = 1 := by
    have h := Int.gcd_eq_gcd_ab z.1 z.2
    unfold Primitive at hz
    rw [hz, Nat.cast_one] at h
    exact ⟨_, _, h.symm⟩
  unfold det at he
  refine ⟨(a.1 - b.1) * u + (a.2 - b.2) * v, ?_, ?_⟩
  · linear_combination -(a.1 - b.1) * h - v * he
  · linear_combination -(a.2 - b.2) * h + u * he

/-- A slot is a strip of width 1/32 in the linear form. -/
def slot (ρ : ℝ) (a : Vec) : ℕ := ⌊32 * tau ρ a⌋₊

theorem slot_bounds {ρ : ℝ} {a : Vec} (ha : Strip ρ a) :
    (slot ρ a : ℝ) ≤ 32 * tau ρ a ∧
    32 * tau ρ a < (slot ρ a : ℝ) + 1 := by
  unfold slot
  exact ⟨Nat.floor_le (by linarith [ha.1]), Nat.lt_floor_add_one _⟩

theorem slot_lt {ρ : ℝ} {a : Vec} (ha : Strip ρ a) : slot ρ a < 545 := by
  have h : (slot ρ a : ℝ) < 545 := by linarith [(slot_bounds ha).1, ha.2]
  exact_mod_cast h

/-- The slot uniquely determines a successor once the determinant is fixed. -/
theorem slot_injective {ρ : ℝ} {z a b : Vec} (hz : Primitive z)
    (hs : Strip ρ z) (ha : Strip ρ a) (hb : Strip ρ b)
    (he : det z a = det z b) (hi : slot ρ a = slot ρ b) : a = b := by
  obtain ⟨k, h₁, h₂⟩ := same_det hz he
  have hτ : tau ρ a - tau ρ b = (k : ℝ) * tau ρ z := by
    have t₁ : (a.1 : ℝ) - (b.1 : ℝ) = (k : ℝ) * (z.1 : ℝ) := by exact_mod_cast h₁
    have t₂ : (a.2 : ℝ) - (b.2 : ℝ) = (k : ℝ) * (z.2 : ℝ) := by exact_mod_cast h₂
    unfold tau
    linear_combination t₁ - ρ * t₂
  have ba := slot_bounds ha
  have bb := slot_bounds hb
  rw [hi] at ba
  have hzpos : 0 ≤ tau ρ z := by linarith [hs.1]
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_right h' hzpos, hs.1, ba.1, bb.2]
    · exact h
    · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      linarith [mul_le_mul_of_nonneg_right h' hzpos, hs.1, ba.2, bb.1]
  rw [hk, zero_mul] at h₁ h₂
  exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)

/-- Uniform cardinal bound for any finite subset of one determinant fibre. -/
theorem card_det_le {ρ : ℝ} {z : Vec} (hz : Primitive z) (hs : Strip ρ z)
    (S : Finset Vec) (j : ℤ)
    (hS : ∀ a ∈ S, Strip ρ a ∧ det z a = j) : S.card ≤ 545 := by
  calc
    S.card ≤ (Finset.range 545).card := by
      refine Finset.card_le_card_of_injOn (slot ρ) ?_ ?_
      · intro a ha
        exact Finset.mem_range.mpr (slot_lt (hS a ha).1)
      · intro a ha b hb hab
        exact slot_injective hz hs (hS a ha).1 (hS b hb).1
          ((hS a ha).2.trans (hS b hb).2.symm) hab
    _ = 545 := Finset.card_range _

/-- Every point of [0,1) lies within one mesh width of a left grid endpoint. -/
theorem grid_cover {G : ℕ} (hG : 0 < G) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ i : Fin G, |r - (i.val : ℝ) / G| ≤ 1 / (G : ℝ) := by
  have g : (0 : ℝ) < G := by exact_mod_cast hG
  let k := ⌊r * G⌋₊
  have h₀ : (k : ℝ) ≤ r * G := Nat.floor_le (mul_nonneg hr g.le)
  have h₁ : r * G < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : k < G := by
    have hk' : (k : ℝ) < G := by linarith [mul_lt_mul_of_pos_right hr' g]
    exact_mod_cast hk'
  refine ⟨⟨k, hk⟩, ?_⟩
  change |r - (k : ℝ) / G| ≤ 1 / (G : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ g).mpr h₀)), le_div_iff₀ g,
    sub_mul, div_mul_cancel₀ _ g.ne']
  linarith

/-- Perturb the common root r to its grid endpoint s, keeping a positive
lower bound for the linear form. The estimate holds for every vertex at once. -/
theorem grid_strip {ν r s T : ℝ} {G : ℕ} (hG : 0 < G)
    (hmesh : 32 * (|ν| * T) ≤ (G : ℝ)) (hd : |r - s| ≤ 1 / (G : ℝ))
    {z : Vec} (ht : |(z.2 : ℝ)| ≤ T)
    (hz : 1 / 16 ≤ tau (ν * r) z ∧ tau (ν * r) z ≤ 16) :
    Strip (ν * s) z := by
  have g : (0 : ℝ) < G := by exact_mod_cast hG
  have ht' : 0 ≤ T := le_trans (abs_nonneg _) ht
  have he : |tau (ν * s) z - tau (ν * r) z| ≤ 1 / 32 := by
    have h : tau (ν * s) z - tau (ν * r) z = (r - s) * (ν * (z.2 : ℝ)) := by
      unfold tau
      ring
    rw [h, abs_mul, abs_mul]
    calc
      _ ≤ (1 / (G : ℝ)) * (|ν| * T) :=
        mul_le_mul hd (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
          (by positivity) (by positivity)
      _ = (|ν| * T) / (G : ℝ) := by rw [one_div, div_eq_mul_inv, mul_comm]
      _ ≤ 1 / 32 := by rw [div_le_iff₀ g]; linarith
  rw [abs_le] at he
  exact ⟨by linarith [hz.1, he.1], by linarith [hz.2, he.2]⟩

/-- Positions and lists of a path with n steps. -/
abbrev Path (α : Type) (n : ℕ) := Fin (n + 1) → Vec × α

/-- The move code tells us which list operation is made. Once this is known,
the determinant only needs its bounded integer quotient as a label. -/
structure Data (α : Type) (B C J : ℕ) where
  start : Fin B → α
  move : α → Fin C → α
  divisor : α → Fin C → ℤ
  label : Fin J → ℤ

variable {α : Type} {B C J n G : ℕ}

/-- Each vertex has a bounded second coordinate and is primitive. The real
witness is chosen for the entire path. The list and determinant conditions
are the only transition facts used in this bound. -/
def Realizable (d : Data α B C J) (ν T : ℝ) (p : Path α n) : Prop :=
  (∃ b, p 0 = ((1, 0), d.start b)) ∧
  (∀ i, Primitive (p i).1 ∧ |((p i).1.2 : ℝ)| ≤ T) ∧
  (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, 1 / 16 ≤ tau (ν * r) (p i).1 ∧
    tau (ν * r) (p i).1 ≤ 16) ∧
  ∀ i : Fin n, ∃ c j,
    (p i.succ).2 = d.move (p i.castSucc).2 c ∧
    det (p i.castSucc).1 (p i.succ).1 = d.divisor (p i.castSucc).2 c * d.label j

abbrev Code (G B C J n : ℕ) :=
  Fin G × Fin B × (Fin n → Fin C × Fin J × Fin 545)

def Describes (d : Data α B C J) (ν : ℝ) (p : Path α n) (u : Code G B C J n) :
    Prop :=
  let ρ := ν * ((u.1.val : ℝ) / G)
  p 0 = ((1, 0), d.start u.2.1) ∧
  (∀ i, Primitive (p i).1 ∧ Strip ρ (p i).1) ∧
  ∀ i : Fin n,
    (p i.succ).2 = d.move (p i.castSucc).2 (u.2.2 i).1 ∧
    det (p i.castSucc).1 (p i.succ).1 =
      d.divisor (p i.castSucc).2 (u.2.2 i).1 * d.label (u.2.2 i).2.1 ∧
    slot ρ (p i.succ).1 = (u.2.2 i).2.2.val

theorem exists_code (d : Data α B C J) {ν T : ℝ} (hG : 0 < G)
    (hmesh : 32 * (|ν| * T) ≤ (G : ℝ)) {p : Path α n}
    (hp : Realizable d ν T p) : ∃ u : Code G B C J n, Describes d ν p u := by
  obtain ⟨⟨b, hb⟩, hpos, ⟨r, hr, hr', hτ⟩, hstep⟩ := hp
  obtain ⟨g, hg⟩ := grid_cover hG hr hr'
  have hs := fun i => grid_strip hG hmesh hg (hpos i).2 (hτ i)
  choose c j hc hj using hstep
  refine ⟨(g, b, fun i => (c i, j i, ⟨_, slot_lt (hs i.succ)⟩)), hb,
    fun i => ⟨(hpos i).1, hs i⟩, ?_⟩
  exact fun i => ⟨hc i, hj i, rfl⟩

/-- A common code forces equality by induction along the edges. -/
theorem code_unique {d : Data α B C J} {ν : ℝ} {p q : Path α n}
    {u : Code G B C J n} (hp : Describes d ν p u) (hq : Describes d ν q u) :
    p = q := by
  obtain ⟨hp₀, hpv, hpe⟩ := hp
  obtain ⟨hq₀, hqv, hqe⟩ := hq
  funext i
  induction i using Fin.induction with
  | zero => exact hp₀.trans hq₀.symm
  | succ i ih =>
    have h := hpe i
    rw [ih] at h
    apply Prod.ext
    · exact slot_injective (hqv i.castSucc).1 (hqv i.castSucc).2 (hpv i.succ).2
        (hqv i.succ).2 (h.2.1.trans (hqe i).2.1.symm) (h.2.2.trans (hqe i).2.2.symm)
    · exact h.1.trans (hqe i).1.symm

/-- Grid cost G occurs once, not once per step. The bound applies in
particular to any subset of the closed, coherent paths with nonempty region. -/
theorem card_paths_le (d : Data α B C J) {ν T : ℝ} (hG : 0 < G)
    (hmesh : 32 * (|ν| * T) ≤ (G : ℝ)) (S : Finset (Path α n))
    (hS : ∀ p ∈ S, Realizable d ν T p) :
    S.card ≤ G * B * (C * J * 545) ^ n := by
  classical
  have hcode : ∀ p : ↥S, ∃ u : Code G B C J n, Describes d ν p.val u :=
    fun p => exists_code d hG hmesh (hS p.val p.property)
  choose f hf using hcode
  have hinj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact code_unique (h ▸ hf p : Describes d ν p.val (f q)) (hf q)
  have h := Fintype.card_le_of_injective f hinj
  simpa [Code, Fintype.card_fun, mul_assoc] using h

/-- The ratio of the second coordinate to the linear form telescopes along
a path. A determinant bound controls a change of slope uniformly in ρ. -/
theorem slope_step {ρ A : ℝ} {a b : Vec}
    (ha : 1 / 16 ≤ tau ρ a) (hb : 1 / 16 ≤ tau ρ b)
    (hd : |(det a b : ℝ)| ≤ A) :
    |(b.2 : ℝ) / tau ρ b - (a.2 : ℝ) / tau ρ a| ≤ 256 * A := by
  have pa : 0 < tau ρ a := by linarith
  have pb : 0 < tau ρ b := by linarith
  have hm : 1 / 256 ≤ tau ρ a * tau ρ b := by
    nlinarith [mul_le_mul ha hb (by norm_num) pa.le]
  have he : (b.2 : ℝ) / tau ρ b - (a.2 : ℝ) / tau ρ a =
      (det a b : ℝ) / (tau ρ a * tau ρ b) := by
    field_simp
    unfold tau det
    push_cast
    ring
  have hA := (abs_nonneg _).trans hd
  rw [he, abs_div, abs_of_pos (mul_pos pa pb), div_le_iff₀ (mul_pos pa pb)]
  exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_left hm hA])

/-- A geometric path with bounded edge determinants automatically has
the common coordinate bound required by the mesh estimate. -/
theorem coordinate_bound {ρ A : ℝ} (p : Path α n)
    (hA : 0 ≤ A) (h₀ : (p 0).1 = (1, 0))
    (hτ : ∀ i, 1 / 16 ≤ tau ρ (p i).1 ∧ tau ρ (p i).1 ≤ 16)
    (hd : ∀ i : Fin n, |(det (p i.castSucc).1 (p i.succ).1 : ℝ)| ≤ A)
    (i : Fin (n + 1)) :
    |((p i).1.2 : ℝ)| ≤ 4096 * n * A := by
  let f (j : Fin (n + 1)) := ((p j).1.2 : ℝ) / tau ρ (p j).1
  have hs (j : Fin (n + 1)) : |f j| ≤ 256 * (j.val : ℝ) * A := by
    induction j using Fin.induction with
    | zero => simp [f, h₀]
    | succ j ih =>
      have hstep : |f j.succ - f j.castSucc| ≤ 256 * A :=
        slope_step (hτ _).1 (hτ _).1 (hd j)
      calc
        |f j.succ| = |(f j.succ - f j.castSucc) + f j.castSucc| := by rw [sub_add_cancel]
        _ ≤ |f j.succ - f j.castSucc| + |f j.castSucc| := abs_add_le _ _
        _ ≤ 256 * A + 256 * (j.castSucc.val : ℝ) * A := add_le_add hstep ih
        _ = 256 * (j.succ.val : ℝ) * A := by simp; ring
  have ht : 0 < tau ρ (p i).1 := by linarith [(hτ i).1]
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hsi := hs i
  unfold f at hsi
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at hsi
  calc
    _ ≤ _ := hsi
    _ ≤ (256 * (n : ℝ) * A) * 16 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) hA)
        (hτ i).2 ht.le (by positivity)
    _ = _ := by ring

/-- The finite counting result with no a priori bound on the integer positions.
Only the determinant, strip, and the finite transitions are supplied. -/
theorem card_paths_of_det (d : Data α B C J) {ν A : ℝ} (hA : 0 ≤ A) (hG : 0 < G)
    (hmesh : 32 * (|ν| * (4096 * n * A)) ≤ (G : ℝ)) (S : Finset (Path α n))
    (hS : ∀ p ∈ S,
      (∃ b, p 0 = ((1, 0), d.start b)) ∧ (∀ i, Primitive (p i).1) ∧
      (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, 1 / 16 ≤ tau (ν * r) (p i).1 ∧
        tau (ν * r) (p i).1 ≤ 16) ∧
      ∀ i : Fin n, |(det (p i.castSucc).1 (p i.succ).1 : ℝ)| ≤ A ∧
        ∃ c j, (p i.succ).2 = d.move (p i.castSucc).2 c ∧
          det (p i.castSucc).1 (p i.succ).1 = d.divisor (p i.castSucc).2 c * d.label j) :
    S.card ≤ G * B * (C * J * 545) ^ n := by
  refine card_paths_le d hG hmesh S ?_
  intro p hp
  obtain ⟨⟨b, hb⟩, hprim, ⟨r, hr, hr', hτ⟩, hstep⟩ := hS p hp
  have h₀ : (p 0).1 = (1, 0) := by rw [hb]
  exact ⟨⟨b, hb⟩, fun i =>
      ⟨hprim i, coordinate_bound p hA h₀ hτ (fun j => (hstep j).1) i⟩,
    ⟨r, hr, hr', hτ⟩, fun i => (hstep i).2⟩

end
end Layers.Grid
