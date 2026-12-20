import Mathlib.Analysis.MeanInequalities
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic support and the endpoint summation

The index n represents d₀ = 2^n. A register g of product P g is only charged in
the window d₀Y/2 ≤ P g ≤ 16d₀Y. W g represents the normalized mass C²/P g.

The main theorem sums both the interval index and the scale index *before*
Hölder. The logarithmic cost from the count of scales occurs with exponent
1/(2R). Inputs from the arithmetic and spectral arguments are explicit.
-/

noncomputable section
namespace Layers.Endpoint

open Finset

def scale (n : ℕ) : ℝ := 2 ^ n

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

def windows (D : Finset ℕ) (Y p : ℝ) : Finset ℕ :=
  D.filter (fun n => scale n * Y / 2 ≤ p ∧ p ≤ 16 * (scale n * Y))

theorem in_windows {n : ℕ} {D : Finset ℕ} {Y p : ℝ} :
    n ∈ windows D Y p ↔ n ∈ D ∧ scale n * Y / 2 ≤ p ∧ p ≤ 16 * (scale n * Y) := by
  simp only [windows, Finset.mem_filter]

/-- When the first position p*m lies in the root box and m is in its dyadic
support, the register product p must be in the claimed window. -/
theorem support_of_position {D : Finset ℕ} {n : ℕ} (hn : n ∈ D) {Y p m M : ℝ}
    (hM : 0 < M) (hp : 0 ≤ p) (hm : M ≤ m) (hm' : m ≤ 2 * M)
    (hlo : scale n * Y * M ≤ p * m) (hhi : p * m ≤ 16 * (scale n * Y) * M) :
    n ∈ windows D Y p := by
  refine in_windows.mpr ⟨hn, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ hM).mp
    linarith only [hlo, mul_le_mul_of_nonneg_left hm' hp]
  · exact (mul_le_mul_iff_left₀ hM).mp ((mul_le_mul_of_nonneg_left hm hp).trans hhi)

/-- At most six dyadic scales can contain the same register, including endpoints. -/
theorem windows_card_le (D : Finset ℕ) {Y : ℝ} (hY : 0 < Y) (p : ℝ) :
    (windows D Y p).card ≤ 6 := by
  by_cases h : (windows D Y p).Nonempty
  · let i := (windows D Y p).min' h
    have hi : i ∈ windows D Y p := Finset.min'_mem _ h
    have sub : windows D Y p ⊆ Finset.Icc i (i + 5) := by
      intro n hn
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, ?_⟩
      have hprod : scale n * Y ≤ scale (i + 5) * Y := by
        have he : scale (i + 5) = scale i * 32 := by
          norm_num [scale, pow_add]
        rw [he]
        linarith only [(in_windows.mp hn).2.1, (in_windows.mp hi).2.2]
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        ((mul_le_mul_iff_left₀ hY).mp hprod)
    refine (Finset.card_le_card sub).trans ?_
    rw [Nat.card_Icc]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

variable {G I J : Type*}

/-- For a fixed register and one scale, a pointwise product majorant bounds
the sum over the two independent endpoint coordinates by their second moments. -/
theorem tensor_energy (M : Finset I) (N : Finset J) (α : I → ℝ) (β : J → ℝ)
    (f : I → J → ℝ) (hf : ∀ i ∈ M, ∀ j ∈ N, |f i j| ≤ |α i| * |β j|) :
    (∑ i ∈ M, ∑ j ∈ N, f i j ^ 2) ≤
      (∑ i ∈ M, α i ^ 2) * (∑ j ∈ N, β j ^ 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hf i hi j hj) 2
  simpa only [mul_pow, sq_abs] using h

/-- Derive the energy hypothesis of the joint summation from the actual box
condition on the first coordinate. A forbidden state has coefficient zero. -/
theorem box_energy (D : Finset ℕ) (U : Finset G)
    (P W : G → ℝ) (Mset : Finset I) (Nset : Finset J)
    (m α : I → ℝ) (β : J → ℝ) (f : G → I → J → ℝ)
    {Y A B M : ℝ} {n : ℕ} (hn : n ∈ D) (hM : 0 < M)
    (hP : ∀ g ∈ U, 0 ≤ P g) (hW : ∀ g ∈ U, 0 ≤ W g)
    (hm : ∀ i ∈ Mset, M ≤ m i ∧ m i ≤ 2 * M)
    (hA : (∑ i ∈ Mset, α i ^ 2) ≤ A) (hB : (∑ j ∈ Nset, β j ^ 2) ≤ B)
    (hf : ∀ g ∈ U, ∀ i ∈ Mset, ∀ j ∈ Nset, |f g i j| ≤ |α i| * |β j|)
    (hbox : ∀ g ∈ U, ∀ i ∈ Mset, ∀ j ∈ Nset, f g i j ≠ 0 →
      scale n * Y * M ≤ P g * m i ∧ P g * m i ≤ 16 * (scale n * Y) * M) :
    (∑ g ∈ U, W g * P g * (∑ i ∈ Mset, ∑ j ∈ Nset, f g i j ^ 2)) ≤
      ∑ g ∈ U, if n ∈ windows D Y (P g) then (W g * A * B) * P g else 0 := by
  refine Finset.sum_le_sum fun g hg => ?_
  split
  · have A0 : 0 ≤ A := (Finset.sum_nonneg fun i _ => sq_nonneg (α i)).trans hA
    have h := (tensor_energy Mset Nset α β (f g) (hf g hg)).trans
      (mul_le_mul hA hB (Finset.sum_nonneg fun j _ => sq_nonneg (β j)) A0)
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (hW g hg) (hP g hg))).trans_eq (by ring)
  · rename_i hnot
    have he : (∑ i ∈ Mset, ∑ j ∈ Nset, f g i j ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      by_cases hz : f g i j = 0
      · simp [hz]
      · obtain ⟨lo,up⟩ := hbox g hg i hi j hj hz
        exact (hnot (support_of_position hn hM (hP g hg) (hm i hi).1 (hm i hi).2 lo up)).elim
    simp only [he, mul_zero, le_refl]

/-- A single register, after dividing by the dyadic scale. -/
theorem charge_one (D : Finset ℕ) {Y p w : ℝ} (hY : 0 < Y) (hw : 0 ≤ w) :
    (∑ n ∈ windows D Y p, w * p / scale n) ≤ 96 * Y * w := by
  calc
    _ ≤ ∑ _n ∈ windows D Y p, 16 * Y * w := by
      refine Finset.sum_le_sum fun n hn => (div_le_iff₀ (scale_pos n)).mpr ?_
      exact (mul_le_mul_of_nonneg_left (in_windows.mp hn).2.2 hw).trans_eq (by ring)
    _ = ((windows D Y p).card : ℝ) * (16 * Y * w) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 6 * (16 * Y * w) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast windows_card_le D hY p)
        (by positivity)
    _ = _ := by ring

/-- Sum the support-sensitive analogue of the endpoint energy estimate.
There is no loss proportional to the number of scales. -/
theorem joint_energy (D : Finset ℕ) (U : Finset G) (P W : G → ℝ)
    (E : ℕ → ℝ) {Y A B : ℝ} (hY : 0 < Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : ∀ g ∈ U, 0 ≤ W g)
    (hE : ∀ n ∈ D, E n ≤
      ∑ g ∈ U, if n ∈ windows D Y (P g) then (W g * A * B) * P g else 0) :
    (∑ n ∈ D, E n / scale n) ≤ 96 * Y * A * B * (∑ g ∈ U, W g) := by
  classical
  calc
    _ ≤ ∑ n ∈ D, ∑ g ∈ U,
        if n ∈ windows D Y (P g) then (W g * A * B) * P g / scale n else 0 := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h := div_le_div_of_nonneg_right (hE n hn) (scale_pos n).le
      simpa only [Finset.sum_div, ite_div, zero_div] using h
    _ ≤ ∑ g ∈ U, 96 * Y * A * B * W g := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun g hg => ?_
      rw [← Finset.sum_filter]
      have heq : D.filter (fun n => n ∈ windows D Y (P g)) = windows D Y (P g) := by
        ext n
        simp only [Finset.mem_filter, in_windows, ← and_assoc, and_self]
      rw [heq]
      exact (charge_one D (p := P g) hY
        (mul_nonneg (mul_nonneg (hW g hg) hA) hB)).trans_eq (by ring)
    _ = _ := by rw [Finset.mul_sum]

/-- A normalized weighted AM-GM step, retaining the dyadic denominator. -/
private theorem holder_term {a b c X Y Z r s t d q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hd : 0 < d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : r + s + t = 1)
    (hq : q ≤ a ^ r * b ^ s * c ^ t) :
    q / d ≤ (X ^ r * Y ^ s * Z ^ t) *
      (r * (a / d / X) + s * (b / d / Y) + t * (c / d / Z)) := by
  have h := Real.geom_mean_le_arith_mean3_weighted hr hs ht
    (div_nonneg (div_nonneg ha hd.le) hX.le)
    (div_nonneg (div_nonneg hb hd.le) hY.le)
    (div_nonneg (div_nonneg hc hd.le) hZ.le) hw
  have hD : d ^ r * d ^ s * d ^ t = d := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd, hw, Real.rpow_one]
  have hx := Real.rpow_pos_of_pos hX r
  have hy := Real.rpow_pos_of_pos hY s
  have hz := Real.rpow_pos_of_pos hZ t
  apply (div_le_div_of_nonneg_right hq hd.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X ^ r * Y ^ s * Z ^ t))
  rw [Real.div_rpow (div_nonneg ha hd.le) hX.le,
    Real.div_rpow (div_nonneg hb hd.le) hY.le,
    Real.div_rpow (div_nonneg hc hd.le) hZ.le,
    Real.div_rpow ha hd.le, Real.div_rpow hb hd.le, Real.div_rpow hc hd.le]
  rw [show a ^ r * b ^ s * c ^ t / d =
      a ^ r * b ^ s * c ^ t / (d ^ r * d ^ s * d ^ t) by rw [hD]]
  have h₁ := Real.rpow_pos_of_pos hd r
  have h₂ := Real.rpow_pos_of_pos hd s
  have h₃ := Real.rpow_pos_of_pos hd t
  exact le_of_eq (by field_simp)

/-- Hölder on the joint index (dyadic scale, slope interval). The bounds
X,Y,Z can be strict overestimates, so vanishing individual sums are allowed. -/
theorem joint_holder (D : Finset ℕ) (V : ℕ → Finset I)
    (a b c q : ℕ → I → ℝ) {X Y Z r s t : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : r + s + t = 1)
    (hn : ∀ n ∈ D, ∀ i ∈ V n, 0 ≤ a n i ∧ 0 ≤ b n i ∧ 0 ≤ c n i)
    (hq : ∀ n ∈ D, ∀ i ∈ V n, q n i ≤ (a n i) ^ r * (b n i) ^ s * (c n i) ^ t)
    (ha : (∑ n ∈ D, (∑ i ∈ V n, a n i) / scale n) ≤ X)
    (hb : (∑ n ∈ D, (∑ i ∈ V n, b n i) / scale n) ≤ Y)
    (hc : (∑ n ∈ D, (∑ i ∈ V n, c n i) / scale n) ≤ Z) :
    (∑ n ∈ D, (∑ i ∈ V n, q n i) / scale n) ≤ X ^ r * Y ^ s * Z ^ t := by
  let L := X ^ r * Y ^ s * Z ^ t
  have hL : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ ∑ n ∈ D, ∑ i ∈ V n, L *
        (r * (a n i / scale n / X) + s * (b n i / scale n / Y) +
          t * (c n i / scale n / Z)) := by
      refine Finset.sum_le_sum fun n hn' => ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨a0,b0,c0⟩ := hn n hn' i hi
      exact holder_term a0 b0 c0 hX hY hZ (scale_pos n) hr hs ht hw (hq n hn' i hi)
    _ ≤ L * (r * 1 + s * 1 + t * 1) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((div_le_one hX).mpr ha) hr)
          (mul_le_mul_of_nonneg_left ((div_le_one hY).mpr hb) hs))
          (mul_le_mul_of_nonneg_left ((div_le_one hZ).mpr hc) ht)) hL
    _ = _ := by simp only [mul_one, hw, L]

/-- The combined endpoint bound. Here a,b are the squared restricted norms,
c is the moment, and q is a nonnegative local pairing or a signed upper bound.
A,B bound the two arithmetic second moments, and C bounds overlap of intervals.
D.card only enters the moment factor raised to 1/(2R). -/
theorem endpoint_bound (D : Finset ℕ) (V : ℕ → Finset I)
    (U : Finset G) (P W : G → ℝ) (a b c q : ℕ → I → ℝ)
    {Y A B C T : ℝ} (R : ℕ) (hR : 1 ≤ R) (hD : D.Nonempty)
    (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hT : 0 < T)
    (hW : ∀ g ∈ U, 0 ≤ W g) (hw : 0 < ∑ g ∈ U, W g)
    (hn : ∀ n ∈ D, ∀ i ∈ V n, 0 ≤ a n i ∧ 0 ≤ b n i ∧ 0 ≤ c n i)
    (hq : ∀ n ∈ D, ∀ i ∈ V n,
      q n i ≤ (a n i) ^ (1 / 2 : ℝ) *
        (b n i) ^ (((R : ℝ) - 1) / (2 * R)) * (c n i) ^ (1 / (2 * (R : ℝ))))
    (ha : ∀ n ∈ D, (∑ i ∈ V n, a n i) ≤ C * (∑ i ∈ V n, b n i))
    (hb : ∀ n ∈ D, (∑ i ∈ V n, b n i) ≤
      ∑ g ∈ U, if n ∈ windows D Y (P g) then (W g * A * B) * P g else 0)
    (hc : ∀ n ∈ D, (∑ i ∈ V n, c n i) ≤ scale n * T) :
    let E := 96 * Y * A * B * (∑ g ∈ U, W g)
    (∑ n ∈ D, (∑ i ∈ V n, q n i) / scale n) ≤
      (C * E) ^ (1 / 2 : ℝ) *
        E ^ (((R : ℝ) - 1) / (2 * R)) * ((D.card : ℝ) * T) ^ (1 / (2 * (R : ℝ))) := by
  dsimp only
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hRp : 0 < (R : ℝ) := by linarith
  have hD' : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hD
  have he := joint_energy D U P W (fun n => ∑ i ∈ V n, b n i) hY hA.le hB.le hW hb
  refine joint_holder D V a b c q (by positivity) (by positivity) (by positivity)
    (by norm_num) (div_nonneg (sub_nonneg.mpr hR') (by positivity))
    (by positivity) (by field_simp; ring) hn hq ?_ he ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_left he hC.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn' => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ha n hn') (scale_pos n).le
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn' => (div_le_iff₀ (scale_pos n)).mpr ?_
    exact (hc n hn').trans_eq (mul_comm _ _)

end Layers.Endpoint
