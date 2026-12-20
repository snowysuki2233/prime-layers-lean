import Proofs.Endpoint
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Normalization for register weights

The normalized sum of weights of all registers is at most one. This holds
without assumptions on the number of primes in a band. The last statement
applies the normalization to the support-sensitive endpoint energy bound.
-/

noncomputable section
namespace Layers.Endpoint

open Finset

variable {ι : Type*}

/-- The elementary symmetric sum is bounded by the corresponding power
divided by a factorial. The induction step adds one possible prime. -/
theorem distinct_weight_le (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (k : ℕ) :
    (k.factorial : ℝ) * (∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i) ≤
      (∑ i ∈ s, w i) ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ n =>
      have he : (∅ : Finset ι).powersetCard (n+1) = ∅ := by simp
      simp [he]
  | @insert a s has ih =>
    have ha := hw a (Finset.mem_insert_self _ _)
    have hs : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hs
    cases k with
    | zero => simp
    | succ n =>
      have hnot : ∀ t ∈ s.powersetCard n, a ∉ t :=
        fun t ht hat => has ((Finset.mem_powersetCard.mp ht).1 hat)
      have hd : Disjoint (s.powersetCard (n+1)) ((s.powersetCard n).image (insert a)) := by
        apply Finset.disjoint_left.mpr
        intro t ht hi
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
        exact has ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
      have hinj : Set.InjOn (insert a) (↑(s.powersetCard n) : Set (Finset ι)) := by
        intro t ht u hu h
        have h' := congrArg (fun v : Finset ι => v.erase a) h
        simpa only [Finset.erase_insert (hnot t ht), Finset.erase_insert (hnot u hu)] using h'
      rw [Finset.powersetCard_succ_insert has, Finset.sum_union hd,
        Finset.sum_image hinj, Finset.sum_insert has]
      have him : (∑ t ∈ s.powersetCard n, ∏ i ∈ insert a t, w i) =
          w a * (∑ t ∈ s.powersetCard n, ∏ i ∈ t, w i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun t ht => Finset.prod_insert (hnot t ht))
      rw [him, mul_add]
      have hn : 0 ≤ ((n : ℝ) + 1) * w a := by positivity
      have hstep := add_le_add (ih hs (n+1)) (mul_le_mul_of_nonneg_left (ih hs n) hn)
      have hp := pow_add_mul_le_add_pow hS (by linarith : 0 ≤ 2 * (∑ i ∈ s, w i) + w a) (n+1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hp
      rw [add_comm (w a) (∑ i ∈ s, w i)]
      refine le_trans ?_ hp
      calc
        _ = _ := by
          apply congrArg₂ (· + ·) rfl
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring
        _ ≤ _ := hstep
        _ = _ := by ring

/-- Normalize a band without requiring that it contain a register. -/
theorem one_band (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hV : 0 < ∑ i ∈ s, w i) (k : ℕ) :
    (∑ t ∈ s.powersetCard k,
      ((k.factorial : ℝ) / (∑ i ∈ s, w i) ^ k) * ∏ i ∈ t, w i) ≤ 1 := by
  rw [← Finset.mul_sum, div_mul_eq_mul_div]
  exact (div_le_one (by positivity)).mpr (distinct_weight_le s w hw k)

variable {B : Type*} [Fintype B]

open Classical in
/-- Registers choose k distinct elements of every band. -/
def registers (s : B → Finset ι) (k : ℕ) : Finset (B → Finset ι) :=
  Fintype.piFinset fun i => (s i).powersetCard k

/-- The factor C² in the register normalization. -/
def normalizer (s : B → Finset ι) (p : ι → ℝ) (k : ℕ) : ℝ :=
  ∏ i, (k.factorial : ℝ) / (∑ q ∈ s i, (p q)⁻¹) ^ k

/-- The product of the chosen primes across all bands. -/
def registerProduct (p : ι → ℝ) (g : B → Finset ι) : ℝ :=
  ∏ i, ∏ q ∈ g i, p q

theorem register_mass (s : B → Finset ι) (p : ι → ℝ)
    (hp : ∀ i, ∀ q ∈ s i, 0 < p q) (hV : ∀ i, 0 < ∑ q ∈ s i, (p q)⁻¹) (k : ℕ) :
    (∑ g ∈ registers s k, normalizer s p k / registerProduct p g) ≤ 1 := by
  classical
  let f : B → Finset ι → ℝ := fun i t =>
    ((k.factorial : ℝ) / (∑ q ∈ s i, (p q)⁻¹) ^ k) * ∏ q ∈ t, (p q)⁻¹
  have hf : ∀ i, 0 ≤ ∑ t ∈ (s i).powersetCard k, f i t := by
    intro i
    refine Finset.sum_nonneg fun t ht => ?_
    unfold f
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hV i).le k))
      (Finset.prod_nonneg fun q hq => (inv_pos.mpr
        (hp i q ((Finset.mem_powersetCard.mp ht).1 hq))).le)
  have h := Finset.prod_le_one₀ (s := Finset.univ) (fun i _ => hf i)
    (fun i _ => one_band (s i) (fun q => (p q)⁻¹) (fun q hq => (inv_pos.mpr (hp i q hq)).le)
      (hV i) k)
  rw [Finset.prod_univ_sum (fun i => (s i).powersetCard k) f] at h
  simpa only [f, normalizer, registerProduct, registers, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, div_eq_mul_inv] using h

variable {I J K : Type*}

/-- Sum of the squared coefficients over the two dyadic coordinates and all
registers, normalized by C². Missing states can be padded with zeros. -/
def energy (s : B → Finset ι) (p : ι → ℝ) (k : ℕ)
    (Mset : Finset I) (Nset : Finset J)
    (f : ℕ → (B → Finset ι) → I → J → ℝ) (n : ℕ) : ℝ :=
  normalizer s p k *
    ∑ g ∈ registers s k, ∑ i ∈ Mset, ∑ j ∈ Nset, f n g i j ^ 2

/-- The arithmetic input is just a product majorant, two second moment bounds
and the first-coordinate box. Neither the number of bands nor the number of
scales contributes a factor to this estimate. -/
theorem normalized_energy (s : B → Finset ι) (p : ι → ℝ) (k : ℕ)
    (hp : ∀ i, ∀ q ∈ s i, 0 < p q) (hV : ∀ i, 0 < ∑ q ∈ s i, (p q)⁻¹)
    (D : Finset ℕ) (Mset : Finset I) (Nset : Finset J)
    (m α : I → ℝ) (β : J → ℝ) (f : ℕ → (B → Finset ι) → I → J → ℝ)
    {Y A A' M : ℝ} (hY : 0 < Y) (hM : 0 < M)
    (hm : ∀ i ∈ Mset, M ≤ m i ∧ m i ≤ 2 * M)
    (hA : (∑ i ∈ Mset, α i ^ 2) ≤ A) (hA' : (∑ j ∈ Nset, β j ^ 2) ≤ A')
    (hf : ∀ n ∈ D, ∀ g ∈ registers s k, ∀ i ∈ Mset, ∀ j ∈ Nset,
      |f n g i j| ≤ |α i| * |β j|)
    (hbox : ∀ n ∈ D, ∀ g ∈ registers s k, ∀ i ∈ Mset, ∀ j ∈ Nset, f n g i j ≠ 0 →
      scale n * Y * M ≤ registerProduct p g * m i ∧
      registerProduct p g * m i ≤ 16 * (scale n * Y) * M) :
    (∑ n ∈ D, energy s p k Mset Nset f n / scale n) ≤ 96 * Y * A * A' := by
  classical
  have A0 : 0 ≤ A := (Finset.sum_nonneg fun i _ => sq_nonneg (α i)).trans hA
  have A0' : 0 ≤ A' := (Finset.sum_nonneg fun j _ => sq_nonneg (β j)).trans hA'
  let P := registerProduct (B := B) p
  let W := fun g => normalizer s p k / P g
  have hP : ∀ g ∈ registers s k, 0 < P g := by
    intro g hg
    have hg' : ∀ i, g i ∈ (s i).powersetCard k := Fintype.mem_piFinset.mp hg
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun q hq =>
      hp i q ((Finset.mem_powersetCard.mp (hg' i)).1 hq)
  have hW : ∀ g ∈ registers s k, 0 ≤ W g := by
    intro g hg
    exact div_nonneg (Finset.prod_nonneg fun i _ =>
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hV i).le k)) (hP g hg).le
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 96 * Y * A * A')
    (register_mass s p hp hV k))
  refine joint_energy D (registers s k) P W (energy s p k Mset Nset f)
    hY A0 A0' hW ?_
  intro n hn
  apply le_trans _ (box_energy D (registers s k) P W Mset Nset m α β (f n) hn hM
    (fun g hg => (hP g hg).le) hW hm hA hA' (hf n hn) (hbox n hn))
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  change _ ≤ normalizer s p k / P g * P g * _
  rw [div_mul_cancel₀ _ (hP g hg).ne']

/-- Compose normalized energy with the slope-interval estimate. This is the
endpoint summation with d₀ = 2^n and no remaining weight-normalization premise.
The inputs for c and q remain the trace and the interval spectral inequality. -/
theorem endpoint_from_boxes (s : B → Finset ι) (p : ι → ℝ) (k : ℕ)
    (hp : ∀ i, ∀ q ∈ s i, 0 < p q) (hV : ∀ i, 0 < ∑ q ∈ s i, (p q)⁻¹)
    (D : Finset ℕ) (Mset : Finset I) (Nset : Finset J)
    (m α : I → ℝ) (β : J → ℝ) (f : ℕ → (B → Finset ι) → I → J → ℝ)
    {Y A A' M : ℝ} (hY : 0 < Y) (hM : 0 < M) (hA0 : 0 < A) (hA0' : 0 < A')
    (hm : ∀ i ∈ Mset, M ≤ m i ∧ m i ≤ 2 * M)
    (hA : (∑ i ∈ Mset, α i ^ 2) ≤ A) (hA' : (∑ j ∈ Nset, β j ^ 2) ≤ A')
    (hf : ∀ n ∈ D, ∀ g ∈ registers s k, ∀ i ∈ Mset, ∀ j ∈ Nset,
      |f n g i j| ≤ |α i| * |β j|)
    (hbox : ∀ n ∈ D, ∀ g ∈ registers s k, ∀ i ∈ Mset, ∀ j ∈ Nset, f n g i j ≠ 0 →
      scale n * Y * M ≤ registerProduct p g * m i ∧
      registerProduct p g * m i ≤ 16 * (scale n * Y) * M)
    (V : ℕ → Finset K) (a b c q : ℕ → K → ℝ)
    {C T : ℝ} (R : ℕ) (hR : 1 ≤ R) (hD : D.Nonempty) (hC : 0 < C) (hT : 0 < T)
    (hn : ∀ n ∈ D, ∀ i ∈ V n, 0 ≤ a n i ∧ 0 ≤ b n i ∧ 0 ≤ c n i)
    (hq : ∀ n ∈ D, ∀ i ∈ V n,
      q n i ≤ (a n i) ^ (1 / 2 : ℝ) *
        (b n i) ^ (((R : ℝ) - 1) / (2 * R)) * (c n i) ^ (1 / (2 * (R : ℝ))))
    (ha : ∀ n ∈ D, (∑ i ∈ V n, a n i) ≤ C * (∑ i ∈ V n, b n i))
    (hb : ∀ n ∈ D, (∑ i ∈ V n, b n i) ≤ energy s p k Mset Nset f n)
    (hc : ∀ n ∈ D, (∑ i ∈ V n, c n i) ≤ scale n * T) :
    let E := 96 * Y * A * A'
    (∑ n ∈ D, (∑ i ∈ V n, q n i) / scale n) ≤
      (C * E) ^ (1 / 2 : ℝ) *
        E ^ (((R : ℝ) - 1) / (2 * R)) * ((D.card : ℝ) * T) ^ (1 / (2 * (R : ℝ))) := by
  dsimp only
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hRp : 0 < (R : ℝ) := by linarith
  have hD' : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hD
  have he : (∑ n ∈ D, (∑ i ∈ V n, b n i) / scale n) ≤ 96 * Y * A * A' := by
    apply le_trans _ (normalized_energy s p k hp hV D Mset Nset m α β f
      hY hM hm hA hA' hf hbox)
    exact Finset.sum_le_sum fun n hn' => div_le_div_of_nonneg_right (hb n hn') (scale_pos n).le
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
