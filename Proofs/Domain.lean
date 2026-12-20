import RootDecompDefs479

/-!
# Restricting the path sums to their geometric support

The definitions here are those of Scott D. Hughes in RootDecompDefs479.
Each counted lattice point has a normalized root in the specified region.
An empty region therefore rules out an arithmetic contribution, even when
the region's boundary could have contained a lattice point. We retain all
nonempty regions, including those of measure zero.
-/

namespace Layers.Domain

open Count Dirty EngineRoot RootDecomp479
open scoped Classical

noncomputable section

variable {X : Data} {k : Kern} {ν : ℤ} {A B : ℝ} {R : ℕ}

/-- The completed lattice point has coordinates in the root box. -/
theorem point_mem_rootBox (hA : 0 < A) (hB : 0 < B) {Q : Vec}
    (hQ : Q ∈ boxPts A B) :
    ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∈ rootBox := by
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hQ).1
  have hu₁ : A ≤ (Q.1 : ℝ) := Int.ceil_le.mp (Finset.mem_Icc.mp hu).1
  have hu₂ : (Q.1 : ℝ) ≤ 16 * A := Int.le_floor.mp (Finset.mem_Icc.mp hu).2
  have hv₁ : B ≤ (Q.2 : ℝ) := Int.ceil_le.mp (Finset.mem_Icc.mp hv).1
  have hv₂ : (Q.2 : ℝ) ≤ 2 * B := Int.le_floor.mp (Finset.mem_Icc.mp hv).2
  have huR := hA.trans_le hu₁
  have huZ : 0 < Q.1 := by exact_mod_cast huR
  have hc₁ : 0 ≤ cOf Q := Int.emod_nonneg _ huZ.ne'
  have hc₂ : cOf Q < Q.1 := Int.emod_lt_of_pos _ huZ
  refine ⟨⟨?_, (div_le_iff₀ hA).mpr hu₂⟩, ⟨?_, (div_le_iff₀ hB).mpr hv₂⟩, ?_, ?_⟩
  · exact (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hu₁)
  · exact (le_div_iff₀ hB).mpr (by simpa only [one_mul] using hv₁)
  · exact div_nonneg (by exact_mod_cast hc₁) huR.le
  · rw [div_lt_iff₀ huR, one_mul]
    exact_mod_cast hc₂

/-- A witness counted by Ncount also identifies the same line at every
occurrence of a given site. -/
theorem ncount_support (hA : 0 < A) (hB : 0 < B) {p : PathV X R}
    (hn : Ncount X k ν A B R p ≠ 0) :
    Coherent X R p ∧ (Vset X k ν A B R p).Nonempty := by
  unfold Ncount at hn
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hb, hv, hl⟩ := Finset.mem_filter.mp hQ
  refine ⟨?_, _, point_mem_rootBox hA hB hb, hv⟩
  intro i j q hi hj
  exact (hl i q hi).symm.trans (hl j q hj)

theorem zero_of_empty (hA : 0 < A) (hB : 0 < B) {p : PathV X R}
    (he : Vset X k ν A B R p = ∅) :
    Ncount X k ν A B R p = 0 ∧ mainN X k ν A B R p = 0 := by
  constructor
  · by_contra hn
    exact (Set.not_nonempty_iff_eq_empty.mpr he) (ncount_support hA hB hn).2
  · simp [mainN, he]

/-- Any one point of the region supplies a single strip parameter for
all the vertices, even when the region has zero volume. -/
theorem strip_of_mem (hA : 0 < A) {p : PathV X R} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Vset X k ν A B R p) :
    0 ≤ q.2.2 ∧ q.2.2 < 1 ∧ ∀ i, 1 / 16 ≤ tau ((ν : ℝ) * q.2.2) (p i).1 ∧
      tau ((ν : ℝ) * q.2.2) (p i).1 ≤ 16 := by
  have hs : 1 ≤ q.1 ∧ q.1 ≤ 16 := hq.1.1
  refine ⟨hq.1.2.2.1, hq.1.2.2.2, ?_⟩
  intro i
  let t := tau ((ν : ℝ) * q.2.2) (p i).1
  have hlo : A ≤ A * q.1 * t := (hq.2 i).1.1
  have hhi : A * q.1 * t ≤ 16 * A := (hq.2 i).1.2.1
  have lo : 1 ≤ q.1 * t := by
    apply le_of_mul_le_mul_left _ hA
    rwa [mul_one, ← mul_assoc]
  have hi : q.1 * t ≤ 16 := by
    apply le_of_mul_le_mul_left _ hA
    rwa [← mul_assoc, mul_comm A 16]
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_right (zero_le_one.trans lo) (zero_lt_one.trans_le hs.1)
  change 1 / 16 ≤ t ∧ t ≤ 16
  constructor
  · linarith [mul_le_mul_of_nonneg_right hs.2 ht]
  · linarith [mul_le_mul_of_nonneg_right hs.1 ht]

/-- Apply this filter to any finite path set, including a set already
restricted to coherent paths. -/
def supported (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ)
    (s : Finset (PathV X R)) : Finset (PathV X R) :=
  s.filter fun p => (Vset X k ν A B R p).Nonempty ∧ pathW X k R p ≠ 0

theorem actual_restrict (hA : 0 < A) (hB : 0 < B) (s : Finset (PathV X R)) :
    (∑ p ∈ s, pathW X k R p * (Ncount X k ν A B R p : ℂ)) =
      ∑ p ∈ supported X k ν A B R s, pathW X k R p * (Ncount X k ν A B R p : ℂ) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hno
  by_cases hw : pathW X k R p = 0
  · simp [hw]
  by_cases hn : Ncount X k ν A B R p = 0
  · simp [hn]
  exact (hno (Finset.mem_filter.mpr ⟨hp, (ncount_support hA hB hn).2, hw⟩)).elim

theorem model_restrict (s : Finset (PathV X R)) :
    (∑ p ∈ s, (pathW X k R p).re * mainN X k ν A B R p) =
      ∑ p ∈ supported X k ν A B R s, (pathW X k R p).re * mainN X k ν A B R p := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hno
  by_cases hw : pathW X k R p = 0
  · simp [hw]
  have he : Vset X k ν A B R p = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hn =>
    hno (Finset.mem_filter.mpr ⟨hp, hn, hw⟩)
  simp [mainN, he]

theorem actual_coherent (hA : 0 < A) (hB : 0 < B) (s : Finset (PathV X R)) :
    (∑ p ∈ s, pathW X k R p * (Ncount X k ν A B R p : ℂ)) =
      ∑ p ∈ s.filter (Coherent X R), pathW X k R p * (Ncount X k ν A B R p : ℂ) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hno
  have hn : Ncount X k ν A B R p = 0 := by
    by_contra h
    exact hno (Finset.mem_filter.mpr ⟨hp, (ncount_support hA hB h).1⟩)
  simp [hn]

/-- The real discrepancy of the two expansions is a sum over one common
domain. Here the arithmetic sum starts with all closed paths, and the
model sum starts with the coherent ones. -/
theorem closed_comparison (hA : 0 < A) (hB : 0 < B) (T : ℝ) :
    (∑ p ∈ closedPaths X ν T R, pathW X k R p * (Ncount X k ν A B R p : ℂ)).re -
      (∑ p ∈ (closedPaths X ν T R).filter (Coherent X R),
        (pathW X k R p).re * mainN X k ν A B R p) =
      ∑ p ∈ supported X k ν A B R ((closedPaths X ν T R).filter (Coherent X R)),
        (pathW X k R p).re * ((Ncount X k ν A B R p : ℝ) - mainN X k ν A B R p) := by
  rw [actual_coherent hA hB, actual_restrict hA hB, model_restrict]
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, sub_zero, mul_sub, Finset.sum_sub_distrib]

/-- A uniform local estimate is needed only on this common domain. -/
theorem closed_comparison_le (hA : 0 < A) (hB : 0 < B) (T : ℝ) {err : ℝ}
    (he : ∀ p ∈ supported X k ν A B R ((closedPaths X ν T R).filter (Coherent X R)),
      |(Ncount X k ν A B R p : ℝ) - mainN X k ν A B R p| ≤ err) :
    |(∑ p ∈ closedPaths X ν T R, pathW X k R p * (Ncount X k ν A B R p : ℂ)).re -
      (∑ p ∈ (closedPaths X ν T R).filter (Coherent X R),
        (pathW X k R p).re * mainN X k ν A B R p)| ≤
      (∑ p ∈ supported X k ν A B R ((closedPaths X ν T R).filter (Coherent X R)),
        ‖pathW X k R p‖) * err := by
  rw [closed_comparison hA hB T, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro p hp
  rw [abs_mul]
  exact mul_le_mul (Complex.abs_re_le_norm _) (he p hp) (abs_nonneg _) (norm_nonneg _)

end

end Layers.Domain
