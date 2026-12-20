import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Counting primes with a squarefree predecessor

The analytic input must supply prime values of `1 + 2*q*∏ s` at arbitrarily
large scales. The arithmetic consequences, including absence of collisions
between distinct sets of bands at one scale, are proved here.
-/

namespace Layers.Counting

open Finset

/-- The full layer includes predecessors that are not squarefree. -/
def layer (k : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (p - 1).primeFactors.card = k}

def value (s : Finset ℕ) (q : ℕ) : ℕ :=
  1 + 2 * q * ∏ r ∈ s, r

/-- The distinguished prime is larger than all the primes in the bands. -/
structure Valid (s : Finset ℕ) (q : ℕ) : Prop where
  prime : q.Prime
  large : 2 < q
  middle : ∀ r ∈ s, Nat.Prime r ∧ 2 < r ∧ r < q

variable {s t : Finset ℕ} {q u k : ℕ}

namespace Valid

theorem q_notMem (h : Valid s q) : q ∉ s :=
  fun hq => (lt_irrefl q) (h.middle q hq).2.2

theorem two_notMem (h : Valid s q) : 2 ∉ insert q s := by
  intro h2
  rcases mem_insert.mp h2 with heq | hs
  · exact h.large.ne heq
  · exact (lt_irrefl 2) (h.middle 2 hs).2.1

theorem all_prime (h : Valid s q) : ∀ r ∈ insert 2 (insert q s), Nat.Prime r := by
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · exact Nat.prime_two
  rcases mem_insert.mp hr with rfl | hr
  · exact h.prime
  · exact (h.middle r hr).1

theorem predecessor (h : Valid s q) :
    value s q - 1 = ∏ r ∈ insert 2 (insert q s), r := by
  rw [value, Nat.add_sub_cancel_left, prod_insert h.two_notMem,
    prod_insert h.q_notMem, Nat.mul_assoc]

theorem factors (h : Valid s q) :
    (value s q - 1).primeFactors = insert 2 (insert q s) := by
  rw [h.predecessor, Nat.primeFactors_prod h.all_prime]

theorem squarefree (h : Valid s q) : Squarefree (value s q - 1) := by
  rw [h.predecessor]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    change IsRelPrime a b
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (h.all_prime a ha) (h.all_prime b hb)).mpr hab
  · exact fun a ha => (h.all_prime a ha).squarefree

theorem card_factors (h : Valid s q) :
    (value s q - 1).primeFactors.card = s.card + 2 := by
  rw [h.factors, card_insert_of_notMem h.two_notMem, card_insert_of_notMem h.q_notMem]

theorem mem_layer (h : Valid s q) (hp : (value s q).Prime) (hs : s.card = k) :
    value s q ∈ layer (k + 2) :=
  ⟨hp, h.card_factors.trans (congrArg (· + 2) hs)⟩

theorem largest (h : Valid s q) :
    ∀ r ∈ (value s q - 1).primeFactors, r ≤ q := by
  rw [h.factors]
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · exact h.large.le
  rcases mem_insert.mp hr with rfl | hr
  · exact le_rfl
  · exact (h.middle r hr).2.2.le

theorem recover (h : Valid s q) :
    ((value s q - 1).primeFactors.filter fun r => 2 < r ∧ r < q) = s := by
  rw [h.factors]
  ext r
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨hr, h2, hq⟩
    exact (hr.resolve_left h2.ne').resolve_left hq.ne
  · exact fun hr => ⟨Or.inr (Or.inr hr), (h.middle r hr).2⟩

theorem le_of_value_eq (h : Valid s q) (g : Valid t u) (he : value s q = value t u) :
    q ≤ u := by
  apply g.largest q
  rw [← he, h.factors]
  exact mem_insert_of_mem (mem_insert_self q s)

/-- Each value determines the entire pair of prime data uniquely. -/
theorem unique (h : Valid s q) (g : Valid t u) (he : value s q = value t u) :
    s = t ∧ q = u := by
  have hqu := le_antisymm (h.le_of_value_eq g he) (g.le_of_value_eq h he.symm)
  subst u
  refine ⟨?_, rfl⟩
  calc
    s = ((value s q - 1).primeFactors.filter fun r => 2 < r ∧ r < q) := h.recover.symm
    _ = t := by rw [he, g.recover]

end Valid

/-- A bound on distinct valid representations in a finite window is a bound
on actual primes in that same window, with the extra squarefreeness property. -/
theorem card_le_window (W : Finset ℕ) (C : Finset (Finset ℕ × ℕ))
    (h : ∀ a ∈ C, Valid a.1 a.2 ∧ a.1.card = k ∧
        (value a.1 a.2).Prime ∧ value a.1 a.2 ∈ W) :
    C.card ≤ (W.filter fun p => p.Prime ∧ (p - 1).primeFactors.card = k + 2 ∧
        Squarefree (p - 1)).card := by
  let f : Finset ℕ × ℕ → ℕ := fun a => value a.1 a.2
  have hi : Set.InjOn f ↑C := by
    intro a ha b hb he
    obtain ⟨hs, hq⟩ := (h a ha).1.unique (h b hb).1 he
    exact Prod.ext hs hq
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro p hp
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  obtain ⟨hv, hk, hp, hw⟩ := h a ha
  exact mem_filter.mpr ⟨hw, hp, (hv.mem_layer hp hk).2, hv.squarefree⟩

section Bands

variable {ι : Type*} {B : ι → Set ℕ} {T U : Finset ι} {p : ℕ}

/-- A prime determines its band at the scale under consideration. -/
def Separated (B : ι → Set ℕ) : Prop :=
  ∀ i j r, r ∈ B i → r ∈ B j → i = j

def BandCandidate (B : ι → Set ℕ) (T : Finset ι) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (f : ι → ℕ) (q : ℕ), (∀ i ∈ T, f i ∈ B i) ∧
    Valid (T.image f) q ∧ p = 1 + 2 * q * ∏ i ∈ T, f i

theorem Separated.injOn (h : Separated B) {f : ι → ℕ} (hf : ∀ i ∈ T, f i ∈ B i) :
    Set.InjOn f ↑T := by
  intro i hi j hj he
  exact h i j (f j) (he ▸ hf i hi) (hf j hj)

theorem BandCandidate.representation (hc : BandCandidate B T p) (hb : Separated B) :
    ∃ (s : Finset ℕ) (q : ℕ), s.card = T.card ∧ Valid s q ∧ p = value s q ∧
      ∀ i, i ∈ T ↔ ∃ r ∈ s, r ∈ B i := by
  obtain ⟨_, f, q, hf, hv, he⟩ := hc
  have hi := hb.injOn hf
  refine ⟨T.image f, q, card_image_of_injOn hi, hv, ?_, ?_⟩
  · rw [value, prod_image hi, he]
  · intro i
    constructor
    · intro hit
      exact ⟨f i, mem_image_of_mem f hit, hf i hit⟩
    · rintro ⟨r, hr, hri⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
      exact (hb j i (f j) (hf j hj) hri) ▸ hj

/-- At a fixed scale, distinct subsets of bands cannot give the same prime. -/
theorem BandCandidate.unique_bands (hc : BandCandidate B T p)
    (hd : BandCandidate B U p) (hb : Separated B) : T = U := by
  obtain ⟨s, q, _, hs, he, hT⟩ := hc.representation hb
  obtain ⟨t, u, _, ht, he', hU⟩ := hd.representation hb
  have hst := (hs.unique ht (he.symm.trans he')).1
  subst t
  exact Finset.ext fun i => (hT i).trans (hU i).symm

theorem BandCandidate.result (hc : BandCandidate B T p) (hb : Separated B) :
    p ∈ layer (T.card + 2) ∧ Squarefree (p - 1) := by
  obtain ⟨s, q, hs, hv, he, _⟩ := hc.representation hb
  have hp := hc.1
  subst p
  exact ⟨hv.mem_layer hp hs, hv.squarefree⟩

/-- A uniform lower bound for each subset of bands gains the full binomial
factor when the subsets are combined in a single window. -/
theorem count_by_bands (hb : Separated B) (I : Finset ι) (W : Finset ℕ)
    (A : Finset ι → Finset ℕ) (r m : ℕ)
    (count : ∀ T ∈ I.powersetCard r, m ≤ (A T).card)
    (candidates : ∀ T ∈ I.powersetCard r, ∀ p ∈ A T, p ∈ W ∧ BandCandidate B T p) :
    I.card.choose r * m ≤ (W.filter fun p => p.Prime ∧
        (p - 1).primeFactors.card = r + 2 ∧ Squarefree (p - 1)).card := by
  have hd : (↑(I.powersetCard r) : Set (Finset ι)).PairwiseDisjoint A := by
    intro T hT U hU hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact hne ((candidates T hT p hp).2.unique_bands (candidates U hU p hp').2 hb)
  calc
    I.card.choose r * m = ∑ _T ∈ I.powersetCard r, m := by
      rw [sum_const, card_powersetCard, smul_eq_mul]
    _ ≤ ∑ T ∈ I.powersetCard r, (A T).card := sum_le_sum count
    _ = ((I.powersetCard r).biUnion A).card := (card_biUnion hd).symm
    _ ≤ _ := by
      apply card_le_card
      intro p hp
      obtain ⟨T, hT, hpT⟩ := mem_biUnion.mp hp
      obtain ⟨hw, hc⟩ := candidates T hT p hpT
      obtain ⟨hl, hsf⟩ := hc.result hb
      rw [(mem_powersetCard.mp hT).2] at hl
      exact mem_filter.mpr ⟨hw, hl.1, hl.2, hsf⟩

end Bands

/-- The precise unboundedness input needed by the final implication. -/
def UnboundedCandidates (r : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (s : Finset ℕ) (q : ℕ),
    s.card = r ∧ Valid s q ∧ (value s q).Prime ∧ N < value s q

theorem unbounded_of_bands {ι : Type*} {r : ℕ}
    (hu : ∀ N : ℕ, ∃ (B : ι → Set ℕ) (T : Finset ι) (p : ℕ),
      Separated B ∧ T.card = r ∧ BandCandidate B T p ∧ N < p) :
    UnboundedCandidates r := by
  intro N
  obtain ⟨B, T, p, hb, hT, hc, hp⟩ := hu N
  obtain ⟨s, q, hs, hv, he, _⟩ := hc.representation hb
  have hprime := hc.1
  subst p
  exact ⟨s, q, hs.trans hT, hv, hprime, hp⟩

theorem infinite_squarefree_layer {r : ℕ} (hu : UnboundedCandidates r) :
    {p : ℕ | p ∈ layer (r + 2) ∧ Squarefree (p - 1)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨s, q, hs, hv, hp, hn⟩ := hu N
  exact ⟨value s q, ⟨hv.mem_layer hp hs, hv.squarefree⟩, hn⟩

theorem infinite_layer {r : ℕ} (hu : UnboundedCandidates r) :
    (layer (r + 2)).Infinite :=
  (infinite_squarefree_layer hu).mono (fun _ hp => hp.1)

end Layers.Counting
