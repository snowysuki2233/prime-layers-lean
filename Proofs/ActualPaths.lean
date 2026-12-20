import RootDecompDefs479
import Proofs.Paths
import PathMassProof513

/-!
# Support of the closed walks in Hughes's root decomposition

The source of the paths here is the original `RootDecomp479.closedPaths`.
Only a nonzero weight and a nonempty test region are required in addition
to membership. In particular, the shared parameter is extracted from
`Vset`, and the determinant index is recovered from the original kernel,
with a sign change for an adjoint step. No symmetry of the cutoff is used.
-/

namespace Layers.Actual
open Reg Count Dirty Engine EngineRoot RootDecomp479

noncomputable section

variable {X : Data} {k : Kern} {ν : ℤ} {A B T T₀ : ℝ} {R : ℕ}

def detLabels (k : Kern) (T₀ : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊T₀ * k.Y⌋) ⌊T₀ * k.Y⌋

def divisor (X : Data) (G H : Finset (Site X)) : ℤ := DprodG X G H

private theorem mem_detLabels {t : ℤ} :
    t ∈ detLabels k T₀ ↔ |(t : ℝ)| ≤ T₀ * k.Y := by
  rw [detLabels, Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]

theorem detLabels_card (hY : 0 ≤ k.Y) (hT : 0 ≤ T₀) :
    ((detLabels k T₀).card : ℝ) ≤ 2 * (T₀ * k.Y) + 1 := by
  have hn : 0 ≤ ⌊T₀ * k.Y⌋ := Int.floor_nonneg.mpr (mul_nonneg hT hY)
  have hZ : ((detLabels k T₀).card : ℤ) = 2 * ⌊T₀ * k.Y⌋ + 1 := by
    unfold detLabels
    rw [Int.card_Icc_of_le (a := -⌊T₀ * k.Y⌋) (b := ⌊T₀ * k.Y⌋) (by omega)]
    ring
  have hr : ((detLabels k T₀).card : ℝ) = 2 * (⌊T₀ * k.Y⌋ : ℝ) + 1 := by exact_mod_cast hZ
  rw [hr]
  linarith [Int.floor_le (T₀ * k.Y)]

private theorem card_per_band (G : Finset (Site X)) (b : ℕ)
    (h : ∀ i : Fin X.K, (G.filter (fun q => q.1 = i)).card = b) :
    G.card = X.K * b := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Site X => q.1)
    (t := Finset.univ) (fun q _ => Finset.mem_univ _)]
  simp_rw [h]
  simp

theorem joined_differences (G H : Finset (Site X))
    (hg : IsG (setup X) G) (hh : IsG (setup X) H) (hj : JoinedG X G H) :
    (G \ H).card = X.K ∧ (H \ G).card = X.K := by
  have hg' := card_per_band G (X.J + 1) hg
  have hh' := card_per_band H (X.J + 1) hh
  have hi := card_per_band (G ∩ H) X.J hj
  have h₁ := Finset.card_sdiff_add_card_inter G H
  have h₂ := Finset.card_sdiff_add_card_inter H G
  rw [Finset.inter_comm H G] at h₂
  rw [Nat.mul_add, Nat.mul_one] at hg' hh'
  omega

private theorem step_label (hY : 0 < k.Y) (hψ : ∀ x, T₀ < |x| → k.ψ1 x = 0)
    {z z' : Vec} {G H : Finset (Site X)} (hw : stepW X k z z' G H ≠ 0) :
    ∃ t ∈ detLabels k T₀, Grid.det z z' = divisor X G H * t := by
  let d := DprodG X G H
  have hd : (d : ℤ) ∣ det z z' := by
    by_contra h
    unfold d at h
    exact hw (by simp [stepW, Psi, env, h])
  let t : ℤ := det z z' / d
  have hz : k.ψ1 ((t : ℝ) / k.Y) ≠ 0 := by
    intro h
    unfold t d at h
    exact hw (by simp [stepW, Psi, env, h])
  have ht : |(t : ℝ) / k.Y| ≤ T₀ := le_of_not_gt (fun h => hz (hψ _ h))
  rw [abs_div, abs_of_pos hY] at ht
  exact ⟨t, mem_detLabels.mpr ((div_le_iff₀ hY).mp ht), (Int.mul_ediv_cancel' hd).symm⟩

theorem path_label {p : PathV X R} (hY : 0 < k.Y)
    (hψ : ∀ x, T₀ < |x| → k.ψ1 x = 0) (hw : pathW X k R p ≠ 0) (i : Fin (2 * R)) :
    ∃ t ∈ detLabels k T₀, Grid.det (p i.castSucc).1 (p i.succ).1 =
      divisor X (p i.castSucc).2 (p i.succ).2 * t := by
  unfold pathW at hw
  have hi := Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ i)
  change (if (i : ℕ) % 2 = 0 then _ else _) ≠ 0 at hi
  split_ifs at hi
  · exact step_label hY hψ hi
  · have hr : stepW X k (p i.succ).1 (p i.castSucc).1
        (p i.succ).2 (p i.castSucc).2 ≠ 0 := by
      intro he
      exact hi (by rw [he, star_zero])
    obtain ⟨t, ht, he⟩ := step_label hY hψ hr
    refine ⟨-t, mem_detLabels.mpr (by simpa using mem_detLabels.mp ht), ?_⟩
    have hs (G H : Finset (Site X)) : divisor X G H = divisor X H G := by
      unfold divisor DprodG
      rw [Finset.inter_comm]
    rw [mul_neg, hs (p i.castSucc).2 (p i.succ).2, ← he]
    unfold Grid.det
    ring

private theorem step_window {z z' : Vec} {G H : Finset (Site X)}
    (hw : stepW X k z z' G H ≠ 0) :
    ((DprodG X G H) : ℝ) < 2 * k.d0 := by
  by_contra ht
  have hf : ¬(k.d0 ≤ (DprodG X G H : ℝ) ∧ (DprodG X G H : ℝ) < 2 * k.d0) :=
    fun h => ht h.2
  exact hw (by simp [stepW, Psi, env, hf])

theorem path_det_bound {p : PathV X R} (hT : 0 ≤ T₀) (hY : 0 < k.Y)
    (hψ : ∀ x, T₀ < |x| → k.ψ1 x = 0) (hw : pathW X k R p ≠ 0) (i : Fin (2 * R)) :
    |(Grid.det (p i.castSucc).1 (p i.succ).1 : ℝ)| ≤ 2 * k.d0 * (T₀ * k.Y) := by
  have hd : (DprodG X (p i.castSucc).2 (p i.succ).2 : ℝ) < 2 * k.d0 := by
    unfold pathW at hw
    have hi := Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ i)
    change (if (i : ℕ) % 2 = 0 then _ else _) ≠ 0 at hi
    split_ifs at hi
    · exact step_window hi
    · have hr : stepW X k (p i.succ).1 (p i.castSucc).1
          (p i.succ).2 (p i.castSucc).2 ≠ 0 := fun he => hi (by rw [he, star_zero])
      have hs := step_window hr
      unfold DprodG at hs ⊢
      rw [Finset.inter_comm] at hs
      exact hs
  obtain ⟨t, ht, he⟩ := path_label hY hψ hw i
  rw [he, divisor, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (mem_detLabels.mp ht) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hd.le (mul_nonneg hT hY.le))

private theorem real_strip {z : Vec} {s t r : ℝ} (hA : 0 < A)
    (hs : s ∈ Set.Icc (1 : ℝ) 16) (hw : InW A B (gEr ν A B s t r z)) :
    1 / 16 ≤ Grid.tau ((ν : ℝ) * r) z ∧ Grid.tau ((ν : ℝ) * r) z ≤ 16 := by
  let u := Grid.tau ((ν : ℝ) * r) z
  have h₁ : A ≤ A * s * u := hw.1
  have h₂ : A * s * u ≤ 16 * A := hw.2.1
  have hpos : 0 < A * s := mul_pos hA (lt_of_lt_of_le zero_lt_one hs.1)
  constructor
  · apply (mul_le_mul_iff_right₀ hpos).mp
    change A * s * (1 / 16) ≤ A * s * u
    linarith only [h₁, mul_le_mul_of_nonneg_left hs.2 hA.le]
  · apply (mul_le_mul_iff_right₀ hpos).mp
    change A * s * u ≤ A * s * 16
    linarith only [h₂, mul_le_mul_of_nonneg_left hs.1 hA.le]

/-- The supported-path hypotheses follow from the defining conditions on
the Hughes paths. The arithmetic coprimality and goodness tests are stronger
than what the grid argument requires. -/
theorem supported_of_closed {p : PathV X R} (hA : 0 < A) (hY : 0 < k.Y)
    (hψ : ∀ x, T₀ < |x| → k.ψ1 x = 0) (hp : p ∈ closedPaths X ν T R)
    (hw : pathW X k R p ≠ 0) (hv : (Vset X k ν A B R p).Nonempty) :
    Paths.Supported (Finset.univ : Finset (Site X)) X.K X.J (detLabels k T₀)
      (divisor X) (ν : ℝ) T p := by
  classical
  obtain ⟨hnode, h0, _, hj⟩ := Finset.mem_filter.mp hp
  have hn (i : Fin (2 * R + 1)) : ((p i).1 ∈ boxT T ∧ Cnu ν (p i).1) ∧
      IsG (setup X) (p i).2 := by
    have hni : p i ∈ nodeSet X ν T := Fintype.mem_piFinset.mp hnode i
    exact ⟨Finset.mem_filter.mp (Finset.mem_product.mp hni).1,
      (Finset.mem_filter.mp (Finset.mem_product.mp hni).2).2⟩
  have hg (i : Fin (2 * R + 1)) : IsG (setup X) (p i).2 := (hn i).2
  refine ⟨h0, card_per_band _ _ (hg 0), fun _ => Finset.subset_univ _, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hb, hc⟩ := (hn i).1
    refine ⟨hc.1, ?_⟩
    have hz := Finset.mem_Icc.mp (Finset.mem_product.mp hb).2
    rw [← abs_le, Int.le_floor, Int.cast_abs] at hz
    exact hz
  · obtain ⟨q, hbox, hq⟩ := hv
    exact ⟨q.2.2, hbox.2.2.1, hbox.2.2.2, fun i => real_strip hA hbox.1 (hq i).1⟩
  · intro i
    obtain ⟨h₁, h₂⟩ := joined_differences _ _ (hg i.castSucc) (hg i.succ) (hj i)
    exact ⟨h₁, h₂, path_label hY hψ hw i⟩


open Filter
open scoped Classical

theorem supported_by_det {p : PathV X R} (hA : 0 < A) (hY : 0 < k.Y)
    (hd₀ : 0 ≤ k.d0) (hT : 0 ≤ T₀)
    (hψ : ∀ x, T₀ < |x| → k.ψ1 x = 0) (hp : p ∈ closedPaths X ν T R)
    (hw : pathW X k R p ≠ 0) (hv : (Vset X k ν A B R p).Nonempty) :
    Paths.Supported (Finset.univ : Finset (Site X)) X.K X.J (detLabels k T₀)
      (divisor X) (ν : ℝ) (4096 * ((2 * R : ℕ) : ℝ) * (2 * k.d0 * (T₀ * k.Y))) p := by
  obtain ⟨h0, hc, hs, hb, ⟨r, hr, hr', hstrip⟩, hj⟩ :=
    supported_of_closed hA hY hψ hp hw hv
  refine ⟨h0, hc, hs, fun i => ⟨(hb i).1, ?_⟩, ⟨r, hr, hr', hstrip⟩, hj⟩
  exact Grid.coordinate_bound p (by positivity) h0 hstrip (path_det_bound hT hY hψ hw) i

/-- Counting distinct primes can only decrease the product, even if two
bands happen to have a prime in common. -/
theorem modulus_le_sites (p : PathV X R) :
    (modulus (primesOf X R p) : ℝ) ≤ ∏ a ∈ sitesOf X R p, (val a : ℝ) := by
  have h : modulus (primesOf X R p) ≤ ∏ a ∈ sitesOf X R p, val a := by
    apply Finset.prod_image_le_of_one_le (s := sitesOf X R p)
      (g := val (X := X)) (f := fun n => n)
    intro n hn
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp q.2.2).2.one_lt.le
  exact_mod_cast h

theorem sites_card {U : ℝ} (hu : 1 ≤ U)
    (hb : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ U) :
    ((Finset.univ : Finset (Site X)).card : ℝ) ≤ X.K * U := by
  rw [Finset.card_univ, Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin X.K, U := by
      apply Finset.sum_le_sum
      intro i _
      have h : P X i ⊆ Finset.Icc 1 ⌊U⌋₊ := by
        intro q hq
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_Icc.mpr ⟨h₂.one_lt.le, Nat.le_floor (hb i q h₁)⟩
      rw [Fintype.card_coe]
      have hc : (P X i).card ≤ ⌊U⌋₊ := by simpa using Finset.card_le_card h
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (zero_le_one.trans hu))
    _ = _ := by simp

private theorem budget_mono {u v x : ℝ} (h : u ≤ v) (hx : 0 ≤ Real.log x) :
    Paths.budget u x ≤ Paths.budget v x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx _))

private theorem local_scales {x : ℝ} (hL : 0 ≤ Real.log x) (K : ℕ)
    (hK : X.K = K) (hu : 1 ≤ Paths.budget 1 x) (hKu : (K : ℝ) ≤ Paths.budget 1 x)
    (hb : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Paths.budget 1 x)
    (hT : 0 ≤ T₀) (hT' : 2 * T₀ + 1 ≤ Paths.budget 1 x)
    (hY : 0 < k.Y) (hY' : k.Y ≤ Paths.budget K x)
    (hd : 0 ≤ k.d0) (hd' : k.d0 ≤ Paths.budget K x ^ X.J) :
    2 * k.d0 * (T₀ * k.Y) ≤ Paths.budget (2 * K + 1) x ^ (X.J + 1) ∧
    ((Finset.univ : Finset (Site X)).card : ℝ) ^ K ≤ Paths.budget (2 * K + 1 + 1) x ∧
    2 * (T₀ * k.Y) + 1 ≤ Paths.budget (2 * K + 1 + 1) x := by
  have hv : 1 ≤ Paths.budget K x := Real.one_le_exp (by positivity)
  have hc : 2 * (T₀ * k.Y) + 1 ≤ Paths.budget (2 * K + 1) x := by
    calc
      _ ≤ (2 * T₀ + 1) * Paths.budget K x := by
        linarith only [mul_le_mul_of_nonneg_left hY' hT, hv]
      _ ≤ Paths.budget 1 x * Paths.budget K x :=
        mul_le_mul_of_nonneg_right hT' (zero_le_one.trans hv)
      _ ≤ _ := by rw [Paths.budget_mul]; exact budget_mono (by linarith) hL
  refine ⟨?_, ?_, hc.trans (budget_mono (by linarith) hL)⟩
  · rw [pow_succ]
    have hD : k.d0 ≤ Paths.budget (2 * K + 1) x ^ X.J :=
      hd'.trans (pow_le_pow_left₀ (zero_le_one.trans hv) (budget_mono (by linarith) hL) _)
    rw [mul_comm 2 k.d0, mul_assoc]
    exact mul_le_mul hD (by linarith only [hc]) (by positivity) (hd.trans hD)
  · have ha := sites_card hu hb
    rw [← hK] at hKu
    calc
      _ ≤ (Paths.budget 1 x * Paths.budget 1 x) ^ K := pow_le_pow_left₀
        (by positivity) (ha.trans (mul_le_mul_of_nonneg_right hKu (zero_le_one.trans hu))) _
      _ ≤ _ := by
        rw [Paths.budget_mul, Paths.budget_pow]
        exact budget_mono (by linarith) hL


/-- The two subpower estimates for the original path data. The finite set
S may impose additional conditions such as coherence. No bound on the
initial box size T is needed. All band and kernel data may depend on x. -/
theorem actual_u3 (K : ℕ) (ν : ℤ) {v T₀ ηm ψm ε : ℝ}
    (hv : 0 < v) (hT : 0 ≤ T₀) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (X : Data) (k : Kern) (A B T L A₀ : ℝ)
      (S : Finset (PathV X (Paths.R x))),
      X.K = K → X.J = Paths.J x → 0 < A → 0 < k.Y → k.Y ≤ Paths.budget K x →
      0 ≤ k.d0 → k.d0 ≤ Paths.budget K x ^ X.J →
      (∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Paths.budget 1 x) → (∀ i, v ≤ Vb X i) →
      k.cmp = cmpM1 L A₀ k.Y → (∀ t, |k.η t| ≤ ηm) → (∀ t, |k.ψ1 t| ≤ ψm) →
      (∀ t, T₀ < |t| → k.ψ1 t = 0) →
      (∀ p ∈ S, p ∈ closedPaths X ν T (Paths.R x) ∧ pathW X k (Paths.R x) p ≠ 0 ∧
        (Vset X k ν A B (Paths.R x) p).Nonempty) →
      Reg.C (setup X)^2 * ∑ p ∈ S, ‖pathW X k (Paths.R x) p‖ ≤ x ^ ε ∧
        ∀ p ∈ S, (modulus (primesOf X (Paths.R x) p) : ℝ) ≤ x ^ ε := by
  have ht := Paths.budget_tendsto (by norm_num : (0 : ℝ) < 1)
  filter_upwards [Paths.u3 (show 0 ≤ 2 * (K : ℝ) + 1 by positivity) hv he K ν,
      Real.tendsto_log_atTop.eventually_ge_atTop 0, ht.eventually_ge_atTop 1,
      ht.eventually_ge_atTop (K : ℝ), ht.eventually_ge_atTop (2 * T₀ + 1),
      ht.eventually_ge_atTop (v⁻¹ ^ K * (2 * ηm ^ 2 * ψm))] with x hu3 hL hu hKu hT' hw
  intro X k A B T L A₀ S hK hJ hA hY hY' hd hd' hb hV hc hη hψ hs hS
  obtain ⟨hscale, ha, hds⟩ := local_scales hL K hK hu hKu hb hT hT' hY hY' hd hd'
  rw [hJ] at hscale
  have hC := PathMassProof513.C_sq_le X v hv hV
  conv_rhs at hC => rw [hJ, hK]
  have hbu : Paths.budget 1 x ≤ Paths.budget (2 * (K : ℝ) + 1 + 1) x :=
    budget_mono (by linarith) hL
  have hsupp (p : PathV X (Paths.R x)) (hp : p ∈ S) :
      Paths.Supported (Finset.univ : Finset (Site X)) K (Paths.J x) (detLabels k T₀)
        (divisor X) (ν : ℝ)
        (4096 * ((2 * Paths.R x : ℕ) : ℝ) * (2 * k.d0 * (T₀ * k.Y))) p := by
    obtain ⟨hp',hw',hv'⟩ := hS p hp
    rw [← hK, ← hJ]
    exact supported_by_det hA hY hd hT hs hp' hw' hv'
  have hstep (z z' : Vec) (G H : Finset (Site X)) :
      ‖stepW X k z z' G H‖ ≤ Paths.budget (2 * (K : ℝ) + 1 + 1) x := by
    have h := PathMassProof513.norm_stepW_le X k L A₀ ηm ψm v hc hη hψ hv hV z z' G H
    conv_rhs at h => rw [hK]
    exact h.trans (hw.trans hbu)
  obtain ⟨hm, hprod⟩ := hu3 (Site X) Finset.univ (detLabels k T₀) (divisor X)
    (2 * k.d0 * (T₀ * k.Y)) _ (Reg.C (setup X)^2) (fun a => (val a : ℝ))
    S (fun p => ‖pathW X k (Paths.R x) p‖) (by positivity) hscale le_rfl hsupp
    (sq_nonneg _) hC ha ((detLabels_card hY.le hT).trans hds)
    (fun a _ => ⟨Nat.cast_nonneg _, (hb a.1 a.2.1 (Finset.mem_filter.mp a.2.2).1).trans hbu⟩)
    (fun p _ => PathMassProof513.norm_pathW_le X k _ _ hstep p)
  exact ⟨hm, fun p hp => (modulus_le_sites p).trans (hprod p hp)⟩

end
end Layers.Actual
