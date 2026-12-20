import RootPathMass479

/-!
# Proof of the frozen `RootDecomp479.PathMass` (node n73), unit.

The bound is the product of five elementary estimates:
1. `C(setup X)^2 ≤ (v0⁻¹^(J+1) (J+1)!)^K`, from `Vb X i ≥ v0 > 0`;
2. `0 ≤ edgeC X ≤ v0⁻¹^K`;
3. `‖cmpM1 L A0 Y n‖ ≤ vol(M1) ≤ 1`, since `M1 ⊆ [0,1)` (no integrability needed);
4. `|env| ≤ ηm^2 ψm` (the window `d0 ≤ D < 2 d0` forces `0 < d0/D ≤ 1`), so
 `‖Psi‖ ≤ 2 ηm^2 ψm`, `‖stepW‖ ≤ v0⁻¹^K (2 ηm^2 ψm)` and `‖pathW‖ ≤ (v0⁻¹^K (2 ηm^2 ψm))^(2R)`;
5. `#closedPaths ≤ #nodeSet^(2R+1)`, `#boxT T ≤ (2T+1)^2`, and the lists number at most
 `(#sites)^(K(J+1)) ≤ (K Pmax)^(K(J+1))`.
-/

namespace PathMassProof513

open Reg Count Dirty Engine EngineRoot Matrix RootDecomp479

/-- Step 3: the comparison coefficient has norm at most `1`. -/
theorem norm_cmpM1_le (L A0 Y : ℝ) (n : ℤ) : ‖cmpM1 L A0 Y n‖ ≤ 1 := by
  unfold cmpM1
  have hsub : M1 L A0 Y ⊆ Set.Ico (0 : ℝ) 1 := fun θ h => ⟨h.1, h.2.1⟩
  have hvol : MeasureTheory.volume (M1 L A0 Y) ≤ 1 := by
    calc MeasureTheory.volume (M1 L A0 Y) ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
          MeasureTheory.measure_mono hsub
      _ = 1 := by rw [Real.volume_Ico]; simp
  calc ‖∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))‖
      ≤ ∫ θ in M1 L A0 Y, ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ θ in M1 L A0 Y, (1 : ℝ) := by
        congr 1
        funext θ
        have h : (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) =
            ((2 * Real.pi * θ * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
    _ = (MeasureTheory.volume (M1 L A0 Y)).toReal := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
    _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hvol)

/-- Step 4a: the common factor of the kernel is at most `ηm^2 ψm` in absolute value. -/
theorem abs_env_le (k : Kern) (ηm ψm : ℝ) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm := by positivity
  unfold env
  split_ifs with hdiv hwin
  · obtain ⟨h1, h2⟩ := hwin
    have hD0 : (0 : ℝ) ≤ (Dd : ℝ) := Nat.cast_nonneg _
    have hd0 : 0 < k.d0 := by linarith
    have hDpos : (0 : ℝ) < (Dd : ℝ) := lt_of_lt_of_le hd0 h1
    have hq : |k.d0 / (Dd : ℝ)| ≤ 1 := by
      rw [abs_of_pos (div_pos hd0 hDpos)]
      exact (div_le_one hDpos).2 h1
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_one, mul_one]
    calc |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| * |k.η ((b : ℝ) / k.Y)| *
          |k.ψ1 (((det z z' / (Dd : ℤ) : ℤ) : ℝ) / k.Y)|
        ≤ 1 * ηm * ηm * ψm := by
          apply mul_le_mul _ (hψ _) (abs_nonneg _) (by positivity)
          apply mul_le_mul _ (hη _) (abs_nonneg _) (by positivity)
          exact mul_le_mul hq (hη _) (abs_nonneg _) zero_le_one
      _ = ηm ^ 2 * ψm := by ring
  · simpa using h0
  · simpa using h0

/-- Step 4b: with the paper's comparison coefficient, `‖Psi‖ ≤ 2 ηm^2 ψm`. -/
theorem norm_Psi_le (k : Kern) (L A0 ηm ψm : ℝ) (hcmp : k.cmp = cmpM1 L A0 k.Y)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : ‖Psi k z z' Dd a b‖ ≤ 2 * ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm := by positivity
  unfold Psi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbr : ‖(if det z z' / (Dd : ℤ) = (b : ℤ) - (a : ℤ) then (1 : ℂ) else 0) -
      k.cmp (det z z' / (Dd : ℤ) - (b : ℤ) + (a : ℤ))‖ ≤ 2 := by
    calc _ ≤ ‖(if det z z' / (Dd : ℤ) = (b : ℤ) - (a : ℤ) then (1 : ℂ) else 0)‖ +
          ‖k.cmp (det z z' / (Dd : ℤ) - (b : ℤ) + (a : ℤ))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          apply add_le_add
          · split_ifs <;> simp
          · rw [hcmp]; exact norm_cmpM1_le _ _ _ _
      _ = 2 := by norm_num
  calc |env k z z' Dd a b| * _ ≤ (ηm ^ 2 * ψm) * 2 :=
        mul_le_mul (abs_env_le k ηm ψm hη hψ z z' Dd a b) hbr (norm_nonneg _) h0
    _ = 2 * ηm ^ 2 * ψm := by ring

/-- Step 2: `0 ≤ edgeC X ≤ v0⁻¹^K`. -/
theorem edgeC_bounds (X : Data) (v0 : ℝ) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) :
    0 ≤ edgeC X ∧ edgeC X ≤ v0⁻¹ ^ X.K := by
  unfold edgeC
  have hJ : (1 : ℝ) ≤ (X.J : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) X.J; linarith
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin X.K)), 0 ≤ (Vb X i * ((X.J : ℝ) + 1))⁻¹ := by
    intro i _
    have : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
    positivity
  refine ⟨Finset.prod_nonneg hf, ?_⟩
  calc ∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹ ≤ ∏ _i : Fin X.K, v0⁻¹ := by
        apply Finset.prod_le_prod₀ hf
        intro i _
        have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
        apply inv_anti₀ hv0
        calc v0 ≤ Vb X i := hV i
          _ = Vb X i * 1 := (mul_one _).symm
          _ ≤ Vb X i * ((X.J : ℝ) + 1) := mul_le_mul_of_nonneg_left hJ hVi.le
    _ = v0⁻¹ ^ X.K := by simp

/-- Steps 2 and 4: every step weight is at most `v0⁻¹^K (2 ηm^2 ψm)`. -/
theorem norm_stepW_le (X : Data) (k : Kern) (L A0 ηm ψm v0 : ℝ) (hcmp : k.cmp = cmpM1 L A0 k.Y)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (z z' : Vec) (G G' : Finset (Site X)) :
    ‖stepW X k z z' G G'‖ ≤ v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm) := by
  unfold stepW
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨he0, he1⟩ := edgeC_bounds X v0 hv0 hV
  rw [abs_of_nonneg he0]
  exact mul_le_mul he1 (norm_Psi_le k L A0 ηm ψm hcmp hη hψ _ _ _ _ _) (norm_nonneg _)
    (pow_nonneg (inv_nonneg.2 hv0.le) _)

/-- Step 4c: a path weight is at most the `2R`-th power of a step bound. -/
theorem norm_pathW_le (X : Data) (k : Kern) (R : ℕ) (B : ℝ)
    (hB : ∀ z z' G G', ‖stepW X k z z' G G'‖ ≤ B) (p : PathV X R) :
    ‖pathW X k R p‖ ≤ B ^ (2 * R) := by
  unfold pathW
  rw [norm_prod]
  calc ∏ j : Fin (2 * R), ‖(if (j : ℕ) % 2 = 0 then
          stepW X k (p j.castSucc).1 (p j.succ).1 (p j.castSucc).2 (p j.succ).2
        else star (stepW X k (p j.succ).1 (p j.castSucc).1 (p j.succ).2 (p j.castSucc).2))‖
      ≤ ∏ _j : Fin (2 * R), B := by
        apply Finset.prod_le_prod₀
        · intro j _; exact norm_nonneg _
        · intro j _
          split_ifs
          · exact hB _ _ _ _
          · rw [norm_star]; exact hB _ _ _ _
    _ = B ^ (2 * R) := by simp

/-- Step 1: `C(setup X)^2 ≤ (v0⁻¹^(J+1) (J+1)!)^K`. -/
theorem C_sq_le (X : Data) (v0 : ℝ) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) :
    C (setup X) ^ 2 ≤ (v0⁻¹ ^ (X.J + 1) * ((X.J + 1).factorial : ℝ)) ^ X.K := by
  unfold C
  show (∏ i : Fin X.K, Real.sqrt ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ))) ^ 2 ≤ _
  rw [← Finset.prod_pow]
  have hfac : (0 : ℝ) < ((X.J + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc ∏ i : Fin X.K, Real.sqrt ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ)) ^ 2
      = ∏ i : Fin X.K, ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ)) := by
        apply Finset.prod_congr rfl
        intro i _
        have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
        rw [Real.sq_sqrt]
        positivity
    _ ≤ ∏ _i : Fin X.K, (v0⁻¹ ^ (X.J + 1) * ((X.J + 1).factorial : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
          positivity
        · intro i _
          have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
          apply mul_le_mul_of_nonneg_right _ hfac.le
          rw [← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.2 hVi.le) (inv_anti₀ hv0 (hV i)) _
    _ = _ := by simp

/-- Step 5a: the box `boxT T` has at most `(2T+1)^2` points for `T ≥ 0`. -/
theorem card_boxT_le (T : ℝ) (hT : 0 ≤ T) : ((boxT T).card : ℝ) ≤ (2 * T + 1) ^ 2 := by
  unfold boxT
  rw [Finset.card_product, Int.card_Icc]
  have hf : (0 : ℤ) ≤ ⌊T⌋ := Int.floor_nonneg.2 hT
  have hfl : ((⌊T⌋ : ℤ) : ℝ) ≤ T := Int.floor_le T
  have hfr : (0 : ℝ) ≤ ((⌊T⌋ : ℤ) : ℝ) := by exact_mod_cast hf
  have key : (((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℝ) = 2 * ((⌊T⌋ : ℤ) : ℝ) + 1 := by
    have h3 : (0 : ℤ) ≤ ⌊T⌋ + 1 - -⌊T⌋ := by omega
    have h4 : (((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℤ) = ⌊T⌋ + 1 - -⌊T⌋ := Int.toNat_of_nonneg h3
    have h5 : (((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℝ) =
        ((((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
    rw [h5, h4]
    push_cast
    ring
  rw [Nat.cast_mul, key, ← sq]
  have h1 : 0 ≤ 2 * ((⌊T⌋ : ℤ) : ℝ) + 1 := by linarith
  have h2 : 2 * ((⌊T⌋ : ℤ) : ℝ) + 1 ≤ 2 * T + 1 := by linarith
  exact pow_le_pow_left₀ h1 h2 2

/-- Step 5b: a finite set of lists has at most `(K Pmax)^(K(J+1))` elements. -/
theorem card_lists_le (X : Data) (Pmax : ℝ) (hP : 1 ≤ Pmax)
    (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax)
    (S : Finset (Finset (Site X))) (hS : ∀ G ∈ S, IsG (setup X) G) :
    (S.card : ℝ) ≤ ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) := by
  classical
  -- every list has exactly `K (J+1)` sites
  have hcard : ∀ G ∈ S, G.card = X.K * (X.J + 1) := by
    intro G hG
    have hGi := hS G hG
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Site X => q.1)
      (t := (Finset.univ : Finset (Fin X.K))) (fun q _ => Finset.mem_univ _)]
    have h : ∀ i ∈ (Finset.univ : Finset (Fin X.K)),
        (G.filter (fun q : Site X => q.1 = i)).card = X.J + 1 := fun i _ => hGi i
    rw [Finset.sum_congr rfl h]
    simp
  have hsub : S ⊆ Finset.powersetCard (X.K * (X.J + 1)) (Finset.univ : Finset (Site X)) := by
    intro G hG
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hcard G hG⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_powersetCard, Finset.card_univ] at h1
  have h2 := Nat.choose_le_pow (Fintype.card (Site X)) (X.K * (X.J + 1))
  -- each band has at most `Pmax` primes
  have hPi : ∀ i, ((P X i).card : ℝ) ≤ Pmax := by
    intro i
    have hsubP : P X i ⊆ Finset.Icc 1 ⌊Pmax⌋₊ := by
      intro q hq
      rw [P, Finset.mem_filter] at hq
      rw [Finset.mem_Icc]
      exact ⟨hq.2.one_lt.le, Nat.le_floor (hband i q hq.1)⟩
    calc ((P X i).card : ℝ) ≤ ((Finset.Icc 1 ⌊Pmax⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubP
      _ = (⌊Pmax⌋₊ : ℝ) := by simp
      _ ≤ Pmax := Nat.floor_le (by linarith)
  have h3 : (Fintype.card (Site X) : ℝ) ≤ (X.K : ℝ) * Pmax := by
    rw [Fintype.card_sigma]
    push_cast
    calc ∑ i : Fin X.K, (Fintype.card {p // p ∈ P X i} : ℝ) ≤ ∑ _i : Fin X.K, Pmax := by
          apply Finset.sum_le_sum
          intro i _
          rw [Fintype.card_coe]
          exact hPi i
      _ = (X.K : ℝ) * Pmax := by simp
  calc (S.card : ℝ) ≤ ((Fintype.card (Site X) ^ (X.K * (X.J + 1)) : ℕ) : ℝ) := by
        exact_mod_cast le_trans h1 h2
    _ = (Fintype.card (Site X) : ℝ) ^ (X.K * (X.J + 1)) := by push_cast; rfl
    _ ≤ ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _

/-- Step 5c: the admissible vertices. -/
theorem card_nodeSet_le (X : Data) (ν : ℤ) (T Pmax : ℝ) (hT : 0 ≤ T) (hP : 1 ≤ Pmax)
    (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) :
    ((nodeSet X ν T).card : ℝ) ≤ (2 * T + 1) ^ 2 * ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) := by
  classical
  let S0 : Finset (Finset (Site X)) := Finset.univ.filter (fun G => IsG (setup X) G)
  have hsub : nodeSet X ν T ⊆ (boxT T) ×ˢ S0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 h1).1,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h2).2⟩⟩
  have hc : (nodeSet X ν T).card ≤ (boxT T).card * S0.card := by
    calc (nodeSet X ν T).card ≤ ((boxT T) ×ˢ S0).card := Finset.card_le_card hsub
      _ = (boxT T).card * S0.card := Finset.card_product _ _
  have hS0 : (S0.card : ℝ) ≤ ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) :=
    card_lists_le X Pmax hP hband S0 (fun G hG => (Finset.mem_filter.1 hG).2)
  calc ((nodeSet X ν T).card : ℝ) ≤ ((boxT T).card : ℝ) * (S0.card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := mul_le_mul (card_boxT_le T hT) hS0 (Nat.cast_nonneg _) (by positivity)

/-- Step 5d: closed paths are sequences of `2R+1` admissible vertices. -/
theorem card_closedPaths_le (X : Data) (ν : ℤ) (T : ℝ) (R : ℕ) :
    (closedPaths X ν T R).card ≤ (nodeSet X ν T).card ^ (2 * R + 1) := by
  classical
  have hsub : closedPaths X ν T R ⊆
      Fintype.piFinset (fun _ : Fin (2 * R + 1) => nodeSet X ν T) := by
    intro p hp
    exact (Finset.mem_filter.1 hp).1
  calc (closedPaths X ν T R).card
      ≤ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => nodeSet X ν T)).card :=
        Finset.card_le_card hsub
    _ = (nodeSet X ν T).card ^ (2 * R + 1) := by simp

/-- The frozen statement `RootDecomp479.PathMass`. -/
theorem pathMass : PathMass := by
  intro X k ν T L A0 ηm ψm v0 Pmax R hcmp hη hψ hv0 hV hP hband hT
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hB0 : 0 ≤ v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm) :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 hv0.le) _) (by positivity)
  have hstep := norm_stepW_le X k L A0 ηm ψm v0 hcmp hη hψ hv0 hV
  have hpath := norm_pathW_le X k R _ hstep
  have hsum : ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤
      ((closedPaths X ν T R).card : ℝ) * (v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm)) ^ (2 * R) := by
    calc _ ≤ ∑ _p ∈ closedPaths X ν T R, (v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm)) ^ (2 * R) :=
          Finset.sum_le_sum (fun p _ => hpath p)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN0 : 0 ≤ (2 * T + 1) ^ 2 * ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) := by
    have : (0 : ℝ) ≤ (X.K : ℝ) * Pmax := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    positivity
  have hcount : ((closedPaths X ν T R).card : ℝ) ≤
      ((2 * T + 1) ^ 2 * ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1))) ^ (2 * R + 1) := by
    calc ((closedPaths X ν T R).card : ℝ) ≤ ((nodeSet X ν T).card : ℝ) ^ (2 * R + 1) := by
          exact_mod_cast card_closedPaths_le X ν T R
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_nodeSet_le X ν T Pmax hT hP hband) _
  have hC := C_sq_le X v0 hv0 hV
  have hC0 : 0 ≤ C (setup X) ^ 2 := sq_nonneg _
  have hCb0 : 0 ≤ (v0⁻¹ ^ (X.J + 1) * ((X.J + 1).factorial : ℝ)) ^ X.K :=
    pow_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 hv0.le) _) (Nat.cast_nonneg _)) _
  calc C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖
      ≤ C (setup X) ^ 2 *
          (((closedPaths X ν T R).card : ℝ) * (v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm)) ^ (2 * R)) :=
        mul_le_mul_of_nonneg_left hsum hC0
    _ ≤ (v0⁻¹ ^ (X.J + 1) * ((X.J + 1).factorial : ℝ)) ^ X.K *
          (((2 * T + 1) ^ 2 * ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1))) ^ (2 * R + 1) *
            (v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm)) ^ (2 * R)) := by
        apply mul_le_mul hC _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _)) hCb0
        exact mul_le_mul_of_nonneg_right hcount (pow_nonneg hB0 _)
    _ = massExpl X.K X.J R v0 Pmax T ηm ψm := by
        unfold massExpl
        ring

end PathMassProof513
