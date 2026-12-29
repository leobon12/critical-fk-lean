import CriticalFK.S18StatementsUnits

/-! P381: block contraction (U9.6d), the dyadic extension (E9.13) and the diagonal
extraction (E9.14). No hypotheses. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P381

/-- A dyadic power bound forces divergence. -/
theorem tendsto_of_power {a : ℕ → ℝ} {σ K : ℝ} (ha : ∀ j, 0 < a j) (hσ : 0 < σ) (hK : 0 < K)
    (h : ∀ j' j : ℕ, j' ≤ j → a j' / a j ≤ K * (2 : ℝ) ^ (-σ * ((j - j' : ℕ) : ℝ))) :
    Tendsto a atTop atTop := by
  have hb : 1 < (2 : ℝ) ^ σ := Real.one_lt_rpow one_lt_two hσ
  refine tendsto_atTop_mono (fun j => ?_)
    ((tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop (div_pos (ha 0) hK))
  have h0 := h 0 j (Nat.zero_le j)
  rw [Nat.sub_zero, neg_mul, Real.rpow_neg two_pos.le, Real.rpow_mul two_pos.le,
    Real.rpow_natCast, div_le_iff₀ (ha j)] at h0
  have hp : 0 < ((2 : ℝ) ^ σ) ^ j := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  calc a 0 * ((2 : ℝ) ^ σ) ^ j ≤ K * (((2 : ℝ) ^ σ) ^ j)⁻¹ * a j * ((2 : ℝ) ^ σ) ^ j :=
        mul_le_mul_of_nonneg_right h0 hp.le
    _ = a j * K := by field_simp

/-- Finitely many early terms cost only a constant. -/
theorem absorb {b : ℕ → ℝ} (hb : ∀ j, 0 < b j) (J : ℕ) :
    (∃ K : ℝ, 0 < K ∧ ∀ j' j, J ≤ j' → j' ≤ j → b j' ≤ K * b j) →
    ∃ K : ℝ, 0 < K ∧ ∀ j' j, j' ≤ j → b j' ≤ K * b j := by
  induction J with
  | zero => rintro ⟨K, hK, h⟩; exact ⟨K, hK, fun j' j => h j' j (Nat.zero_le _)⟩
  | succ J ih =>
    rintro ⟨K, hK, h⟩
    refine ih ⟨max 1 (max K (b J / b (J + 1) * K)), by positivity, fun j' j hJ hj => ?_⟩
    have hbj := (hb j).le
    rcases hJ.eq_or_lt with rfl | hJ
    · rcases hj.eq_or_lt with rfl | hj
      · nlinarith [le_max_left 1 (max K (b J / b (J + 1) * K))]
      · calc b J = b J / b (J + 1) * b (J + 1) := (div_mul_cancel₀ _ (hb _).ne').symm
          _ ≤ b J / b (J + 1) * (K * b j) :=
            mul_le_mul_of_nonneg_left (h _ _ le_rfl hj) (div_pos (hb _) (hb _)).le
          _ = b J / b (J + 1) * K * b j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hbj
    · exact (h _ _ hJ hj).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hbj)

theorem U9_6d_of : S18.U9_6d := by
  intro a σ M m J ha hσ hM hm h
  set c : ℝ := (2 : ℝ) ^ σ with hc
  have hc1 : 1 < c := Real.one_lt_rpow one_lt_two hσ
  have hc0 : 0 < c := one_pos.trans hc1
  have hpow (n : ℕ) : (2 : ℝ) ^ (-σ * (n : ℝ)) = (c ^ n)⁻¹ := by
    rw [neg_mul, Real.rpow_neg two_pos.le, Real.rpow_mul two_pos.le, Real.rpow_natCast]
  set b : ℕ → ℝ := fun j => a j / c ^ j with hbdef
  have hb (j) : 0 < b j := div_pos (ha j) (by positivity)
  set L : ℝ := M * c with hL
  have hL1 : 1 ≤ L := by nlinarith
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hstep (j) (hj : J ≤ j) : b j ≤ L * b (j + 1) := by
    have h1 := (div_le_iff₀ (ha _)).1 (h j hj).1
    have e : L * b (j + 1) = M * a (j + 1) / c ^ j := by
      simp only [hbdef, hL]; field_simp; ring
    rw [e]; exact div_le_div_of_nonneg_right h1 (by positivity)
  have hblock (j) (hj : J ≤ j) : b j ≤ b (j + m) := by
    have h1 := (div_le_iff₀ (ha _)).1 (h j hj).2
    rw [hpow] at h1
    have e : b (j + m) = (c ^ m)⁻¹ * a (j + m) / c ^ j := by
      simp only [hbdef, pow_add]; field_simp
    rw [e]; exact div_le_div_of_nonneg_right h1 (by positivity)
  have hsmall (n : ℕ) : ∀ j, J ≤ j → b j ≤ L ^ n * b (j + n) := by
    induction n with
    | zero => intro j _; simp
    | succ n ih =>
      intro j hj
      calc b j ≤ L ^ n * b (j + n) := ih j hj
        _ ≤ L ^ n * (L * b (j + n + 1)) :=
          mul_le_mul_of_nonneg_left (hstep _ (by omega)) (by positivity)
        _ = L ^ (n + 1) * b (j + (n + 1)) := by rw [← add_assoc]; ring
  have hall (n : ℕ) : ∀ j, J ≤ j → b j ≤ L ^ m * b (j + n) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      rcases lt_or_ge n m with hn | hn
      · exact (hsmall n j hj).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hn.le) (hb _).le)
      · have := (hblock j hj).trans (ih (n - m) (by omega) (j + m) (by omega))
        rwa [show j + m + (n - m) = j + n by omega] at this
  obtain ⟨K, hK, hKb⟩ := absorb hb J ⟨L ^ m, by positivity, fun j' j hJ hj => by
    have := hall (j - j') j' hJ
    rwa [Nat.add_sub_cancel' hj] at this⟩
  have hfin : ∀ j' j : ℕ, j' ≤ j →
      a j' / a j ≤ K * (2 : ℝ) ^ (-σ * ((j - j' : ℕ) : ℝ)) := by
    intro j' j hj
    have h1 : a j' / c ^ j' ≤ K * (a j / c ^ j) := hKb j' j hj
    rw [hpow, div_le_iff₀ (ha j)]
    rw [div_le_iff₀ (by positivity)] at h1
    have e : c ^ j = c ^ j' * c ^ (j - j') := by rw [← pow_add, Nat.add_sub_cancel' hj]
    calc a j' ≤ K * (a j / c ^ j) * c ^ j' := h1
      _ = _ := by rw [e]; field_simp
  exact ⟨⟨K, hK, hfin⟩, tendsto_of_power ha hσ hK hfin⟩

theorem dyadicIndex_bounds {P : ℝ} (hP : 1 ≤ P) :
    (S18.dyadicIndex P : ℝ) ≤ Real.logb 2 P ∧ Real.logb 2 P < S18.dyadicIndex P + 1 := by
  have h0 : 0 ≤ Real.logb 2 P := Real.logb_nonneg one_lt_two hP
  have h1 : ((S18.dyadicIndex P : ℕ) : ℤ) = ⌊Real.logb 2 P⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.2 h0)
  have h2 : (S18.dyadicIndex P : ℝ) = (⌊Real.logb 2 P⌋ : ℝ) := by exact_mod_cast h1
  rw [h2]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem dyadicIndex_mono {P' P : ℝ} (hP' : 1 ≤ P') (h : P' ≤ P) :
    S18.dyadicIndex P' ≤ S18.dyadicIndex P := by
  have h1 := (dyadicIndex_bounds hP').1
  have h2 := (dyadicIndex_bounds (hP'.trans h)).2
  have h3 := Real.logb_le_logb_of_le one_lt_two (one_pos.trans_le hP') h
  have : (S18.dyadicIndex P' : ℝ) < S18.dyadicIndex P + 1 := by linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

theorem dyadicIndex_tendsto : Tendsto S18.dyadicIndex atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-1 : ℝ) (Real.tendsto_logb_atTop one_lt_two))
  filter_upwards [eventually_ge_atTop 1] with P hP
  linarith [(dyadicIndex_bounds hP).2]

theorem E9_13_of : S18.E9_13 := by
  rintro a σ ha hσ ⟨K, hK, h⟩
  refine ⟨⟨K * 2 ^ σ, by positivity, fun P' P hP' hP => ?_⟩,
    (tendsto_of_power ha hσ hK h).comp dyadicIndex_tendsto⟩
  have hj := dyadicIndex_mono hP' hP
  refine (h _ _ hj).trans ?_
  have p' : 0 < P' := one_pos.trans_le hP'
  have p : 0 < P := p'.trans_le hP
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  have e : (P' / P) ^ σ = (2 : ℝ) ^ (Real.logb 2 (P' / P) * σ) := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) (div_pos p' p)]
  rw [e, ← Real.rpow_add two_pos, Real.logb_div p'.ne' p.ne', Nat.cast_sub hj]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 := (dyadicIndex_bounds hP').1
  have h2 := (dyadicIndex_bounds (hP'.trans hP)).2
  nlinarith

theorem E9_14_of : S18.E9_14 := by
  intro a j ξ M ha _ hM hrun
  have hM0 : 0 < M := one_pos.trans hM
  have hw (i : ℕ) : 0 < S18.weight ξ i := Real.rpow_pos_of_pos two_pos _
  -- products of the adjacent bounds
  have hprod (i : ℕ) : ∀ᶠ k in atTop,
      (M ^ i)⁻¹ ≤ a (j k - i) / a (j k) ∧ a (j k - i) / a (j k) ≤ M ^ i := by
    filter_upwards [hrun i] with k hk
    have : ∀ n ≤ i, a (j k) ≤ M ^ n * a (j k - n) ∧ a (j k - n) ≤ M ^ n * a (j k) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        obtain ⟨h1, h2⟩ := ih (by omega)
        obtain ⟨-, h3, h4⟩ := hk n (by omega)
        rw [Nat.sub_sub] at h3 h4
        have hp : 0 < M ^ n := by positivity
        rw [div_le_iff₀ (ha _)] at h4
        rw [le_div_iff₀ (ha _), inv_mul_le_iff₀ hM0] at h3
        constructor
        · calc a (j k) ≤ M ^ n * a (j k - n) := h1
            _ ≤ M ^ n * (M * a (j k - (n + 1))) := mul_le_mul_of_nonneg_left h4 hp.le
            _ = _ := by ring
        · calc a (j k - (n + 1)) ≤ M * a (j k - n) := h3
            _ ≤ M * (M ^ n * a (j k)) := mul_le_mul_of_nonneg_left h2 hM0.le
            _ = _ := by ring
    obtain ⟨h1, h2⟩ := this i le_rfl
    constructor
    · rw [le_div_iff₀ (ha _), inv_mul_le_iff₀ (by positivity)]; exact h1
    · rw [div_le_iff₀ (ha _)]; exact h2
  set lo : ℕ → ℝ := fun i => (M ^ i)⁻¹ / S18.weight ξ i with hlo
  set hi : ℕ → ℝ := fun i => M ^ i / S18.weight ξ i with hhi
  have hlo0 (i) : 0 < lo i := div_pos (by positivity) (hw i)
  have hle (i) : lo i ≤ hi i := by
    have h1 : 1 ≤ M ^ i := one_le_pow₀ hM.le
    exact div_le_div_of_nonneg_right ((inv_le_one_of_one_le₀ h1).trans h1) (hw i).le
  set x : ℕ → ℕ → ℝ := fun k i => a (j k - i) / (a (j k) * S18.weight ξ i) with hx
  have hxmem (i : ℕ) : ∀ᶠ k in atTop, x k i ∈ Icc (lo i) (hi i) := by
    filter_upwards [hprod i] with k hk
    have e : x k i = a (j k - i) / a (j k) / S18.weight ξ i := by rw [hx, div_div]
    rw [e]
    exact ⟨div_le_div_of_nonneg_right hk.1 (hw i).le, div_le_div_of_nonneg_right hk.2 (hw i).le⟩
  let y : ℕ → ℕ → ℝ := fun k i => projIcc (lo i) (hi i) (hle i) (x k i)
  obtain ⟨r, hr, s, hs, hlim⟩ :=
    (isCompact_univ_pi fun i => isCompact_Icc (a := lo i) (b := hi i)).tendsto_subseq
      (x := y) (fun k i _ => (projIcc (lo i) (hi i) (hle i) (x k i)).2)
  have hxlim (i : ℕ) : Tendsto (fun k => x (s k) i) atTop (𝓝 (r i)) := by
    refine ((tendsto_pi_nhds.1 hlim) i).congr' ?_
    filter_upwards [hs.tendsto_atTop.eventually (hxmem i)] with k hk
    simp only [Function.comp, y]
    rw [projIcc_of_mem _ hk]
  refine ⟨s, r, hs, ?_, fun i => (hlo0 i).trans_le (hr i (mem_univ i)).1, hxlim⟩
  refine tendsto_nhds_unique (hxlim 0) ?_
  have e : (fun k => x (s k) 0) = fun _ => (1 : ℝ) := by
    funext k
    simp [hx, S18.weight_zero, (ha _).ne']
  rw [e]; exact tendsto_const_nhds

end CriticalFK.P381
