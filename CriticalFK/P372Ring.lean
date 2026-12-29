import CriticalFK.P372Polar

/-! P372. Four angular and four radial paths around a ring separate the inner disk from the
outside: otherwise `w - z` would have a continuous logarithm on their union, and following it
once around the ring gives `2πi = 0`. -/
noncomputable section
open Set Topology Complex QuantumZipper.CA.Topo
namespace CriticalFK.P372

/-- If a path joins the inner disk to the outside off `K`, then `w - z` has a logarithm on `K`. -/
theorem hasLog_of_escape {K : Set ℂ} (hK : IsCompact K) {z : ℂ} {r R : ℝ} (hR : 0 ≤ R)
    (hKr : ∀ w ∈ K, r < dist w z ∧ dist w z < R) (p : C(unitInterval, ℂ))
    (h0 : dist (p 0) z < r) (h1 : R < dist (p 1) z) (hp : ∀ s, p s ∉ K) :
    HasLogOn (fun w => w - z) K := by
  have hcon : p 1 ∈ connectedComponentIn Kᶜ (p 0) :=
    (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨0, rfl⟩
      (range_subset_iff.2 hp) ⟨1, rfl⟩
  obtain ⟨L, hLc, hL⟩ := hasLogOn_of_not_separates hK hcon
  have hinv : HasLogOn (fun w => (w - p 1) / (w - p 0)) K :=
    ⟨fun w => -L w, hLc.neg, fun w hw => by
      change exp (-L w) = _
      rw [exp_neg, hL w hw, inv_div]⟩
  obtain ⟨M, hMc, hM⟩ := hasLogOn_ratio_step (c := z) (fun w hw => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact h0.trans (hKr w hw).1) hinv
  have hne : p 1 - z ≠ 0 := norm_pos_iff.1 (by rw [← dist_eq_norm]; exact hR.trans_lt h1)
  have hs : ∀ w ∈ K, 1 + -((w - z) / (p 1 - z)) ∈ slitPlane := fun w hw => by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hne), ← dist_eq_norm, ← dist_eq_norm]
    exact (hKr w hw).2.trans h1
  refine ⟨fun w => log (-(p 1 - z)) + log (1 + -((w - z) / (p 1 - z))) - M w, ?_, fun w hw => ?_⟩
  · refine (continuousOn_const.add (ContinuousOn.clog ?_ hs)).sub hMc
    fun_prop
  · have hwz : w - z ≠ 0 := fun h => by
      have := (hKr w hw).1
      rw [dist_eq_norm, h, norm_zero] at this
      linarith [dist_nonneg (x := p 0) (y := z)]
    have hwp : w - p 1 ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h] at hw
      linarith [(hKr _ hw).2]
    change exp _ = w - z
    rw [exp_sub, exp_add, exp_log (neg_ne_zero.2 hne), exp_log (slitPlane_ne_zero (hs w hw)),
      hM w hw]
    field_simp
    ring

theorem const_of_exp_one {f : unitInterval → ℂ} (hf : Continuous f) (h : ∀ t, exp (f t) = 1)
    (s t : unitInterval) : f s = f t := by
  have key := fun t => lift_sub_eq_sub_zero (ContinuousMap.const unitInterval (1 : ℂ))
    (fun _ => one_ne_zero) (L := f) (L' := fun _ => 0) hf continuous_const (fun t => h t)
    (fun t => by simp) t
  have h1 := key s
  have h2 := key t
  have : f s - f 0 = f t - f 0 := by simpa using h1.trans h2.symm
  exact sub_left_injective this

/-- The defect of a logarithm in the frame `k` is constant along a path in a box. -/
theorem defect_const {K : Set ℂ} {z : ℂ} {L : ℂ → ℂ} (hLc : ContinuousOn L K)
    (hL : ∀ w ∈ K, exp (L w) = w - z) {k : ℕ} {x₁ x₂ y₁ y₂ : ℝ} (h1 : -3 ≤ x₁) (h2 : x₂ ≤ 3)
    {γ : C(unitInterval, ℂ)} (hγ : ∀ t, γ t ∈ box z k x₁ x₂ y₁ y₂) (hK : ∀ t, γ t ∈ K)
    (s t : unitInterval) :
    L (γ s) - coord z k (γ s) = L (γ t) - coord z k (γ t) := by
  let c : ℂ := (k : ℂ) * ((Real.pi / 2 : ℝ) * I)
  have hc : exp c = I ^ k := by
    rw [exp_nat_mul]; congr 1; push_cast; exact exp_pi_div_two_mul_I
  have := const_of_exp_one (f := fun t => L (γ t) - coord z k (γ t) - c)
    (((hLc.comp_continuous γ.continuous hK).sub (continuous_coord h1 h2 hγ)).sub continuous_const)
    (fun t => by
      obtain ⟨-, -, hs⟩ := box_coord h1 h2 (hγ t)
      have hne := slitPlane_ne_zero hs
      have hw : γ t - z ≠ 0 := fun h => hne (by rw [h, zero_div])
      rw [exp_sub, exp_sub, hL _ (hK t), coord, exp_log hne, hc]
      field_simp [I_pow_ne k]) s t
  exact sub_left_injective this

/-- **The ring separates.** -/
theorem ring_separates {z : ℂ} {a a' b' b : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    {U V : ℕ → C(unitInterval, ℂ)} (hU : ∀ k < 4, Angular z a' b' k (U k))
    (hV : ∀ k < 4, Radial z a a' b' b k (V k)) (p : C(unitInterval, ℂ))
    (h0 : dist (p 0) z < Real.exp a) (h1 : Real.exp b < dist (p 1) z) :
    ∃ s t, ∃ k < 4, p s = U k t ∨ p s = V k t := by
  by_contra hc
  push Not at hc
  let K : Set ℂ := ⋃ k ∈ Finset.range 4, (range (U k) ∪ range (V k))
  have hK : IsCompact K := (Finset.range 4).isCompact_biUnion fun k _ =>
    (isCompact_range (U k).continuous).union (isCompact_range (V k).continuous)
  have memU : ∀ k < 4, ∀ t, U k t ∈ K := fun k hk t =>
    mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) (Or.inl ⟨t, rfl⟩)
  have memV : ∀ k < 4, ∀ t, V k t ∈ K := fun k hk t =>
    mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) (Or.inr ⟨t, rfl⟩)
  obtain ⟨L, hLc, hL⟩ := hasLog_of_escape hK (z := z) (r := Real.exp a) (Real.exp_pos b).le (by
      intro w hw
      obtain ⟨k, hk, hw⟩ := mem_iUnion₂.1 hw
      have hk := Finset.mem_range.1 hk
      rcases hw with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact box_dist (box_mono le_rfl le_rfl ha hb ((hU k hk).mem t))
      · exact box_dist ((hV k hk).mem t)) p h0 h1 (by
      intro s hs
      obtain ⟨k, hk, hw⟩ := mem_iUnion₂.1 hs
      have hk := Finset.mem_range.1 hk
      rcases hw with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact (hc s t k hk).1 ht.symm
      · exact (hc s t k hk).2 ht.symm)
  -- one step around the ring
  have step : ∀ k < 4, ∀ γ : C(unitInterval, ℂ), Radial z a a' b' b (k + 1) γ →
      (∀ t, γ t ∈ K) → L (γ 0) - coord z (k + 1) (γ 0) =
        L (V k 0) - coord z k (V k 0) + (Real.pi / 2 : ℝ) * I := by
    intro k hk γ hγ hγK
    obtain ⟨s, t, h1⟩ := meet_same (hU k hk) (hV k hk)
    obtain ⟨s', t', h2⟩ := meet_next (hU k hk) hγ
    have e1 := defect_const hLc hL (by norm_num) (by norm_num) (hV k hk).mem (memV k hk) 0 t
    have e2 := defect_const hLc hL (by norm_num) (by norm_num) (hU k hk).mem (memU k hk) s s'
    have e3 := defect_const hLc hL (by norm_num) (by norm_num) hγ.mem hγK 0 t'
    have e4 := coord_succ (hγ.mem t')
    rw [e3, e1, ← h1, e2, h2, e4]
    ring
  have hV4 : Radial z a a' b' b (3 + 1) (V 0) := by
    have h := hV 0 (by norm_num)
    have hb : ∀ x₁ x₂ y₁ y₂, box z (3 + 1) x₁ x₂ y₁ y₂ = box z 0 x₁ x₂ y₁ y₂ := fun _ _ _ _ => by
      have : polar z (3 + 1) = polar z 0 := by
        funext ζ; simp [polar]
      rw [box, box, this]
    exact ⟨fun t => by rw [hb]; exact h.mem t, by rw [hb]; exact h.start, by rw [hb]; exact h.stop⟩
  have s0 := step 0 (by norm_num) _ (hV 1 (by norm_num)) (memV 1 (by norm_num))
  have s1 := step 1 (by norm_num) _ (hV 2 (by norm_num)) (memV 2 (by norm_num))
  have s2 := step 2 (by norm_num) _ (hV 3 (by norm_num)) (memV 3 (by norm_num))
  have s3 := step 3 (by norm_num) _ hV4 (memV 0 (by norm_num))
  have hcoord : coord z (3 + 1) (V 0 0) = coord z 0 (V 0 0) := by simp [coord]
  rw [hcoord] at s3
  simp only [zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have : ((Real.pi / 2 : ℝ) : ℂ) * I = 0 := by linear_combination (s3 + s2 + s1 + s0) / (-4)
  have h := congrArg im this
  simp at h

end CriticalFK.P372
