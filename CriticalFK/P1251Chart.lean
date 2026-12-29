import CriticalFK.P1209Data
import IGBlueprint.Lib.HarmRemovable
import IGBlueprint.Lib.N80_1GreenDisk

/-! P1251: the two charts of a meeting: the transition map, the removable pole, compactness of the
complement of one side in the chart of the other. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
namespace CriticalFK.P1251
open S10 P801 P1209 P25
open P1183 hiding dsk
open IGBlueprint.Lib.SphereTopology

theorem isOpen_side (W : S10.Wall) (s : Side) : IsOpen (W.side s) := by
  cases s
  · exact P205.isOpen_left W
  · exact P206.isOpen_right W

theorem mem_sid (a : ℂ) {W : S10.Wall} (hW : W.Valid) (s : Side) (w : ℂ) :
    w ∈ points (sid a W s) ↔ (toPole a).symm (pt w) ∈ W.side s := by
  rw [sid, P206.points_side, mv_side a hW]
  constructor
  · rintro ⟨p, hp, hpw⟩; rwa [← hpw, Homeomorph.symm_apply_apply]
  · exact fun h => ⟨_, h, Homeomorph.apply_symm_apply _ _⟩

theorem symm_pt (a : ℂ) {w : ℂ} (hw : w ≠ 0) : (toPole a).symm (pt w) = pt (bk a w) := by
  rw [← toPole_bk a hw, Homeomorph.symm_apply_apply]

theorem symm_zero (a : ℂ) : (toPole a).symm (pt 0) = pole := by
  rw [← Lib.SphereRiemann.toPole_pole a, Homeomorph.symm_apply_apply]

/-- The passage from the chart `a` to the chart `a'`. -/
def tau (a a' y : ℂ) : ℂ := y / (1 + (a - a') * y)

theorem tau_ne {a a' y : ℂ} (h : 1 + (a - a') * y ≠ 0) (hy : y ≠ 0) : tau a a' y ≠ 0 :=
  div_ne_zero hy h

theorem bk_tau {a a' y : ℂ} (hy : y ≠ 0) :
    bk a' (tau a a' y) = bk a y := by
  rw [bk, bk, tau, inv_div]; field_simp; ring

theorem symm_tau {a a' y : ℂ} (h : 1 + (a - a') * y ≠ 0) :
    (toPole a').symm (pt (tau a a' y)) = (toPole a).symm (pt y) := by
  by_cases hy : y = 0
  · subst hy; rw [show tau a a' 0 = 0 by simp [tau], symm_zero, symm_zero]
  · rw [symm_pt _ (tau_ne h hy), symm_pt _ hy, bk_tau hy]

theorem mem_tau {a a' y : ℂ} {W : S10.Wall} (hW : W.Valid) (s : Side)
    (h : 1 + (a - a') * y ≠ 0) :
    tau a a' y ∈ points (sid a' W s) ↔ y ∈ points (sid a W s) := by
  rw [mem_sid a' hW, mem_sid a hW, symm_tau h]

/-- On a side which misses `a'` the passage to the chart `a'` has no pole. -/
theorem den_ne {a a' y : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side} (ha : pt a' ∉ W.side s)
    (hy : y ∈ points (sid a W s)) : 1 + (a - a') * y ≠ 0 := by
  intro h0
  have hy0 : y ≠ 0 := by rintro rfl; simp at h0
  rw [mem_sid a hW, symm_pt _ hy0] at hy
  refine ha ?_
  have : bk a y = a' := by
    rw [bk]; field_simp; linear_combination h0
  rwa [this] at hy

theorem tau_inv {a a' z : ℂ} (h : z ≠ a) : tau a a' (z - a)⁻¹ = (z - a')⁻¹ := by
  have h1 : z - a ≠ 0 := sub_ne_zero.2 h
  have e : 1 + (a - a') * (z - a)⁻¹ = (z - a') * (z - a)⁻¹ := by field_simp; ring
  rw [tau, e, div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem inv_mem {a z : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side} (h : z ∈ points (sideWindow W s))
    (ha : pt a ∉ W.side s) : z ≠ a ∧ (z - a)⁻¹ ∈ points (sid a W s) := by
  rw [P206.points_side] at h
  have hza : z ≠ a := by rintro rfl; exact ha h
  refine ⟨hza, ?_⟩
  rw [mem_sid a hW, symm_pt _ (inv_ne_zero (sub_ne_zero.2 hza)), bk_inv]
  exact h

/-- The complement of the second side, and the pole, are compact in the chart of the first. -/
theorem compact_bad {W W₂ : S10.Wall} (hW : W.Valid) (hW₂ : W₂.Valid) {s s₂ : Side} {a : ℂ} {n : ℕ}
    (hA : sid a W s ≤ dsk n) (hc : ∀ p, p ∈ W.side s ∨ p ∈ W₂.side s₂) :
    IsCompact (points (sid a W s) \ points (sid a W₂ s₂) ∪ points (sid a W s) ∩ {0}) := by
  refine IsCompact.union ?_ ((finite_singleton (0 : ℂ)).subset inter_subset_right).isCompact
  have e : points (sid a W s) \ points (sid a W₂ s₂) = (points (sid a W₂ s₂))ᶜ := by
    ext w
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [mem_compl_iff, mem_sid a hW₂] at h
    rw [mem_sid a hW]
    exact (hc _).resolve_right h
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((bdd_of_dsk hA).subset sdiff_subset)
  rw [e]
  exact (sid a W₂ s₂).isOpen.isClosed_compl

/-- In the chart `a` the ring near the unit circle avoids the complement of the second side. -/
theorem ring {W W₂ : S10.Wall} (hW : W.Valid) (hW₂ : W₂.Valid) {s s₂ : Side} {a : ℂ} {n : ℕ}
    (hA : sid a W s ≤ dsk n) (hc : ∀ p, p ∈ W.side s ∨ p ∈ W₂.side s₂) {z : ℂ} {φ f : ℂ → ℂ}
    (h : Cell (points (sid a W s)) z φ f) :
    ∃ R, 0 ≤ R ∧ R < 1 ∧ ∀ x ∈ ball (0 : ℂ) 1, R < ‖x‖ →
      f x ∈ points (sid a W s ⊓ sid a W₂ s₂) ∧ f x ≠ 0 := by
  set K := points (sid a W s) \ points (sid a W₂ s₂) ∪ points (sid a W s) ∩ {0} with hK
  have hKA : K ⊆ points (sid a W s) := union_subset sdiff_subset inter_subset_left
  have hc1 : IsCompact (φ '' K) := (compact_bad hW hW₂ hA hc).image_of_continuousOn
    (h.dφ.continuousOn.mono hKA)
  obtain ⟨R, hR0, hR1, hR⟩ : ∃ R, 0 ≤ R ∧ R < 1 ∧ ∀ y ∈ φ '' K, ‖y‖ ≤ R := by
    rcases (φ '' K).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, fun y hy => by simp [he] at hy⟩
    · obtain ⟨m, hm, hm2⟩ := hc1.exists_isMaxOn hne continuous_norm.continuousOn
      obtain ⟨y, hy, rfl⟩ := hm
      exact ⟨_, norm_nonneg _, by simpa using h.mφ (hKA hy), fun y hy => hm2 hy⟩
  refine ⟨R, hR0, hR1, fun x hx hxR => ?_⟩
  have hnK : f x ∉ K := fun hk => by
    have := hR _ ⟨_, hk, rfl⟩
    rw [h.left x hx] at this
    linarith
  have hfA := h.mf hx
  refine ⟨⟨hfA, by_contra fun hb => hnK (Or.inl ⟨hfA, hb⟩)⟩, fun h0 => hnK (Or.inr ⟨hfA, h0⟩)⟩

/-- **The pole is removable.** -/
theorem extend {W W₂ : S10.Wall} (hW : W.Valid) (hW₂ : W₂.Valid) {s s₂ : Side} {a : ℂ}
    {v : ℂ → ℝ} (hv : Harmonic (points (sideWindow W s ⊓ sideWindow W₂ s₂)) v)
    (hb : pole ∈ W.side s → pole ∈ W₂.side s₂ → ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v y| ≤ B) :
    ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u (points (sid a W s ⊓ sid a W₂ s₂)) ∧
      ∀ y, y ≠ 0 → u y = v (bk a y) := by
  set O := sid a W s ⊓ sid a W₂ s₂ with hO
  have mt : Match a (sideWindow W s ⊓ sideWindow W₂ s₂) O :=
    (match_sid a hW s).inf (match_sid a hW₂ s₂)
  have h1 : InnerProductSpace.HarmonicOnNhd (fun y => v (bk a y)) (points O \ {0}) :=
    LQGMetric.harmonicOnNhd_comp_holo (sideWindow W s ⊓ sideWindow W₂ s₂).isOpen
      (O.isOpen.sdiff isClosed_singleton) hv
      (fun w hw => ((differentiableAt_inv hw.2).add_const a).differentiableWithinAt)
      fun w hw => (mt w hw.2).1 hw.1
  by_cases h0 : (0 : ℂ) ∈ points O
  swap
  · exact ⟨_, fun y hy => h1 y ⟨hy, fun h => h0 (h ▸ hy)⟩, fun y _ => rfl⟩
  have p1 := (mem_sid a hW s 0).1 h0.1
  have p2 := (mem_sid a hW₂ s₂ 0).1 h0.2
  rw [symm_zero] at p1 p2
  obtain ⟨R, B, hB⟩ := hb p1 p2
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 O.isOpen 0 h0
  have hlim : ∀ᶠ w : ℂ in 𝓝[≠] 0, |v (bk a w)| ≤ B := by
    filter_upwards [tendsto_norm_inv_nhdsNE_zero_atTop.eventually_gt_atTop (R + ‖a‖)] with w hw
    refine hB _ ?_
    have := norm_sub_le (bk a w) a
    rw [show bk a w - a = w⁻¹ by rw [bk]; ring] at this
    linarith
  obtain ⟨r', hr', hr2⟩ := Metric.mem_nhdsWithin_iff.1 hlim
  have hm : 0 < min r r' := lt_min hr hr'
  have h2 : InnerProductSpace.HarmonicOnNhd (fun y => v (bk a y)) (ball 0 (min r r') \ {0}) :=
    fun y hy => h1 y ⟨hrO (ball_subset_ball (min_le_left _ _) hy.1), hy.2⟩
  obtain ⟨L, hL⟩ := Lib.HarmRemovable.exists_tendsto_of_bounded hm h2 (M := B) fun y hy =>
    hr2 ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩
  set u := Function.update (fun y => v (bk a y)) 0 L with hu
  have hue : ∀ y, y ≠ 0 → u y = v (bk a y) := fun y hy => Function.update_of_ne hy _ _
  have hcu : ContinuousAt u 0 := continuousAt_update_same.2 hL
  have hc : ∀ y, y ≠ 0 → InnerProductSpace.HarmonicAt (fun y => v (bk a y)) y →
      InnerProductSpace.HarmonicAt u y := fun y hy h =>
    (InnerProductSpace.harmonicAt_congr_nhds (by
      filter_upwards [isOpen_ne.mem_nhds hy] with x hx using hue x hx)).2 h
  refine ⟨u, fun y hy => ?_, hue⟩
  by_cases h3 : y = 0
  · subst h3
    exact Lib.N80GreenDisk.harmonicAt_removable hm (fun y hy => hc y hy.2 (h2 y hy)) hcu
  · exact hc y h3 (h1 y ⟨hy, h3⟩)

/-- The common part of two closed chart discs is compact. -/
theorem compact_lens {W W₂ : S10.Wall} (hW₂ : W₂.Valid) {s s₂ : Side} {a a' : ℂ}
    (ha' : pt a' ∉ W₂.side s₂) {z z₂ : ℂ} {φ f φ₂ f₂ : ℂ → ℂ} (h : Cell (points (sid a W s)) z φ f)
    (h₂ : Cell (points (sid a' W₂ s₂)) z₂ φ₂ f₂) {r r₂ : ℝ} (hr : r < 1) (hr₂ : r₂ < 1) :
    IsCompact {y | y ∈ points (sid a W s ⊓ sid a W₂ s₂) ∧ ‖φ y‖ ≤ r ∧ ‖φ₂ (tau a a' y)‖ ≤ r₂} := by
  have b1 : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have b2 : closedBall (0 : ℂ) r₂ ⊆ ball 0 1 := closedBall_subset_ball hr₂
  have k1 := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (h.df.continuousOn.mono b1)
  have k2 := (isCompact_closedBall (0 : ℂ) r₂).image_of_continuousOn (h₂.df.continuousOn.mono b2)
  have k3 := ((k1.prod k2).inter_right (isClosed_eq (f := fun p : ℂ × ℂ => p.1)
    (g := fun p => (1 + (a - a') * p.1) * p.2) (by fun_prop) (by fun_prop))).image continuous_fst
  convert k3 using 1
  ext y
  constructor
  · rintro ⟨hy, q1, q2⟩
    have hd := den_ne hW₂ ha' hy.2
    have hm := (mem_tau hW₂ s₂ hd).2 hy.2
    exact ⟨(y, tau a a' y), ⟨⟨⟨φ y, by simpa using q1, h.right y hy.1⟩,
      ⟨φ₂ (tau a a' y), by simpa using q2, h₂.right _ hm⟩⟩,
      show y = (1 + (a - a') * y) * tau a a' y by rw [tau, mul_div_cancel₀ _ hd]⟩, rfl⟩
  · rintro ⟨⟨y, q⟩, ⟨⟨⟨x, hx, hxy⟩, ⟨x₂, hx₂, hxq⟩⟩, he⟩, rfl⟩
    simp only [mem_ofPred_eq] at he hxy hxq ⊢
    have hd : 1 + (a - a') * y ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at he; rw [he] at h0; simp at h0
    have hq : tau a a' y = q := by
      rw [tau, div_eq_iff hd]; linear_combination he
    refine ⟨⟨hxy ▸ h.mf (b1 hx), (mem_tau hW₂ s₂ hd).1 (hq ▸ hxq ▸ h₂.mf (b2 hx₂))⟩, ?_, ?_⟩
    · rw [← hxy, h.left x (b1 hx)]; simpa using hx
    · rw [hq, ← hxq, h₂.left x₂ (b2 hx₂)]; simpa using hx₂

end CriticalFK.P1251
