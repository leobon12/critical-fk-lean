import CriticalFK.P227IntervalFan

/-! P227: the targets whose path visits one interior point u form an interval; its ends are contacts of the path up to u,
no contact lies inside it, and the last contact before u is one of the ends. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Classical ComplexConjugate
namespace CriticalFK.P227
open S11

/-- The interval (l, r) of turns is left open by the path c up to time τ. -/
structure Gap (x : ℂ) (c : Curve) (τ l r : ℝ) : Prop where
  nonneg : 0 ≤ l
  lt : l < r
  lt_one : r < 1
  free : ∀ ρ ∈ Icc 0 τ, ∀ w : ℂ, ‖w‖ = 1 → c.run ρ = pt w → ¬ (l < S04.turn x w ∧ S04.turn x w < r)
  left : ∃ ρ ∈ Icc 0 τ, c.run ρ = pt (S04.circleFrom x l)
  right : ∃ ρ ∈ Icc 0 τ, c.run ρ = pt (S04.circleFrom x r)
  last : ∃ ρ ∈ Ico 0 τ, (c.run ρ = pt (S04.circleFrom x l) ∨ c.run ρ = pt (S04.circleFrom x r)) ∧
    ∀ ρ' ∈ Ioc ρ τ, c.run ρ' ∈ disc

theorem circle_of_not_disc {z : Sph} (hz : z ∈ closure disc) (h : z ∉ disc) : ∃ w : ℂ, ‖w‖ = 1 ∧ z = pt w := by
  rw [N78Ray.closure_disc] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨w, le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun hn => h ((disc_iff w).2 hn)), rfl⟩

theorem not_disc_of_circle {w : ℂ} (h : ‖w‖ = 1) : pt w ∉ disc := fun hn => by
  rw [disc_iff, h] at hn; exact lt_irrefl _ hn

theorem continuous_circleFrom (x : ℂ) : Continuous (S04.circleFrom x) := by
  unfold S04.circleFrom; fun_prop

section fan
variable {x : ℂ} {y : ℕ → ℂ} {p : ℕ → Curve}

/-- Two branches agree up to a common point, as sets. -/
theorem way_eq (h : DiskFan x y p) {i j : ℕ} {r q : ℝ} (hr : r ∈ unitInterval) (hq : q ∈ unitInterval)
    (he : (p i).run r = (p j).run q) : (p i).run '' Icc 0 r = (p j).run '' Icc 0 q := by
  have h1 := P222.common_prefix_eq (h.facts.simple i) (h.facts.simple j) (h.facts.meets i j) hr hq he
  have h2 := congrArg Curve.trace h1
  rwa [N15_1.trace_part _ le_rfl hr.1 hr.2, N15_1.trace_part _ le_rfl hq.1 hq.2] at h2

/-- **No contact between two targets with a common point u, before u.** -/
theorem contact_outside (h : DiskFan x y p) {i k : ℕ} {r q ρ : ℝ} (hr : r ∈ unitInterval) (hq : q ∈ unitInterval)
    (he : (p i).run r = (p k).run q) (hρ : 0 ≤ ρ) (hρr : ρ < r) {w : ℂ} (hw : ‖w‖ = 1) (hwe : (p i).run ρ = pt w)
    (h1 : S04.turn x (y i) < S04.turn x w) (h2 : S04.turn x w < S04.turn x (y k)) : False := by
  let C : Set Sph := (p i).run '' Icc 0 ρ
  let T : Set Sph := (p i).run '' Icc r 1 ∪ (p k).run '' Icc q 1
  have hC : IsPreconnected C := isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn
  have hT : IsPreconnected T := IsPreconnected.union _ (mem_image_of_mem _ ⟨le_rfl, hr.2⟩)
    (he ▸ mem_image_of_mem _ ⟨le_rfl, hq.2⟩)
    (isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn)
    (isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn)
  have hTc : IsClosed T := (isCompact_Icc.image (P222.continuous_run _)).isClosed.union
    (isCompact_Icc.image (P222.continuous_run _)).isClosed
  have hTd : T ⊆ closure disc := union_subset
    ((image_mono (Icc_subset_Icc_left hr.1)).trans (h.inside i))
    ((image_mono (Icc_subset_Icc_left hq.1)).trans (h.inside k))
  have hCd : C ⊆ closure disc :=
    (image_mono (Icc_subset_Icc_right (hρr.le.trans hr.2))).trans (h.inside i)
  have hCT : Disjoint C T := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
    · have := h.facts.simple i ⟨hr.1.trans hv.1, hv.2⟩ ⟨hu.1, hu.2.trans (hρr.le.trans hr.2)⟩ e
      linarith [hu.2, hv.1]
    · have hu1 : u ∈ unitInterval := ⟨hu.1, hu.2.trans (hρr.le.trans hr.2)⟩
      have h3 := way_eq h (i := i) (j := k) hu1 ⟨hq.1.trans hv.1, hv.2⟩ e.symm
      have h4 : (p i).run r ∈ (p i).run '' Icc 0 u := by
        rw [h3, he]; exact mem_image_of_mem _ ⟨hq.1, hv.1⟩
      obtain ⟨t, ht, e4⟩ := h4
      have := h.facts.simple i ⟨ht.1, ht.2.trans hu1.2⟩ hr e4
      linarith [ht.2, hu.2]
  have hne : y i ≠ y k := fun e => by rw [e] at h1; exact lt_asymm h1 h2
  have h3 := not_interlaced hC hT hTc hCd hTd hCT h.source hw (h.target i) (h.target k)
    ⟨0, ⟨le_rfl, hρ⟩, h.start i⟩ ⟨ρ, ⟨hρ, le_rfl⟩, hwe⟩
    (Or.inl ⟨1, ⟨hr.2, le_rfl⟩, h.finish i⟩) (Or.inr ⟨1, ⟨hq.2, le_rfl⟩, h.finish k⟩) hne
  exact lt_asymm h3 (side_neg h.source (h.target i) (h.target k) hw (h.ne i) h1 h2)

/-- The later one of two contacts on one flank is the nearer one to the target. -/
theorem contact_order (h : DiskFan x y p) {i : ℕ} {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ) (hσ : σ ≤ 1) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hze : (p i).run ρ = pt z) (hwe : (p i).run σ = pt w) :
    ¬ (S04.turn x w < S04.turn x z ∧ S04.turn x z < S04.turn x (y i)) ∧
      ¬ (S04.turn x (y i) < S04.turn x z ∧ S04.turn x z < S04.turn x w) := by
  let C : Set Sph := (p i).run '' Icc 0 ρ
  let T : Set Sph := (p i).run '' Icc σ 1
  have hC : IsPreconnected C := isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn
  have hT : IsPreconnected T := isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn
  have hTc : IsClosed T := (isCompact_Icc.image (P222.continuous_run _)).isClosed
  have hσ0 : 0 ≤ σ := hρ.trans hρσ.le
  have hTd : T ⊆ closure disc := (image_mono (Icc_subset_Icc_left hσ0)).trans (h.inside i)
  have hCd : C ⊆ closure disc := (image_mono (Icc_subset_Icc_right (hρσ.le.trans hσ))).trans (h.inside i)
  have hCT : Disjoint C T := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    have := h.facts.simple i ⟨hσ0.trans hv.1, hv.2⟩ ⟨hu.1, hu.2.trans (hρσ.le.trans hσ)⟩ e
    linarith [hu.2, hv.1]
  have hxC : pt x ∈ C := ⟨0, ⟨le_rfl, hρ⟩, h.start i⟩
  have hzC : pt z ∈ C := ⟨ρ, ⟨hρ, le_rfl⟩, hze⟩
  have hwT : pt w ∈ T := ⟨σ, ⟨le_rfl, hσ⟩, hwe⟩
  have hyT : pt (y i) ∈ T := ⟨1, ⟨hσ, le_rfl⟩, h.finish i⟩
  have hxw : x ≠ w := fun e => disjoint_left.1 hCT hxC (e ▸ hwT)
  constructor
  · rintro ⟨h1, h2⟩
    have hne : w ≠ y i := fun e => by rw [e] at h1; exact lt_asymm h1 h2
    exact lt_asymm (not_interlaced hC hT hTc hCd hTd hCT h.source hz hw (h.target i) hxC hzC hwT hyT hne)
      (side_neg h.source hw (h.target i) hz hxw h1 h2)
  · rintro ⟨h1, h2⟩
    have hne : y i ≠ w := fun e => by rw [e] at h1; exact lt_asymm h1 h2
    exact lt_asymm (not_interlaced hC hT hTc hCd hTd hCT h.source hz (h.target i) hw hxC hzC hyT hwT hne)
      (side_neg h.source (h.target i) hw hz (h.ne i) h1 h2)

/-- The visits of one interior point are convex in the target. -/
theorem visit_convex (h : DiskFan x y p) {i j k : ℕ} {u : Sph} (hi : u ∈ (p i).trace) (hj : u ∈ (p j).trace)
    (h1 : S04.turn x (y i) < S04.turn x (y k)) (h2 : S04.turn x (y k) < S04.turn x (y j)) : u ∈ (p k).trace := by
  by_contra hk
  obtain ⟨r, hr, rfl⟩ := hi
  obtain ⟨q, hq, hqa⟩ := hj
  let T : Set Sph := (p i).run '' Icc r 1 ∪ (p j).run '' Icc q 1
  have hT : IsPreconnected T := IsPreconnected.union _ (mem_image_of_mem _ ⟨le_rfl, hr.2⟩)
    (hqa ▸ mem_image_of_mem _ ⟨le_rfl, hq.2⟩)
    (isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn)
    (isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn)
  have hTc : IsClosed T := (isCompact_Icc.image (P222.continuous_run _)).isClosed.union
    (isCompact_Icc.image (P222.continuous_run _)).isClosed
  have hTd : T ⊆ closure disc := union_subset
    ((image_mono (Icc_subset_Icc_left hr.1)).trans (h.inside i))
    ((image_mono (Icc_subset_Icc_left hq.1)).trans (h.inside j))
  have hC : IsPreconnected (p k).trace := isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn
  have hCT : Disjoint (p k).trace T := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · refine hk ((image_mono (Icc_subset_Icc_right hu.2)) (?_ : _ ∈ (p k).run '' Icc 0 u))
      rw [← way_eq h ⟨hr.1.trans hv.1, hv.2⟩ hu he]
      exact mem_image_of_mem _ ⟨hr.1, hv.1⟩
    · refine hk ((image_mono (Icc_subset_Icc_right hu.2)) (?_ : _ ∈ (p k).run '' Icc 0 u))
      rw [← way_eq h ⟨hq.1.trans hv.1, hv.2⟩ hu he, ← hqa]
      exact mem_image_of_mem _ ⟨hq.1, hv.1⟩
  have hne : y i ≠ y j := fun he => by rw [he] at h1; exact lt_asymm h1 h2
  have h3 := not_interlaced hC hT hTc (h.inside k) hTd hCT h.source (h.target k) (h.target i)
    (h.target j) ⟨0, ⟨le_rfl, zero_le_one⟩, h.start k⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, h.finish k⟩
    (Or.inl ⟨1, ⟨hr.2, le_rfl⟩, h.finish i⟩) (Or.inr ⟨1, ⟨hq.2, le_rfl⟩, h.finish j⟩) hne
  exact lt_asymm h3 (side_neg h.source (h.target i) (h.target j) (h.target k) (h.ne i) h1 h2)

theorem near_visits (h : DiskFan x y p) (i : ℕ) {u : Sph} (hu : u ∈ disc) :
    ∃ O ∈ 𝓝 (y i), ∀ j, y j ∈ O → (u ∈ (p j).trace ↔ u ∈ (p i).trace) := by
  obtain ⟨O, hO, h1⟩ := near_target h.facts i hu
  rw [h.finish i] at hO
  exact ⟨pt ⁻¹' O, OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO, fun j hj =>
    h1 j (by rw [h.finish j]; exact hj)⟩

/-- A limit of targets, once with u and once without u, is a contact of the way to u. -/
theorem limit_contact (h : DiskFan x y p) {j : ℕ} {τ : ℝ} (hτ : τ ∈ unitInterval) {z : ℂ}
    (hz : ∀ O ∈ 𝓝 z, (∃ i, y i ∈ O ∧ (p j).run τ ∈ (p i).trace) ∧ ∃ i, y i ∈ O ∧ (p j).run τ ∉ (p i).trace) :
    pt z ∈ (p j).run '' Icc 0 τ := by
  by_contra hn
  obtain ⟨N, hN, hNO, hNo, hNc⟩ := disc_locally_connected ((way_closed (p j) τ).isOpen_compl.mem_nhds hn)
  obtain ⟨⟨i, hi, r, hr, hir⟩, k, hk, hku⟩ := hz _ (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hN)
  have hik : i ≠ k := by rintro rfl; exact hku ⟨r, hr, hir⟩
  obtain ⟨a, hai, hak, z', hzN, hza⟩ := separated_far (h.facts.separated i k hik) hNo hNc
    (by rw [h.finish i]; exact hi) (by rw [h.finish k]; exact hk)
  refine hNO hzN ?_
  rw [← way_eq h hr hτ hir]
  exact prefix_before hai hak hr hir hku hza

end fan

theorem circle_zero (x : ℂ) : S04.circleFrom x 0 = x := by simp [S04.circleFrom]

/-- **The interval of a visited point.** -/
theorem visit_gap {e : CallerEndpoints} {h : Fld dWin} (H : FanProp e h) (hd : DenseList e) (hn : NearMiss e h)
    {j : ℕ} {τ : ℝ} (hτ : τ ∈ unitInterval) (hu : (fan0 e h j).run τ ∈ disc) :
    ∃ l r : ℝ, Gap e.1 (fan0 e h j) τ l r ∧
      (∀ i, (fan0 e h j).run τ ∈ (fan0 e h i).trace ↔ l < S04.turn e.1 (e.2 i) ∧ S04.turn e.1 (e.2 i) < r) ∧
      ∀ y, FanProp (consList y e) h →
        ((fan0 e h j).run τ ∈ (pathTo e h y).trace ↔ l < S04.turn e.1 y ∧ S04.turn e.1 y < r) := by
  set u := (fan0 e h j).run τ with hudef
  have hdj := H.disk
  have hx := hdj.source
  let S : Set ℝ := {t | ∃ i, u ∈ (fan0 e h i).trace ∧ S04.turn e.1 (e.2 i) = t}
  have hj : u ∈ (fan0 e h j).trace := ⟨τ, hτ, rfl⟩
  have hS : S.Nonempty := ⟨_, j, hj, rfl⟩
  have hSb : BddBelow S := ⟨0, by rintro _ ⟨i, -, rfl⟩; exact (P91.turn_mem _ _).1⟩
  obtain ⟨r₀, hr₀, hr⟩ : ∃ r < 1, ∀ i, u ∈ (fan0 e h i).trace → S04.turn e.1 (e.2 i) ≤ r := by
    obtain ⟨z, hz, hzu⟩ := id hu
    have hz1 : ‖z‖ < 1 := by simpa [IGBlueprint.D] using hz
    have ht1 := (P91.turn_mem e.1 (e.2 j)).2
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hz1) (sub_pos.2 ht1))
    have hm2 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le <;> [positivity; linarith]
    have b1 := hm.trans_le (min_le_left _ _)
    have b2 := hm.trans_le (min_le_right _ _)
    obtain ⟨k, hk, hkd⟩ := hn m
    have hnk : u ∉ (fan0 e h k).trace := fun hh => disjoint_left.1 hkd hh
      (hzu ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by linarith)))
    refine ⟨S04.turn e.1 (e.2 k), (P91.turn_mem _ _).2, fun i hi => ?_⟩
    by_contra hlt
    exact hnk (visit_convex hdj hj hi (by linarith) (not_le.1 hlt))
  have hSa : BddAbove S := ⟨r₀, by rintro _ ⟨i, hi, rfl⟩; exact hr i hi⟩
  have near : ∀ i, u ∈ (fan0 e h i).trace → (∃ t ∈ S, t < S04.turn e.1 (e.2 i)) ∧ ∃ t ∈ S, S04.turn e.1 (e.2 i) < t := by
    intro i hi
    obtain ⟨O, hO, hO'⟩ := near_visits hdj i hu
    obtain ⟨⟨k, k1, k2⟩, ⟨k', k3, k4⟩⟩ := dense_sides hd (hdj.target i) (hdj.ne i) hO
    exact ⟨⟨_, ⟨k, (hO' k k1).2 hi, rfl⟩, k2⟩, ⟨_, ⟨k', (hO' k' k3).2 hi, rfl⟩, k4⟩⟩
  have inS : ∀ i, u ∈ (fan0 e h i).trace → sInf S < S04.turn e.1 (e.2 i) ∧ S04.turn e.1 (e.2 i) < sSup S := fun i hi => by
    obtain ⟨⟨t, ht, h1⟩, ⟨t', ht', h2⟩⟩ := near i hi
    exact ⟨(csInf_le hSb ht).trans_lt h1, h2.trans_le (le_csSup hSa ht')⟩
  set l := sInf S with hl
  set r := sSup S with hrr
  have hl0 : 0 ≤ l := le_csInf hS (by rintro _ ⟨i, -, rfl⟩; exact (P91.turn_mem _ _).1)
  have hlr : l < r := (inS j hj).1.trans (inS j hj).2
  have hr1 : r < 1 := (csSup_le hS (by rintro _ ⟨i, hi, rfl⟩; exact hr i hi)).trans_lt hr₀
  have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 fun e0 => not_disc_of_circle hx (by
    have := hdj.start j
    rw [← this]; show (fan0 e h j).run 0 ∈ disc; rw [e0]; exact hu)
  have free : ∀ ρ ∈ Icc 0 τ, ∀ w : ℂ, ‖w‖ = 1 → (fan0 e h j).run ρ = pt w →
      ¬ (l < S04.turn e.1 w ∧ S04.turn e.1 w < r) := by
    rintro ρ hρ w hw hwe ⟨h1, h2⟩
    have hρτ : ρ < τ := lt_of_le_of_ne hρ.2 fun e0 => not_disc_of_circle hw (by rw [← hwe, e0]; exact hu)
    obtain ⟨_, ⟨i, ⟨a, ha, hia⟩, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hS h1
    obtain ⟨_, ⟨k, ⟨b, hb, hkb⟩, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hS h2
    have h5 := way_eq hdj hτ ha (hudef.symm.trans hia.symm)
    obtain ⟨σ, hσ, hσe⟩ : pt w ∈ (fan0 e h i).run '' Icc 0 a := by rw [← h5]; exact ⟨ρ, hρ, hwe⟩
    have hσa : σ < a := lt_of_le_of_ne hσ.2 fun e0 => not_disc_of_circle hw (by rw [← hσe, e0, hia]; exact hu)
    exact contact_outside hdj ha hb (hia.trans hkb.symm) hσ.1 hσa hw hσe h3 h4
  -- the ends are contacts
  have cont : ∀ t, 0 < t → t < 1 → (∀ δ > 0, (∃ i, u ∈ (fan0 e h i).trace ∧ |S04.turn e.1 (e.2 i) - t| < δ) ∧
      ∃ i, u ∉ (fan0 e h i).trace ∧ |S04.turn e.1 (e.2 i) - t| < δ) →
      pt (S04.circleFrom e.1 t) ∈ (fan0 e h j).run '' Icc 0 τ := by
    intro t _ _ ht
    refine limit_contact hdj hτ fun O hO => ?_
    obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 ((continuous_circleFrom e.1).continuousAt.preimage_mem_nhds hO)
    have back : ∀ i, |S04.turn e.1 (e.2 i) - t| < δ → e.2 i ∈ O := fun i hi => by
      have h1 : S04.circleFrom e.1 (S04.turn e.1 (e.2 i)) ∈ O := hδO (by rwa [Metric.mem_ball, Real.dist_eq])
      rwa [P91.circleFrom_turn hx (hdj.target i)] at h1
    obtain ⟨⟨i, i1, i2⟩, ⟨k, k1, k2⟩⟩ := ht δ hδ
    exact ⟨⟨i, back i i2, i1⟩, ⟨k, back k k2, k1⟩⟩
  have left : ∃ ρ ∈ Icc 0 τ, (fan0 e h j).run ρ = pt (S04.circleFrom e.1 l) := by
    rcases hl0.eq_or_lt with e0 | h0
    · exact ⟨0, ⟨le_rfl, hτ0.le⟩, by rw [← e0, circle_zero]; exact hdj.start j⟩
    refine cont l h0 (hlr.trans hr1) fun δ hδ => ⟨?_, ?_⟩
    · obtain ⟨_, ⟨i, hi, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right l hδ)
      exact ⟨i, hi, abs_lt.2 ⟨by linarith [(inS i hi).1], by linarith⟩⟩
    · obtain ⟨k, h1, h2⟩ := dense_between hd (le_max_left 0 (l - δ)) (max_lt h0 (by linarith)) (hlr.trans hr1).le
      exact ⟨k, fun hk => by linarith [(inS k hk).1], abs_lt.2 ⟨by linarith [le_max_right 0 (l - δ)], by linarith⟩⟩
  have right : ∃ ρ ∈ Icc 0 τ, (fan0 e h j).run ρ = pt (S04.circleFrom e.1 r) := by
    refine cont r (hl0.trans_lt hlr) hr1 fun δ hδ => ⟨?_, ?_⟩
    · obtain ⟨_, ⟨i, hi, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hS (sub_lt_self r hδ)
      exact ⟨i, hi, abs_lt.2 ⟨by linarith, by linarith [(inS i hi).2]⟩⟩
    · obtain ⟨k, h1, h2⟩ := dense_between hd (hl0.trans hlr.le) (lt_min hr1 (by linarith : r < r + δ)) (min_le_left _ _)
      exact ⟨k, fun hk => by linarith [(inS k hk).2], abs_lt.2 ⟨by linarith, by linarith [min_le_right 1 (r + δ)]⟩⟩
  have last : ∃ ρ ∈ Ico 0 τ, ((fan0 e h j).run ρ = pt (S04.circleFrom e.1 l) ∨
      (fan0 e h j).run ρ = pt (S04.circleFrom e.1 r)) ∧ ∀ ρ' ∈ Ioc ρ τ, (fan0 e h j).run ρ' ∈ disc := by
    let Z : Set ℝ := Icc 0 τ ∩ (fan0 e h j).run ⁻¹' discᶜ
    have hZc : IsCompact Z := isCompact_Icc.inter_right (disc_open.isClosed_compl.preimage (P222.continuous_run _))
    have h0Z : (0 : ℝ) ∈ Z := ⟨⟨le_rfl, hτ0.le⟩, by
      show (fan0 e h j).start ∉ disc
      rw [hdj.start j]; exact not_disc_of_circle hx⟩
    obtain ⟨ρ, hρ, hmax⟩ := hZc.exists_isGreatest ⟨0, h0Z⟩
    have hρτ : ρ < τ := lt_of_le_of_ne hρ.1.2 fun e0 => hρ.2 (by rw [e0]; exact hu)
    obtain ⟨w, hw, hwe⟩ := circle_of_not_disc (hdj.inside j ⟨ρ, ⟨hρ.1.1, hρ.1.2.trans hτ.2⟩, rfl⟩) hρ.2
    have key : ∀ t ∈ Ico (0:ℝ) 1, ∀ σ ∈ Icc 0 τ, (fan0 e h j).run σ = pt (S04.circleFrom e.1 t) → S04.turn e.1 w ≠ t →
        σ < ρ ∧ S04.turn e.1 (S04.circleFrom e.1 t) = t ∧ ‖S04.circleFrom e.1 t‖ = 1 := fun t ht σ hσ hσe hne => by
      have hc : ‖S04.circleFrom e.1 t‖ = 1 := P91.circleFrom_mem hx t
      have h1 : σ ≤ ρ := hmax ⟨hσ, by show _ ∉ disc; rw [hσe]; exact not_disc_of_circle hc⟩
      have h2 := P91.turn_circleFrom hx ht
      refine ⟨lt_of_le_of_ne h1 fun e0 => hne ?_, h2, hc⟩
      rw [e0, hwe] at hσe
      rw [OnePoint.coe_injective hσe, h2]
    have hb : S04.circleFrom e.1 (S04.turn e.1 w) = w := P91.circleFrom_turn hx hw
    refine ⟨ρ, ⟨hρ.1.1, hρτ⟩, ?_, fun ρ' hρ' => ?_⟩
    · by_cases hwl : S04.turn e.1 w = l
      · left; rw [← hwl, hb]; exact hwe
      by_cases hwr : S04.turn e.1 w = r
      · right; rw [← hwr, hb]; exact hwe
      exfalso
      rcases lt_or_gt_of_ne hwl with h1 | h1
      · obtain ⟨σ, hσ, hσe⟩ := left
        obtain ⟨k1, k2, k3⟩ := key l ⟨hl0, hlr.trans hr1⟩ σ hσ hσe hwl
        exact (contact_order hdj hσ.1 k1 (hρ.1.2.trans hτ.2) k3 hw hσe hwe).1 ⟨by rwa [k2], by rw [k2]; exact (inS j hj).1⟩
      · rcases lt_or_gt_of_ne hwr with h2 | h2
        · exact free ρ hρ.1 w hw hwe ⟨h1, h2⟩
        · obtain ⟨σ, hσ, hσe⟩ := right
          obtain ⟨k1, k2, k3⟩ := key r ⟨hl0.trans hlr.le, hr1⟩ σ hσ hσe hwr
          exact (contact_order hdj hσ.1 k1 (hρ.1.2.trans hτ.2) k3 hw hσe hwe).2 ⟨by rw [k2]; exact (inS j hj).2, by rwa [k2]⟩
    · by_contra hnd
      exact absurd (hmax ⟨⟨hρ.1.1.trans hρ'.1.le, hρ'.2⟩, hnd⟩) (not_le.2 hρ'.1)
  refine ⟨l, r, ⟨hl0, hlr, hr1, free, left, right, last⟩, fun i => ⟨inS i, fun hy => ?_⟩, fun y Hy => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨_, ⟨i', hi, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hS hy.1
    obtain ⟨_, ⟨k, hk, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hS hy.2
    exact visit_convex hdj hi hk h1 h2
  · have hdy := Hy.disk
    obtain ⟨O, hO, hO'⟩ := near_visits hdy 0 hu
    obtain ⟨⟨k, k1, k2⟩, ⟨k', k3, k4⟩⟩ := dense_sides hd (hdy.target 0) (hdy.ne 0) hO
    exact ⟨(csInf_le hSb ⟨k, (hO' (k + 1) k1).2 hy, rfl⟩).trans_lt k2,
      k4.trans_le (le_csSup hSa ⟨k', (hO' (k' + 1) k3).2 hy, rfl⟩)⟩
  · obtain ⟨_, ⟨i, hi, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hS hy.1
    obtain ⟨_, ⟨k, hk, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hS hy.2
    exact visit_convex (k := 0) (i := i + 1) (j := k + 1) Hy.disk hi hk h1 h2

end CriticalFK.P227
#print axioms CriticalFK.P227.visit_gap
