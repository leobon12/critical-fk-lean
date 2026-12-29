import CriticalFK.P227Density
import CriticalFK.P227Interlace
import IGBlueprint.Lib.N43_1FinTrk

/-! The way to an anchor, its common part with the way to another anchor, and the
sides of its contacts do not depend on the target which represents the anchor. -/
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

/-- The last common point of two curves which meet on common prefixes only is
the end of a greatest common prefix. -/
theorem greatest_prefix {E E' : Curve} (hs : E.start = E'.start)
    (H : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, E.run r = E'.run q → E.part 0 r = E'.part 0 q) :
    ∃ a : Curve, a.Prefix E ∧ a.Prefix E' ∧ ∀ b : Curve, b.Prefix E → b.Prefix E' → b.Prefix a := by
  let S : Set ℝ := {r | r ∈ unitInterval ∧ E.run r ∈ E'.run '' unitInterval}
  have hE' : IsClosed (E'.run '' unitInterval) :=
    (isCompact_Icc.image (P222.continuous_run E')).isClosed
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (hE'.preimage (P222.continuous_run E))
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, hs.symm⟩
  obtain ⟨m, ⟨hm, q, hq, hqe⟩, hmax⟩ := hS.exists_isGreatest ⟨0, h0⟩
  have he := H m hm q hq hqe.symm
  refine ⟨E.part 0 m, ⟨m, hm, rfl⟩, ⟨q, hq, he.symm⟩, ?_⟩
  rintro b ⟨r, hr, rfl⟩ ⟨v, hv, hve⟩
  have h1 : E.run r = E'.run v := by
    have := congrArg Curve.finish hve
    rwa [N31_6.finish_part, N31_6.finish_part, eq_comm] at this
  have hrm : r ≤ m := hmax ⟨hr, v, hv, h1.symm⟩
  rcases hm.1.eq_or_lt with h | h
  · have : r = m := le_antisymm hrm (h ▸ hr.1)
    rw [this]; exact N43_1Fin.prefix_refl _
  · have hrI : r / m ∈ unitInterval := ⟨div_nonneg hr.1 h.le, (div_le_one h).2 hrm⟩
    refine ⟨r / m, hrI, ?_⟩
    rw [P222.prefix_part E hm ⟨le_rfl, zero_le_one⟩ hrI, mul_zero, mul_div_cancel₀ _ h.ne']

theorem commonPrefix_spec {E E' : Curve} (hs : E.start = E'.start)
    (H : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, E.run r = E'.run q → E.part 0 r = E'.part 0 q) :
    (commonPrefix E E').Prefix E ∧ (commonPrefix E E').Prefix E' :=
  let h := Classical.epsilon_spec (p := fun a : Curve => a.Prefix E ∧ a.Prefix E' ∧
    ∀ b : Curve, b.Prefix E → b.Prefix E' → b.Prefix a) (greatest_prefix hs H)
  ⟨h.1, h.2.1⟩

/-- A reading of one curve in two charts with the same sides of its contacts. -/
theorem readout_signs (K : Set Sph) (V : Window) {R : Set Sph} {f g : SphereMap} {C : Curve}
    (hs : SameSigns R f g C.trace) (A : List DirectedPortion) :
    anchoredReadout K V R f A C = anchoredReadout K V R g A C := by
  have hI : ∀ z : Sph, C.firstTime {z} ∈ unitInterval := fun z =>
    ⟨N2_9.firstTime_nonneg C _, N2_9.firstTime_le_one C _⟩
  have hd : ∀ a b : Sph, firstDirectionIn R f C (C.firstTime {a}) (C.firstTime {b}) =
      firstDirectionIn R g C (C.firstTime {a}) (C.firstTime {b}) := by
    intro a b
    unfold firstDirectionIn
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := contactClock_mem (hI a) (hI b) hc
      exact congrArg some (decide_eq_decide.2 (hs _ (mem_image_of_mem _ h1) h2))
    · rfl
  unfold anchoredReadout
  simp only [hd]

section fan
variable {F : SphereMap} {x : ℂ} {y : ℕ → ℂ} {p : ℕ → Curve}

theorem map_simple (hF : CallerMap F) (h : DiskFan x y p) (i : ℕ) : ((p i).map F).Simple :=
  N9_3Fin.simple_map' compact_cdisc (h.facts.simple i) (h.inside i) hF.cont hF.inj

theorem map_start (hF : CallerMap F) (h : DiskFan x y p) (i : ℕ) :
    ((p i).map F).start = F (pt x) := by
  obtain ⟨-, -, -, h0, -, hrun, -⟩ :=
    N5_4.mapped_prefix_clock compact_cdisc (h.inside i) hF.cont hF.inj (h.nontrivial i)
  have := hrun 0
  rw [h0] at this
  exact this.trans (congrArg F (h.start i))

/-- Every time of an image path, with its time on the disk path. -/
theorem pull_time (hF : CallerMap F) (h : DiskFan x y p) (i : ℕ) {t : ℝ} (ht : t ∈ unitInterval) :
    ∃ r ∈ unitInterval, ((p i).map F).run t = F ((p i).run r) ∧
      ((p i).map F).part 0 t = ((p i).part 0 r).map F := by
  obtain ⟨-, -, hsur, -, -, hrun, hpart⟩ :=
    N5_4.mapped_prefix_clock compact_cdisc (h.inside i) hF.cont hF.inj (h.nontrivial i)
  obtain ⟨u, hu⟩ := hsur ⟨t, ht⟩
  have h1 := hrun u
  have h2 := hpart u
  rw [hu] at h1 h2
  exact ⟨u, u.2, h1, h2.symm⟩

/-- Image paths meet on common prefixes only. -/
theorem map_meets (hF : CallerMap F) (h : DiskFan x y p) (i j : ℕ) {t v : ℝ}
    (ht : t ∈ unitInterval) (hv : v ∈ unitInterval)
    (he : ((p i).map F).run t = ((p j).map F).run v) :
    ((p i).map F).part 0 t = ((p j).map F).part 0 v := by
  obtain ⟨r, hr, h1, h2⟩ := pull_time hF h i ht
  obtain ⟨q, hq, h3, h4⟩ := pull_time hF h j hv
  have h5 : (p i).run r = (p j).run q := hF.inj (h.inside i (mem_image_of_mem _ hr))
    (h.inside j (mem_image_of_mem _ hq)) (h1.symm.trans (he.trans h3))
  rw [h2, h4, P222.common_prefix_eq (h.facts.simple i) (h.facts.simple j) (h.facts.meets i j)
    hr hq h5]

/-- The way to an anchor. -/
theorem through_anchor (hF : CallerMap F) (h : DiskFan x y p) {i : ℕ} {a : Curve} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (ha : ((p i).map F).part s t = a) :
    a.finish = ((p i).map F).run t ∧
      ((p i).map F).through {a.finish} = ((p i).map F).part 0 t := by
  have hf : a.finish = ((p i).map F).run t := by rw [← ha]; exact N31_6.finish_part _ s t
  refine ⟨hf, ?_⟩
  unfold Curve.through
  rw [hf, P222.firstTime_run (map_simple hF h i) ⟨hs.trans hst.le, ht⟩]

/-- **A contact before an interior point of a common way has one side.** -/
theorem same_side (h : DiskFan x y p) {i j : ℕ} {r q τ : ℝ} (hsh : Shared (p i) (p j) r q)
    (hτ : 0 ≤ τ) (hτr : τ < r) {w : ℂ} (hw : ‖w‖ = 1) (hwe : (p i).run τ = pt w) :
    w ≠ y i ∧ w ≠ y j ∧
      (0 < (chordCoord x (y i) w).re ↔ 0 < (chordCoord x (y j) w).re) := by
  have hr0 : 0 < r := hτ.trans_lt hτr
  have hq0 : 0 < q := hsh.pos_of_pos hr0
  let C : Set Sph := (p i).run '' Icc 0 τ
  let T : Set Sph := (p i).run '' Icc r 1 ∪ (p j).run '' Icc q 1
  have hr := hsh.hr
  have hq := hsh.hq
  have hjoin : (p i).run r = (p j).run q := by
    simpa using hsh.run (x := 1) ⟨zero_le_one, le_rfl⟩
  have hC : IsPreconnected C := isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn
  have hT : IsPreconnected T := IsPreconnected.union _ (mem_image_of_mem _ ⟨le_rfl, hr.2⟩)
    (hjoin ▸ mem_image_of_mem _ ⟨le_rfl, hq.2⟩)
    (isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn)
    (isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn)
  have hTc : IsClosed T := (isCompact_Icc.image (P222.continuous_run _)).isClosed.union
    (isCompact_Icc.image (P222.continuous_run _)).isClosed
  have hCd : C ⊆ closure disc :=
    (image_mono (Icc_subset_Icc_right (hτr.le.trans hr.2))).trans (h.inside i)
  have hTd : T ⊆ closure disc := union_subset
    ((image_mono (Icc_subset_Icc_left hr.1)).trans (h.inside i))
    ((image_mono (Icc_subset_Icc_left hq.1)).trans (h.inside j))
  have hCT : Disjoint C T := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · have := h.facts.simple i ⟨hr.1.trans hv.1, hv.2⟩
        ⟨hu.1, hu.2.trans (hτr.le.trans hr.2)⟩ he
      linarith [hu.2, hv.1]
    · have hur : u / r < 1 := (div_lt_one hr0).2 (hu.2.trans_lt hτr)
      have huI : u / r ∈ unitInterval := ⟨div_nonneg hu.1 hr0.le, hur.le⟩
      have h1 := hsh.run huI
      rw [mul_div_cancel₀ _ hr0.ne'] at h1
      have h2 := h.facts.simple j ⟨hq.1.trans hv.1, hv.2⟩ (Shared.mul_mem hq huI)
        (he.trans h1)
      have h3 : q * (u / r) < q := mul_lt_of_lt_one_right hq0 hur
      linarith [hv.1]
  have hwC : pt w ∈ C := ⟨τ, ⟨hτ, le_rfl⟩, hwe⟩
  have hxC : pt x ∈ C := ⟨0, ⟨le_rfl, hτ⟩, h.start i⟩
  have hiT : pt (y i) ∈ T := Or.inl ⟨1, ⟨hr.2, le_rfl⟩, h.finish i⟩
  have hjT : pt (y j) ∈ T := Or.inr ⟨1, ⟨hq.2, le_rfl⟩, h.finish j⟩
  have hwi : w ≠ y i := fun he => disjoint_left.1 hCT hwC (he ▸ hiT)
  have hwj : w ≠ y j := fun he => disjoint_left.1 hCT hwC (he ▸ hjT)
  refine ⟨hwi, hwj, ?_⟩
  by_cases hy : y i = y j
  · rw [hy]
  · exact side_of_arcSide h.source hw (h.target i) (h.target j) (h.ne i) (h.ne j) hwi hwj
      (not_interlaced hC hT hTc hCd hTd hCT h.source hw (h.target i) (h.target j) hxC hwC
        hiT hjT hy)

/-- Two targets with one anchor: the ways agree and the contacts have one side. -/
theorem anchor_common (hF : CallerMap F) (h : DiskFan x y p) {i j : ℕ} {a : Curve}
    (haR : a.finish ∈ F '' disc) (hi : UsesAnchor ((p i).map F) a)
    (hj : UsesAnchor ((p j).map F) a) :
    ((p i).map F).through {a.finish} = ((p j).map F).through {a.finish} ∧
      SameSigns (F '' disc) (F ∘ discChord x (y i)) (F ∘ discChord x (y j))
        (((p i).map F).through {a.finish}).trace := by
  obtain ⟨s, t, hs, hst, ht, hP⟩ := hi
  obtain ⟨s', t', hs', hst', ht', hQ⟩ := hj
  obtain ⟨hf, hthr⟩ := through_anchor hF h hs hst ht hP
  obtain ⟨hf', hthr'⟩ := through_anchor hF h hs' hst' ht' hQ
  have htI : t ∈ unitInterval := ⟨hs.trans hst.le, ht⟩
  have htI' : t' ∈ unitInterval := ⟨hs'.trans hst'.le, ht'⟩
  obtain ⟨r, hr, h1, h2⟩ := pull_time hF h i htI
  obtain ⟨q, hq, h3, -⟩ := pull_time hF h j htI'
  have hpq : (p i).run r = (p j).run q := hF.inj (h.inside i (mem_image_of_mem _ hr))
    (h.inside j (mem_image_of_mem _ hq)) (h1.symm.trans (hf.symm.trans (hf'.trans h3)))
  have hsh : Shared (p i) (p j) r q := ⟨h.facts.simple i, h.facts.simple j, hr, hq,
    P222.common_prefix_eq (h.facts.simple i) (h.facts.simple j) (h.facts.meets i j) hr hq hpq⟩
  refine ⟨by rw [hthr, hthr', map_meets hF h i j htI htI' (hf.symm.trans hf')], ?_⟩
  have hrd : (p i).run r ∈ disc := by
    obtain ⟨u, hu, hue⟩ := haR
    rwa [← hF.inj (subset_closure hu) (h.inside i (mem_image_of_mem _ hr))
      (hue.trans (hf.trans h1))]
  intro z hz hzR
  have hsub : ((p i).part 0 r).trace ⊆ closure disc :=
    (prefix_trace_subset ⟨r, hr, rfl⟩).trans (h.inside i)
  rw [hthr, h2, N4_1.trace_map_compact compact_cdisc hsub hF.cont,
    N15_1.trace_part _ le_rfl hr.1 hr.2] at hz
  obtain ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩ := hz
  have hvc : (p i).run τ ∈ closure disc :=
    h.inside i (mem_image_of_mem _ ⟨hτ.1, hτ.2.trans hr.2⟩)
  have hnd : (p i).run τ ∉ disc := fun hd => by
    have := mem_image_of_mem F hd
    rw [← hF.isOpen.interior_eq] at this
    exact hzR.2 this
  rw [N78Ray.closure_disc] at hvc
  obtain ⟨w, hw, hwe⟩ := hvc
  have hw1 : ‖w‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun hl => hnd ?_)
    rw [← hwe]; exact (disc_iff w).2 hl
  have hτr : τ < r := lt_of_le_of_ne hτ.2 fun he => hnd (he ▸ hrd)
  obtain ⟨n1, n2, hside⟩ := same_side h hsh hτ.1 hτr hw1 hwe.symm
  rw [← hwe]
  change (0 < (value (InverseOn _ _ (F (pt w)))).re ↔ 0 < (value (InverseOn _ _ (F (pt w)))).re)
  rw [inverseOn_caller hF h.source (h.target i) (h.ne i) n1 hw1,
    inverseOn_caller hF h.source (h.target j) (h.ne j) n2 hw1]
  exact hside

/-- **The record of two anchors does not depend on their representatives.** -/
theorem anchor_read_eq (hF : CallerMap F) (h : DiskFan x y p) (K : Set Sph) (V : Window)
    (A : List DirectedPortion) {i i' k k' : ℕ} {a b : Curve} (haR : a.finish ∈ F '' disc)
    (hbR : b.finish ∈ F '' disc)
    (hi : UsesAnchor ((p i).map F) a) (hi' : UsesAnchor ((p i').map F) a)
    (hk : UsesAnchor ((p k).map F) b) (hk' : UsesAnchor ((p k').map F) b) :
    anchoredReadout K V (F '' disc) (F ∘ discChord x (y i)) A
        (commonPrefix (((p i).map F).through {a.finish}) (((p k).map F).through {b.finish})) =
      anchoredReadout K V (F '' disc) (F ∘ discChord x (y i')) A
        (commonPrefix (((p i').map F).through {a.finish}) (((p k').map F).through {b.finish})) := by
  obtain ⟨e1, hs⟩ := anchor_common hF h haR hi hi'
  obtain ⟨e2, -⟩ := anchor_common hF h hbR hk hk'
  rw [← e1, ← e2]
  refine readout_signs K V (fun z hz => hs z ?_) A
  refine prefix_trace_subset (commonPrefix_spec ?_ ?_).1 hz
  · show Curve.start (Curve.part _ 0 _) = Curve.start (Curve.part _ 0 _)
    rw [N31_6.start_part, N31_6.start_part]
    exact (map_start hF h i).trans (map_start hF h k).symm
  · intro r hr q hq he
    have hI : ∀ (c : Curve) (z : Sph), c.firstTime {z} ∈ unitInterval := fun c z =>
      ⟨N2_9.firstTime_nonneg c _, N2_9.firstTime_le_one c _⟩
    unfold Curve.through at he ⊢
    rw [N1_1.part_run _ (hI _ _) hr, N1_1.part_run _ (hI _ _) hq] at he
    rw [P222.prefix_part _ (hI _ _) ⟨le_rfl, zero_le_one⟩ hr,
      P222.prefix_part _ (hI _ _) ⟨le_rfl, zero_le_one⟩ hq, mul_zero, mul_zero]
    exact map_meets hF h i k (Shared.mul_mem (hI _ _) hr) (Shared.mul_mem (hI _ _) hq) he

/-- The targets which use an interior arc of the caller form an open set. -/
theorem near_uses_map (hF : CallerMap F) (h : DiskFan x y p) (i : ℕ) {a : Curve}
    (haR : a.finish ∈ F '' disc) (hi : UsesAnchor ((p i).map F) a) :
    ∃ O ∈ 𝓝 (y i), ∀ j, y j ∈ O → UsesAnchor ((p j).map F) a := by
  obtain ⟨s, t, hs, hst, ht, hP⟩ := hi
  obtain ⟨hf, -⟩ := through_anchor hF h hs hst ht hP
  have htI : t ∈ unitInterval := ⟨hs.trans hst.le, ht⟩
  obtain ⟨r, hr, h1, -⟩ := pull_time hF h i htI
  have hrd : (p i).run r ∈ disc := by
    obtain ⟨u, hu, hue⟩ := haR
    rwa [← hF.inj (subset_closure hu) (h.inside i (mem_image_of_mem _ hr))
      (hue.trans (hf.trans h1))]
  obtain ⟨O, hO, hO'⟩ := near_target h.facts i hrd
  rw [h.finish i] at hO
  refine ⟨pt ⁻¹' O, OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO, fun j hj => ?_⟩
  obtain ⟨q, hq, hqe⟩ := (hO' j (by rw [h.finish j]; exact hj)).2 (mem_image_of_mem _ hr)
  obtain ⟨-, -, -, -, -, hrun, -⟩ :=
    N5_4.mapped_prefix_clock compact_cdisc (h.inside j) hF.cont hF.inj (h.nontrivial j)
  obtain ⟨v, hv⟩ : ∃ v : unitInterval, ((p j).map F).run v = F ((p j).run q) :=
    ⟨_, hrun ⟨q, hq⟩⟩
  have he : ((p i).map F).run t = ((p j).map F).run v := by rw [h1, hv, hqe]
  have hsh : Shared ((p i).map F) ((p j).map F) t v :=
    ⟨map_simple hF h i, map_simple hF h j, htI, v.2, map_meets hF h i j htI v.2 he⟩
  have ht0 : 0 < t := hs.trans_lt hst
  have hv0 : (0 : ℝ) < v := hsh.pos_of_pos ht0
  have hsi : s / t ∈ unitInterval := ⟨div_nonneg hs ht0.le, (div_le_one ht0).2 hst.le⟩
  refine ⟨v * (s / t), v, mul_nonneg hv0.le hsi.1,
    mul_lt_of_lt_one_right hv0 ((div_lt_one ht0).2 hst), v.2.2, ?_⟩
  have h2 := congrArg (fun c : Curve => c.part (s / t) 1) hsh.eq
  rw [P222.prefix_part _ htI hsi ⟨zero_le_one, le_rfl⟩,
    P222.prefix_part _ v.2 hsi ⟨zero_le_one, le_rfl⟩, mul_one, mul_one,
    mul_div_cancel₀ s ht0.ne'] at h2
  rw [← h2, hP]

end fan

/-- The first test which uses the arc a. -/
def anchorIndex (P : ℕ → Curve) (a : Curve) : ℕ :=
  if h : ∃ j, UsesAnchor (P j) a then Nat.find h else 0

theorem anchorIndex_spec {P : ℕ → Curve} {a : Curve} (h : ∃ j, UsesAnchor (P j) a) :
    UsesAnchor (P (anchorIndex P a)) a := by
  unfold anchorIndex; rw [dite_eq_left h]; exact Nat.find_spec h

/-- `TargetSystem.anchorPrefix` for one fan of the disk. -/
def anchorRecord (F : SphereMap) (x : ℂ) (y : ℕ → ℂ) (p : ℕ → Curve) (K : Set Sph) (V : Window)
    (A : List DirectedPortion) (a b : Curve) : List (DirectedRecord Sph) :=
  let P := fun j => (p j).map F
  if (∃ j, UsesAnchor (P j) a) ∧ (∃ j, UsesAnchor (P j) b) then
    anchoredReadout K V (F '' disc) (F ∘ discChord x (y (anchorIndex P a))) A
      (commonPrefix ((P (anchorIndex P a)).through {a.finish})
        ((P (anchorIndex P b)).through {b.finish})) else []

/-- **A refinement of the tests changes no anchor prefix.** -/
theorem anchorRecord_refine {F : SphereMap} (hF : CallerMap F) {x : ℂ} {y o : ℕ → ℂ}
    {p po : ℕ → Curve} (h : DiskFan x y p)
    (hsub : ∀ k, ∃ j, y j = o k ∧ p j = po k)
    (hd : ∀ j, ∀ O ∈ 𝓝 (y j), ∃ k, o k ∈ O) (K : Set Sph) (V : Window)
    (A : List DirectedPortion) {a b : Curve} (ha : a.finish ∈ F '' disc)
    (hb : b.finish ∈ F '' disc) :
    anchorRecord F x o po K V A a b = anchorRecord F x y p K V A a b := by
  have hu : ∀ {c : Curve}, c.finish ∈ F '' disc →
      ((∃ k, UsesAnchor ((po k).map F) c) ↔ ∃ j, UsesAnchor ((p j).map F) c) := by
    intro c hc
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨j, -, hp⟩ := hsub k
      exact ⟨j, hp ▸ hk⟩
    · rintro ⟨j, hj⟩
      obtain ⟨O, hO, hO'⟩ := near_uses_map hF h j hc hj
      obtain ⟨k, hk⟩ := hd j O hO
      obtain ⟨l, hl, hp⟩ := hsub k
      exact ⟨k, hp ▸ hO' l (hl ▸ hk)⟩
  unfold anchorRecord
  by_cases hc : (∃ j, UsesAnchor ((p j).map F) a) ∧ (∃ j, UsesAnchor ((p j).map F) b)
  · have hc' := hc.imp (hu ha).2 (hu hb).2
    simp only [hc, hc', and_self, ite_true]
    obtain ⟨i, hi, hip⟩ := hsub (anchorIndex (fun k => (po k).map F) a)
    obtain ⟨k, -, hkp⟩ := hsub (anchorIndex (fun k => (po k).map F) b)
    have ua := anchorIndex_spec (P := fun k => (po k).map F) hc'.1
    have ub := anchorIndex_spec (P := fun k => (po k).map F) hc'.2
    simp only [← hi, ← hip, ← hkp] at ua ub ⊢
    exact anchor_read_eq hF h K V A ha hb ua
      (anchorIndex_spec (P := fun j => (p j).map F) hc.1) ub
      (anchorIndex_spec (P := fun j => (p j).map F) hc.2)
  · have hc' := mt (fun q => (And.imp (hu ha).1 (hu hb).1 q)) hc
    simp only [hc, hc', ite_false]

end CriticalFK.P227
#print axioms CriticalFK.P227.anchorRecord_refine
