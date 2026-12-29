import CriticalFK.P460Trans
import IGBlueprint.Lib.N8_2ULC

/-! P460: the clauses of `S44.Q13_loops` which are in `S43.U6_1a`: labels, disjoint closures, few large cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 S10

/-- The law of the field in the disk. -/
theorem disk_law : zeroLaw.map (pullAdd dWin S44.toHalf (fun _ => 0)) = gffLaw dWin fun _ => 0 := by
  obtain ⟨N, hN⟩ := exists_N
  have := hN.mar
  have hw : (Word.adjacent (-1) (-1)).ordered := Lib.N3_2.ordered_adj (-1) (-1)
  have hm : Measurable fun q : Om × HField => (q.1 [], q.2) :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk measurable_snd
  have h2 : (TT.P ⊗ₘ N).map Prod.snd = zeroLaw := by
    rw [← field0, ← Lib.N37_3.paired_snd (show (0 : ℝ) < 4 by norm_num) hw, ← first_law hN,
      Measure.map_map measurable_snd hm]; rfl
  have hC := (coupling_of hdsk P201.bd_dWin tt_rgn 0 hN.mar hN.ch).2.1
  have hf : Measurable fun q : Om × HField => (fU hdsk 0 q.2, LL q.1) :=
    ((measurable_fU hdsk 0).comp measurable_snd).prodMk ((tt_rgn.measL hdsk 0).comp measurable_fst)
  rw [← h2, ← funext fU_eq, Measure.map_map (measurable_fU hdsk 0) measurable_snd, ← hC]
  exact (Measure.map_map measurable_fst hf).symm

theorem dir_dWin : IsDirichletDomain dWin := Or.inl P201.bd_dWin

theorem two_map (hT : P201.TV) :
    TwoValuedMap dWin 0 (2 * heightGap) (2 * heightGap) (twoValued dWin 0 (2 * heightGap) (2 * heightGap)) := by
  have hg := P201.gap_pos
  exact (hT.2 dWin dir_dWin 0 _ _ (by positivity) (by positivity) (by linarith)).1

theorem layer_meas (hT : P201.TV) : Measurable S44.loopLayer := (two_map hT).1.comp measurable_pull

theorem ae_valid (hT : P201.TV) : ∀ᵐ h ∂zeroLaw, ValidLayer dWin (S44.loopLayer h) ∧
    ∀ n, CellIndex dWin (S44.loopLayer h) n →
      (S44.loopLayer h).label n = 2 * heightGap ∨ (S44.loopLayer h).label n = -(2 * heightGap) := by
  obtain ⟨h1, h2⟩ := two_map hT
  have h3 := ae_of_ae_map (measurable_id.prodMk h1).aemeasurable h2.2.2.1
  rw [← disk_law] at h3
  filter_upwards [ae_of_ae_map measurable_pull.aemeasurable h3] with h hh
  refine ⟨hh.1, fun n hn => ?_⟩
  rcases hh.2.2.2 n hn with e | e
  · right; exact e.trans (zero_sub _)
  · left; exact e.trans (zero_add _)

/-! ### The loops -/

theorem frontier_pt {U : Window} {z : ℂ} (hz : z ∈ closure (points U)) (hn : z ∉ points U) :
    pt z ∈ frontier (onSphere U) := by
  have ho : IsOpen (onSphere U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
  rw [ho.frontier_eq]
  refine ⟨OnePoint.continuous_coe.continuousOn.image_closure ⟨z, hz, rfl⟩, ?_⟩
  exact fun h => hn (P201.mem_onSphere.1 h)

/-- Two points of a bounded open set lie between two frontier points. -/
theorem frontier_far {U : Set ℂ} (hUo : IsOpen U) (hb : Bornology.IsBounded U) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    ∃ z' ∈ frontier U, ∃ w' ∈ frontier U, dist z w ≤ dist z' w' := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall z
  have hU : ∀ x ∈ U, ‖x - z‖ ≤ R := fun x hx => by have := hR hx; rwa [mem_closedBall, dist_eq_norm] at this
  by_cases e : z = w
  · obtain ⟨x, hx⟩ : (frontier U).Nonempty := by
      refine nonempty_frontier_iff.2 ⟨⟨z, hz⟩, fun h => ?_⟩
      rw [h] at hb; exact NoncompactSpace.noncompact_univ (X := ℂ) (isCompact_of_isClosed_isBounded isClosed_univ hb)
    exact ⟨x, hx, x, hx, by rw [e, dist_self, dist_self]⟩
  have hd : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm e))
  set L : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z) with hL
  have hc : Continuous L := by fun_prop
  have hn : ∀ t : ℝ, ‖L t - z‖ = |t| * ‖w - z‖ := fun t => by
    simp only [hL, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hU z hz)
  set T : ℝ := (R + 1) / ‖w - z‖ with hT
  have hT0 : 0 ≤ T := by positivity
  have out : ∀ t : ℝ, T ≤ |t| → L t ∉ U := fun t ht h => by
    have h1 := hU _ h
    rw [hn] at h1
    have h2 : R + 1 ≤ |t| * ‖w - z‖ := (div_le_iff₀ hd).1 ht
    linarith
  have key : ∀ I : Set ℝ, IsPreconnected I → (∃ t ∈ I, L t ∈ U) → (∃ t ∈ I, L t ∉ U) →
      ∃ t ∈ I, L t ∈ frontier U := by
    rintro I hI ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := Lib.N8_2ULC.meets_frontier (hI.image L hc.continuousOn) hUo
      (mem_image_of_mem _ ha) ha' (mem_image_of_mem _ hb) hb'
    exact ⟨t, ht, hx⟩
  obtain ⟨a, ha, hfa⟩ := key (Iic 0) isPreconnected_Iic ⟨0, mem_Iic.2 le_rfl, by simpa [hL] using hz⟩
    ⟨-T, by simpa using hT0, out _ (by rw [abs_neg, abs_of_nonneg hT0])⟩
  obtain ⟨b, hb', hfb⟩ := key (Ici 1) isPreconnected_Ici ⟨1, mem_Ici.2 le_rfl, by simpa [hL] using hw⟩
    ⟨max 1 T, mem_Ici.2 (le_max_left _ _), out _ (by rw [abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]; exact le_max_right _ _)⟩
  refine ⟨_, hfa, _, hfb, ?_⟩
  rw [dist_comm z w, dist_comm (L a), dist_eq_norm, dist_eq_norm]
  have h1 : L b - L a = ((b - a : ℝ) : ℂ) * (w - z) := by simp only [hL]; push_cast; ring
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have ha' : a ≤ 0 := ha
  have hb'' : 1 ≤ b := hb'
  have : 1 ≤ |b - a| := (by linarith : (1 : ℝ) ≤ b - a).trans (le_abs_self _)
  nlinarith

/-- The spherical distance controls the plane distance in the disk. -/
theorem sphere_far {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
    ε ≤ dist z w → δ < @dist ST3.Sphere _ (pt z) (pt w) := by
  set K : Set (ℂ × ℂ) := (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩ {q | ε ≤ dist q.1 q.2} with hK
  have hKc : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const continuous_dist)
  have hc : Continuous fun q : ℂ × ℂ => @dist ST3.Sphere _ (pt q.1) (pt q.2) :=
    Continuous.dist (α := ST3.Sphere) (OnePoint.continuous_coe.comp continuous_fst)
      (OnePoint.continuous_coe.comp continuous_snd)
  rcases K.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun z hz w hw h => ?_⟩
    have : (z, w) ∈ K := ⟨⟨hz, hw⟩, h⟩
    rw [h0] at this; exact absurd this (notMem_empty _)
  · obtain ⟨q, hq, hm⟩ := hKc.exists_isMinOn h0 hc.continuousOn
    have h1 : 0 < @dist ST3.Sphere _ (pt q.1) (pt q.2) := dist_pos.2 fun e => by
      have h2 : ε ≤ dist q.1 q.2 := hq.2
      rw [OnePoint.coe_injective e, dist_self] at h2; linarith
    refine ⟨@dist ST3.Sphere _ (pt q.1) (pt q.2) / 2, half_pos h1, fun z hz w hw h => ?_⟩
    have h2 := hm (show (z, w) ∈ K from ⟨⟨hz, hw⟩, h⟩)
    exact (half_lt_self h1).trans_le h2

/-- The clauses on the loops, for one layer. -/
theorem loops_layer {A : Layer} (hv : ValidLayer dWin A) {Γ : ST3.LoopCollection} (hΓ : Γ.IsSimpleDisjoint)
    (e : {n : ℕ // CellIndex dWin A n} ≃ ST3.Occurrence Γ)
    (he : ∀ n, (ST3.occurrenceLoop (e n)).IsSimple ∧
      (ST3.occurrenceLoop (e n)).trace = frontier (onSphere (cell dWin A n))) :
    (∀ n m, CellIndex dWin A n → CellIndex dWin A m → n ≠ m →
      Disjoint (closure (points (cell dWin A n))) (closure (points (cell dWin A m)))) ∧
    ∀ ε : ℝ, 0 < ε → {n | CellIndex dWin A n ∧ ε < Metric.diam (points (cell dWin A n))}.Finite := by
  refine ⟨fun n m hn hm hnm => ?_, fun ε hε => ?_⟩
  · refine disjoint_left.2 fun z hz hz' => ?_
    have hd := hv.2.2.2.2 n m hnm
    have a1 : z ∉ points (cell dWin A n) := fun h =>
      disjoint_left.1 (hd.closure_right (cell dWin A n).isOpen) h hz'
    have a2 : z ∉ points (cell dWin A m) := fun h =>
      disjoint_left.1 (hd.symm.closure_right (cell dWin A m).isOpen) h hz
    have b1 := frontier_pt hz a1
    have b2 := frontier_pt hz' a2
    have h1 := hΓ.2 (e ⟨n, hn⟩) (e ⟨m, hm⟩) fun h => hnm (congrArg Subtype.val (e.injective h))
    rw [(he ⟨n, hn⟩).2, (he ⟨m, hm⟩).2] at h1
    exact disjoint_left.1 h1 b1 b2
  · obtain ⟨δ, hδ, hf⟩ := sphere_far hε
    set S := {a : ST3.NonconstantLoop | δ < a.val.diameter ∧ Γ.multiplicity a ≠ 0}
    have hS : S.Finite := Γ.locallyFinite δ hδ
    have hS2 : {i : ST3.Occurrence Γ | i.val.1 ∈ S}.Finite := by
      have h1 : (⋃ a ∈ S, (fun k => (a, k)) '' Iio (Γ.multiplicity a)).Finite :=
        hS.biUnion fun a _ => (finite_Iio _).image _
      refine Finite.of_finite_image (f := Subtype.val) (h1.subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨i, hi, rfl⟩
      exact mem_iUnion₂.2 ⟨i.val.1, hi, i.val.2, i.property, rfl⟩
    have hS3 := (hS2.preimage e.injective.injOn).image Subtype.val
    refine hS3.subset fun n ⟨hn, hd⟩ => ⟨⟨n, hn⟩, ?_, rfl⟩
    show (e ⟨n, hn⟩).val.1 ∈ S
    refine ⟨?_, Nat.ne_zero_of_lt (e ⟨n, hn⟩).property⟩
    have hsub : points (cell dWin A n) ⊆ closedBall 0 1 := fun x hx =>
      mem_closedBall_zero_iff.2 (P88.mem_disk.1 (P202.cell_le' dWin A n hx)).le
    have hb : Bornology.IsBounded (points (cell dWin A n)) := isBounded_closedBall.subset hsub
    obtain ⟨z, hz, w, hw, hzw⟩ : ∃ z ∈ points (cell dWin A n), ∃ w ∈ points (cell dWin A n), ε < dist z w := by
      by_contra! hc
      exact absurd (Metric.diam_le_of_forall_dist_le hε.le hc) (not_le.2 hd)
    obtain ⟨z', hz', w', hw', h1⟩ := frontier_far (cell dWin A n).isOpen hb hz hw
    have hcl : frontier (points (cell dWin A n)) ⊆ closedBall 0 1 :=
      frontier_subset_closure.trans (closure_minimal hsub isClosed_closedBall)
    have h2 := hf z' (hcl hz') w' (hcl hw') (hzw.le.trans h1)
    have ho := (cell dWin A n).isOpen
    have fr : ∀ {x}, x ∈ frontier (points (cell dWin A n)) → pt x ∈ frontier (onSphere (cell dWin A n)) :=
      fun {x} hx => by
        have hx' : x ∈ closure (points (cell dWin A n)) \ points (cell dWin A n) := ho.frontier_eq ▸ hx
        exact frontier_pt hx'.1 hx'.2
    show δ < Metric.diam (ST3.occurrenceLoop (e ⟨n, hn⟩)).trace
    rw [(he ⟨n, hn⟩).2]
    exact h2.trans_le (Metric.dist_le_diam_of_mem (α := ST3.Sphere) (isCompact_univ.isBounded.subset (subset_univ _))
      (fr hz') (fr hw'))

theorem ae_loops (h : S43.U6_1a) : ∀ᵐ h ∂zeroLaw, let A := S44.loopLayer h
    (∀ n m, CellIndex dWin A n → CellIndex dWin A m → n ≠ m →
      Disjoint (closure (points (cell dWin A n))) (closure (points (cell dWin A m)))) ∧
    ∀ ε : ℝ, 0 < ε → {n | CellIndex dWin A n ∧ ε < Metric.diam (points (cell dWin A n))}.Finite := by
  have hT : P201.TV := ⟨h.1, h.2.1⟩
  have h1 : ∀ᵐ A ∂S43.signedLayerLaw dWin 0, _ := h.2.2.1 dWin dir_dWin P201.bd_dWin.2 0
  unfold S43.signedLayerLaw at h1
  rw [← disk_law] at h1
  filter_upwards [ae_of_ae_map measurable_pull.aemeasurable (ae_of_ae_map (two_map hT).1.aemeasurable h1),
    ae_valid hT] with h ⟨Γ, hΓ, e, he⟩ hv
  exact loops_layer hv.1 hΓ e he

end CriticalFK.P460
