import CriticalFK.P464PastTwo

/-! P464, part 7: `past_sub`: what is known at the time `S'` belongs, on `{S' < S}`, to the past of `S`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464
open S05 S44
open S07 (geometricMarks SignedRecord signedPast signedStopPast)

variable {c : ℝ} {x y : ℂ} {S S' : Fld dWin → ℝ≥0}

/-- Maps into the layers. -/
theorem meas_layer {Ω : Type} [MeasurableSpace Ω] {A : Ω → S10.Layer}
    (h1 : ∀ U : Set ℂ, IsOpen U → MeasurableSet {ω | ((A ω).trace ∩ U).Nonempty}) (h2 : ∀ n, Measurable fun ω => (A ω).label n) :
    Measurable A := by
  refine measurable_iff_comap_le.2 ?_
  refine (MeasurableSpace.comap_sup ..).trans_le (sup_le ?_ ?_)
  · rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 ?_
    refine measurable_generateFrom ?_
    rintro _ ⟨U, hU, rfl⟩
    exact h1 U hU
  · rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.1 (measurable_pi_iff.2 h2)

/-- Two cases. -/
theorem nul_ite {Ω β : Type} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace β] {E : Set Ω} (hE : MeasurableSet[Nul P m] E)
    {f f' k : Ω → β} (hf : Measurable[Nul P m] f) (hf' : Measurable[Nul P m] f') (h : ∀ ω, k ω = if ω ∈ E then f ω else f' ω) :
    Measurable[Nul P m] k := by
  rw [funext h]
  exact @Measurable.ite _ _ _ _ (Nul P m) _ (fun ω => ω ∈ E) _ hE hf hf'

section
variable (hS' : Stp c x y S') (h1 : Q13_transport) (hg : GoodMarks x y)
  (h0 : ∀ᵐ J ∂levelLaw c, ZeroGap (signedExploration c x y J).geometry (S' J))
include hS' h1 hg h0

/-- The layer at `S'`. -/
theorem meas_rev_at : Measurable[Nul (levelLaw c) (Pst c x y S)] fun J =>
    if S' J < S J then (signedExploration c x y J).revealed (S' J) else S10.emptyLayer := by
  let := Nul (levelLaw c) (Pst c x y S)
  refine meas_layer (fun U hU => ?_) fun n => ?_
  · have hE : MeasurableSet {J | S' J < S J} := stp_lt hS'
    by_cases hD : (frontier IGBlueprint.D ∩ U).Nonempty
    · refine nul_congr hE (ae_of_all _ fun J => propext ?_)
      show ((if S' J < S J then (signedExploration c x y J).revealed (S' J) else S10.emptyLayer).trace ∩ U).Nonempty ↔ S' J < S J
      split_ifs with h
      · refine iff_of_true ?_ h
        rw [rev_eq hg, rev_trace]
        exact hD.mono (inter_subset_inter_left _ (subset_union_left.trans subset_closure))
      · refine iff_of_false ?_ h
        rintro ⟨z, hz, -⟩; exact hz
    · have hm : MeasurableSet ({J | S' J < S J} ∩ ⋃ q : ℚ, {J | gd x y ((signedExploration c x y J).geometry.full
          (min (min (q : ℝ).toNNReal (cutT S S' J)) (S J))) ∈ U}) :=
        hE.inter (MeasurableSet.iUnion fun q => (meas_gd.comp (meas_full hS' _)) hU.measurableSet)
      refine nul_congr hm ?_
      filter_upwards [ae_fine h1 hg] with J hJ
      refine propext ?_
      show ((if S' J < S J then (signedExploration c x y J).revealed (S' J) else S10.emptyLayer).trace ∩ U).Nonempty ↔
        S' J < S J ∧ J ∈ ⋃ q : ℚ, {J | _}
      split_ifs with h
      · rw [rev_eq hg, rev_trace, hit_iff hJ.reg.cont hU]
        have e : cutT S S' J = S' J := ite_eq_left h
        simp only [mem_iUnion, mem_ofPred_eq, e, hD, false_or, h, true_and]
        refine exists_congr fun q => ?_
        rw [hJ.tr, min_eq_left ((min_le_right _ _).trans h.le : min (q : ℝ).toNNReal (S' J) ≤ S J)]
      · refine iff_of_false ?_ fun k => h k.1
        rintro ⟨z, hz, -⟩; exact hz
  · have := meas_label_at (S := S) hS' h1 hg h0 n
    refine nul_fun this (ae_of_all _ fun J => ?_)
    show (if S' J < S J then (signedExploration c x y J).revealed (S' J) else S10.emptyLayer).label n = _
    by_cases h : S' J < S J
    · simp only [h, ite_true]
    · simp only [h, ite_false]; rfl

/-- The whole state at `S'`. -/
theorem meas_state : Measurable[Nul (levelLaw c) (Pst c x y S)] fun J =>
    if S' J < S J then (S' J, stp c x y (S' J) J) else (0, fun _ => (0, S10.emptyLayer)) := by
  let := Nul (levelLaw c) (Pst c x y S)
  have hE : MeasurableSet {J | S' J < S J} := stp_lt hS'
  have k1 : Measurable fun J => if S' J < S J then S' J else 0 := meas_cutT hS'
  have k2 : ∀ s, Measurable fun J => if S' J < S J then (signedExploration c x y J).geometry.full (min s (S' J)) else 0 := fun s => by
    refine nul_ite hE (meas_full hS' s) (@measurable_const _ _ _ (_) (0 : ℂ)) fun J => ?_
    by_cases h : S' J < S J
    · simp only [mem_ofPred_eq, h, ite_true]
      rw [cutT, ite_eq_left h, min_eq_left ((min_le_right _ _).trans h.le : min s (S' J) ≤ S J)]
    · simp only [mem_ofPred_eq, h, ite_false]
  have k3 : ∀ s, Measurable fun J => if S' J < S J then (signedExploration c x y J).revealed (min s (S' J)) else S10.emptyLayer := fun s => by
    have hs : MeasurableSet {J | s ≤ cutT S S' J} := measurableSet_le measurable_const (meas_cutT hS')
    have k : Measurable[Nul (levelLaw c) (Pst c x y S)] fun J => if s ≤ cutT S S' J then (signedExploration c x y J).revealed (min s (S J)) else
        (if S' J < S J then (signedExploration c x y J).revealed (S' J) else S10.emptyLayer) :=
      nul_ite hs (meas_rev s) (meas_rev_at hS' h1 hg h0) fun J => rfl
    refine nul_ite hE k (@measurable_const _ _ _ (_) S10.emptyLayer) fun J => ?_
    by_cases h : S' J < S J
    · have e : cutT S S' J = S' J := ite_eq_left h
      simp only [mem_ofPred_eq, h, ite_true, e]
      split_ifs with h2
      · rw [min_eq_left h2, min_eq_left (h2.trans h.le)]
      · rw [min_eq_right (not_le.1 h2).le]
    · simp only [mem_ofPred_eq, h, ite_false]
  refine nul_fun (k1.prodMk (measurable_pi_iff.2 fun s => (k2 s).prodMk (k3 s))) (ae_of_all _ fun J => ?_)
  by_cases h : S' J < S J
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]

/-- **The past at `S'`, on `{S' < S}`, is in the past of `S`.** -/
theorem past_sub {A : Set (Fld dWin)} (hA : MeasurableSet[Pst c x y S'] A) :
    MeasurableSet[Nul (levelLaw c) (Pst c x y S)] (A ∩ {J | S' J < S J}) := by
  obtain ⟨B, hB, rfl⟩ := hA
  let := Nul (levelLaw c) (Pst c x y S)
  have e : (fun J => (S' J, stp c x y (S' J) J)) ⁻¹' B ∩ {J | S' J < S J} =
      (fun J => if S' J < S J then (S' J, stp c x y (S' J) J) else (0, fun _ => (0, S10.emptyLayer))) ⁻¹' B ∩ {J | S' J < S J} := by
    ext J
    refine and_congr_left fun h => ?_
    have h : S' J < S J := h
    simp only [mem_preimage, h, ite_true]
  rw [e]
  exact (meas_state hS' h1 hg h0 hB).inter (stp_lt hS')

/-- The past grows with the time. -/
theorem nul_mono (hlt : ∀ᵐ J ∂levelLaw c, S' J < S J) :
    Nul (levelLaw c) (Pst c x y S') ≤ Nul (levelLaw c) (Pst c x y S) := by
  refine nul_le fun A hA => nul_congr (past_sub hS' h1 hg h0 hA) ?_
  filter_upwards [hlt] with J hJ
  exact propext ⟨fun h => ⟨h, hJ⟩, fun h => h.1⟩

end

end CriticalFK.P464
