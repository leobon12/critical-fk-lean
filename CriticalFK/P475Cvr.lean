import CriticalFK.P475LawsPast
import CriticalFK.P475Cut

/-! P475: **from stations to laws**: if countably many disjoint stations cover an event and the disk on this event is similar to critical disks, then
the branch is like a critical cut of random size. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked branchPath cutReadout CriticalBranch MatchedJumps CornerRegular Node RecursiveInput freshTreeUniforms)
open S44 (levelLaw critLaw signedSample cutLaw)

/-- The event `F` is covered by disjoint stations with the branch `X`. -/
def Cvr (pk : Pick) (μ : Measure S05.D) (c : ℝ) (F : Set RecursiveInput) (X : RecursiveInput → CriticalBranch) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (v : ι → Node) (S : ∀ i, Stn pk μ c (v i)), (Pairwise fun i j => AEDisjoint (Lw μ c) (S i).E (S j).E) ∧
    (F =ᵐ[Lw μ c] ⋃ i, (S i).E) ∧ ∀ i, ∀ᵐ w ∂(Lw μ c).restrict (S i).E, X w = cutReadout 2 ((S i).smpl w)

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {pk : Pick} {μ : Measure S05.D} [IsFiniteMeasure μ] {c : ℝ} {F : Set RecursiveInput}
  {X : RecursiveInput → CriticalBranch}

theorem mkd_sum {ι : Type} (m : ι → Measure S05.D) : mkd (Measure.sum m) = Measure.sum fun i => mkd (m i) := by
  unfold mkd
  rw [Measure.prod_sum_left, Measure.map_sum P229.measurable_fresh.aemeasurable]

instance Lw_fin : IsFiniteMeasure (Lw μ c) := by
  have := level_prob c
  unfold Lw; infer_instance

theorem sum_cover {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} {E : ι → Set Ω} (mE : ∀ i, MeasurableSet (E i))
    (dE : Pairwise fun i j => AEDisjoint P (E i) (E j)) {F : Set Ω} (hF : F =ᵐ[P] ⋃ i, E i) : P.restrict F = Measure.sum fun i => P.restrict (E i) := by
  rw [Measure.restrict_congr_set hF, Measure.restrict_iUnion_ae dE fun i => (mE i).nullMeasurableSet]

omit [IsFiniteMeasure μ] in
theorem Stn.dk_law {v : Node} (S : Stn pk μ c v) : MeasurePreserving (fun w => S.m (S.X w)) ((Lw μ c).restrict S.E) S.dk := by
  have := level_prob S.b
  exact measurePreserving_fst.comp S.tri_law

omit [IsFiniteMeasure μ] in
theorem Cvr.null (h : Cvr pk μ c F X) : NullMeasurableSet F (Lw μ c) := by
  obtain ⟨ι, _, v, S, -, hF, -⟩ := h
  exact (MeasurableSet.iUnion fun i => (S i).mE).nullMeasurableSet.congr hF.symm

omit [IsFiniteMeasure μ] in
/-- The disk of the node is measurable. -/
theorem Cvr.disk (h : Cvr pk μ c F X) : AEMeasurable (fun w => (X w).parent.disk) ((Lw μ c).restrict F) := by
  obtain ⟨ι, _, v, S, dE, hF, hX⟩ := h
  rw [sum_cover (fun i => (S i).mE) dE hF, aemeasurable_sum_measure_iff]
  exact fun i => (S i).dk_law.measurable.aemeasurable.congr ((hX i).mono fun w hw => by
    show (S i).m ((S i).X w) = (X w).parent.disk; rw [hw]; rfl)

omit [IsFiniteMeasure ρ] in
/-- **From stations to laws.** -/
theorem Cvr.nd (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (h : Cvr pk μ c F X)
    (hs : Sim ρ (((Lw μ c).restrict F).map fun w => (X w).parent.disk)) : Nd ρ ((Lw μ c).restrict F) X := by
  have := S44.critLaw_prob
  obtain ⟨ι, _, v, S, dE, hF, hX⟩ := h
  have es := sum_cover (fun i => (S i).mE) dE hF
  set P := Lw μ c with hP
  let y0 : Cs := (S07.geometricMarks 0 0, emptyGeometry)
  let Y : RecursiveInput → Cs := fun w => if h : ∃ i, w ∈ (S i).E then (S h.choose).smpl w else y0
  have hd : ∀ i, ∀ᵐ w ∂P.restrict (S i).E, ∀ j, w ∈ (S j).E → j = i := fun i => ae_all_iff.2 fun j => by
    refine (ae_restrict_iff' (S i).mE).2 ?_
    by_cases hn : j = i
    · exact ae_of_all _ fun _ _ _ => hn
    · have h0 : P ((S j).E ∩ (S i).E) = 0 := dE hn
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw h1 h2 using absurd ⟨h2, h1⟩ hw
  have hY' : ∀ i, Y =ᵐ[P.restrict (S i).E] (S i).smpl := fun i => by
    filter_upwards [ae_restrict_mem (S i).mE, hd i] with w hw h1
    have h : ∃ i, w ∈ (S i).E := ⟨i, hw⟩
    show (if h : ∃ i, w ∈ (S i).E then (S h.choose).smpl w else y0) = _
    rw [dite_eq_left h, h1 _ h.choose_spec]
  have mY : AEMeasurable Y (P.restrict F) := by
    rw [es, aemeasurable_sum_measure_iff]
    exact fun i => ((S i).smpl_law I).measurable.aemeasurable.congr (hY' i).symm
  have hD : ∀ i, (fun w => (X w).parent.disk) =ᵐ[P.restrict (S i).E] fun w => (S i).m ((S i).X w) := fun i =>
    (hX i).mono fun w hw => by show (X w).parent.disk = _; rw [hw]; rfl
  have dl : ∀ i, MeasurePreserving (fun w => (S i).m ((S i).X w)) (P.restrict (S i).E) (S i).dk := fun i => (S i).dk_law
  have mD : AEMeasurable (fun w => (X w).parent.disk) (P.restrict F) := by
    rw [es, aemeasurable_sum_measure_iff]
    exact fun i => (dl i).measurable.aemeasurable.congr (hD i).symm
  have eD : (P.restrict F).map (fun w => (X w).parent.disk) = Measure.sum fun i => (S i).dk := by
    have mD' := mD
    rw [es] at mD' ⊢
    rw [Measure.map_sum mD']
    congr 1; funext i
    rw [Measure.map_congr (hD i), (dl i).map_eq]
  refine ⟨⟨(P.restrict F).map (fun w => (X w).parent.disk), Y, inferInstance, hs, mY, ?_, ?_⟩, ?_⟩
  · rw [eD, mkd_sum, Measure.prod_sum_left]
    have mY' := mY
    rw [es] at mY' ⊢
    rw [Measure.map_sum mY']
    congr 1; funext i
    rw [Measure.map_congr (hY' i), ((S i).smpl_law I).map_eq]
  · rw [es]
    refine Measure.ae_sum_iff.2 fun i => ?_
    filter_upwards [hX i, hY' i] with w a b
    rw [a, b]
  · rw [es]
    refine Measure.ae_sum_iff.2 fun i => ?_
    obtain ⟨ρ', _, h1, h2⟩ := (S i).near
    filter_upwards [hX i, (S i).tri_law.quasiMeasurePreserving.ae (near_gp0 I hc hL h1 h2 (S i).b)] with w a b
    rw [a]
    exact ⟨b.mat, b.cor⟩

/-! ## Two general facts -/

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {ν : Measure Ω} {ν' : Measure Ω'} {X : Ω → CriticalBranch}

omit [IsFiniteMeasure ρ] in
/-- The same on a larger space. -/
theorem Nd.pull (h : Nd ρ ν X) {g : Ω' → Ω} (hg : MeasurePreserving g ν' ν) : Nd ρ ν' fun ω => X (g ω) := by
  obtain ⟨m, Y, h1, h2, h3, h4, h5⟩ := h.out
  refine ⟨⟨m, Y ∘ g, h1, h2, AEMeasurable.comp_quasiMeasurePreserving h3 hg.quasiMeasurePreserving, ?_, hg.quasiMeasurePreserving.ae h5⟩, hg.quasiMeasurePreserving.ae h.reg⟩
  rw [← h4, ← hg.map_eq, AEMeasurable.map_map_of_aemeasurable (by rw [hg.map_eq]; exact h3) hg.measurable.aemeasurable]

/-- The branch itself is measurable, if the charts vanish outside of the disk. -/
theorem Nd.aem (h0 : P463.Outside) (I : Inp) (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Nd ρ ν X) : AEMeasurable X ν := by
  obtain ⟨m, Y, _, hs, mY, eY, hX⟩ := h.out
  have m1 : AEMeasurable (fun p => P463.clB (cutReadout 2 p)) (ν.map Y) := by rw [eY]; exact clB_ae I.map (mkd_marks (hs.near.ok hρ))
  refine (m1.comp_aemeasurable mY).congr (hX.mono fun ω h => ?_)
  show P463.clB (cutReadout 2 (Y ω)) = X ω
  rw [h]
  exact congrArg (fun e => (⟨(cutReadout 2 (Y ω)).parent, e⟩ : CriticalBranch)) (P463.clE_run h0 2 (Y ω).1 (Y ω).2)

end CriticalFK.P475
