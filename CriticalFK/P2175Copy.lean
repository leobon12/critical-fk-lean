import CriticalFK.P2175Mosaic
import CriticalFK.P1600Family

/-! P2175: a surface of either kind on an arbitrary sample space has a copy on the standard Borel space `P1641.Rec`, with the same perimeters,
the same joint law of embedded input and all profiles, and with the limits of the readings. No subsequence is needed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2175
open I01 hiding stageRead
open P557 P1641

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem input_aemeasurable (hx : Core x) : AEMeasurable (surfaceInput (rebuilt x)) (lawOf x) :=
  tree_measurable.aemeasurable.prodMk ⟨_,measurable_snd.fst.snd,(cons_ae hx).mono fun _ h => embedded_cons h⟩

theorem map_law {B : Type*} [MeasurableSpace B] (hx : Core x) {g : Rec → B} (hg : AEMeasurable g (lawOf x)) :
    (lawOf x).map g = x.primary.law.map (g ∘ record x) :=
  AEMeasurable.map_map_of_aemeasurable hg (record_aemeasurable hx)

theorem input_record (ω : Ω) : surfaceInput (rebuilt x) (record x ω) = surfaceInput x ω :=
  Prod.ext rfl (embedded_record ω)

theorem rebuilt_input (hx : Core x) :
    (rebuilt x).primary.law.map (surfaceInput (rebuilt x)) = x.primary.law.map (surfaceInput x) :=
  (map_law hx (input_aemeasurable hx)).trans (congrArg (fun f => x.primary.law.map f) (funext input_record))

theorem rebuilt_neutral (hx : Core x) : IsNeutralEmbedding (rebuilt x) := by
  obtain ⟨q,hq,h⟩ := hx.neutral
  have hE : AEMeasurable (embeddedPart (rebuilt x)) (lawOf x) := measurable_snd.comp_aemeasurable (input_aemeasurable hx)
  refine ⟨q,hq,?_⟩
  change (lawOf x).map _ = ((lawOf x).map _) ⊗ₘ _
  rw [map_law hx (neutralPast_rebuilt.aemeasurable.prodMk hE), map_law hx neutralPast_rebuilt.aemeasurable,
    show (fun e => (neutralPast (rebuilt x) e,embeddedPart (rebuilt x) e)) ∘ record x =
      fun ω => (neutralPast x ω,embeddedPart x ω) from funext fun ω => Prod.ext rfl (embedded_record ω)]
  exact h

theorem finite_law (hx : Core x) (j : ℕ) :
    (rebuilt x).primary.law.map ((rebuilt x).primary.finite j) = x.primary.law.map (x.primary.finite j) :=
  map_law hx (finite_measurable j).aemeasurable

theorem sphere_measurable : Measurable (rebuilt x).sphere := measurable_snd.fst.snd.fst.fst
theorem height_measurable : Measurable (rebuilt x).height := measurable_snd.fst.snd.fst.snd

/-- **The copy is a surface of the same kind.** -/
theorem rebuilt_surface (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) {κ : SurfaceKind} (hx : IsSurface κ x) :
    IsSurface κ (rebuilt x) := by
  have hc := core_of hx
  have h4 := rebuilt_spatial h9 hC hc
  have hcell : PrimaryCellComparison (rebuilt x).primary := by
    change ∀ᵐ e ∂lawOf x, _
    filter_upwards [cells_near hc, h4] with e h h' using ⟨h,h'.2.1⟩
  have hI := rebuilt_input hc
  cases κ with
  | free =>
    have hp : IsPrimaryExtraction (rebuilt x).primary := ⟨hc.scale,fun j => ⟨(hx.1.1.1.2.1 j).1,finite_measurable j,
      (finite_law hc j).trans (hx.1.1.1.2.1 j).2.2⟩,rebuilt_D7_1 hc,rebuilt_encoding hc,rebuilt_mesh hc,rebuilt_joint hc,hcell,
      rebuilt_labels hc,rebuilt_expl hc,rebuilt_fill hc,rebuilt_requests hc,rebuilt_cauchy hc⟩
    have hl : (rebuilt x).primary.law.map (fun e => ((rebuilt x).sphere e,(rebuilt x).height e)) =
        x.primary.law.map (fun ω => (x.sphere ω,x.height ω)) := map_law hc (sphere_measurable.prodMk height_measurable).aemeasurable
    exact ⟨⟨⟨hp,rebuilt_mosaics h9 hC hc⟩,sphere_measurable,height_measurable,hl ▸ hx.1.2.2.2.1,hl ▸ hx.1.2.2.2.2.1,h4⟩,
      copy_charts _ _,rebuilt_neutral hc,K15.explored_congr hI hx.2.2.2⟩
  | unit n =>
    obtain ⟨⟨a0,a1,a2,-⟩,-,-,-,h0,k1,k2,-,-,-,k3⟩ := hx
    have hp : IsUnitPrimaryExtraction n (rebuilt x).primary := ⟨a0,a1,fun j => ⟨finite_measurable j,
      (finite_law hc j).trans (a2 j).2⟩,rebuilt_D7_1 hc,rebuilt_encoding hc,rebuilt_mesh hc,rebuilt_joint hc,hcell,
      rebuilt_labels hc,rebuilt_expl hc,rebuilt_fill hc,rebuilt_requests hc,rebuilt_cauchy hc⟩
    have hl : (rebuilt x).primary.law.map (rebuilt x).sphere = x.primary.law.map x.sphere :=
      map_law hc sphere_measurable.aemeasurable
    have hh : ∀ᵐ e ∂lawOf x, (rebuilt x).height e = 0 :=
      ae_rebuilt' hc (measurableSet_setOfPred.1 (measurableSet_eq_fun height_measurable measurable_const)) h0
    exact ⟨hp,rebuilt_mosaics h9 hC hc,sphere_measurable,height_measurable,hh,hl ▸ k1,hl ▸ k2,h4,copy_charts _ _,rebuilt_neutral hc,
      hI ▸ k3⟩

/-! Readings and profiles. -/

theorem coordinate_record (ω : Ω) (j : ℕ) :
    primaryCoordinate (rebuilt x).primary (record x ω) j = primaryCoordinate x.primary ω j := by
  refine (coordinate_copy x.primary.scale (lawOf x) (record x ω) j).trans ?_
  exact homeo_pairOf _

theorem map_record (g : ReadChart) (ω : Ω) : surfaceMap g (rebuilt x) (record x ω) = surfaceMap g x ω := funext fun j => by
  unfold surfaceMap
  rw [coordinate_record]; rfl

theorem values_record (g : ReadChart) (T : CostUnits) (j : ℕ) (ω : Ω) :
    surfaceValues g (rebuilt x) T j (record x ω) = surfaceValues g x T j ω := by
  unfold surfaceValues
  rw [map_record]; rfl

theorem profiles_record (g : ReadChart) (T : CostUnits) (ω : Ω) :
    surfaceProfiles g (rebuilt x) T (record x ω) = surfaceProfiles g x T ω := by
  unfold surfaceProfiles
  rw [map_record]; rfl

theorem raw_measurable (j : ℕ) : Measurable (rawStage (rebuilt x) j) :=
  (finite_measurable j).prodMk (((copy_charts x.primary.scale (lawOf x) j).1.prodMk (copy_charts x.primary.scale (lawOf x) j).2).prodMk
    (sphere_measurable.prodMk height_measurable))

theorem values_measurable (g : ReadChart) {T : CostUnits} (hT : T.Positive) (j : ℕ) : Measurable (surfaceValues g (rebuilt x) T j) := by
  have h1 : Measurable (P1600.read g T j) := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun q =>
    measurable_pi_iff.2 fun k => (P1600.measurable_read g hT j a q k).1.prodMk (P1600.measurable_read g hT j a q k).2
  exact h1.comp (raw_measurable j)

/-- **The readings of the copy converge.** -/
theorem rebuilt_limits (hx : Core x) {T : CostUnits} (hT : T.Positive) (h : HasSurfaceLimits x T) : HasSurfaceLimits (rebuilt x) T := by
  intro g
  have hv := values_measurable (x := x) g hT
  have hp := P1600.profiles_measurable hv
  have hc (a q : ℕ) : Measurable fun e => surfaceProfiles g (rebuilt x) T e a q :=
    (measurable_pi_apply q).comp ((measurable_pi_apply a).comp hp)
  obtain ⟨-,-,h3,h4⟩ := h g
  refine ⟨hv,hp,fun hg => ?_,?_⟩
  · refine ae_rebuilt' hx (measurableSet_setOfPred.1 (measurableSet_exists_tendsto hv)) ((h3 hg).mono fun ω hω => ?_)
    simp only [values_record]
    exact hω
  · refine ae_rebuilt' hx (Measurable.forall fun a => Measurable.forall fun q => Measurable.and ?_ ?_) (h4.mono fun ω hω => ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (hc a q).fst.fst (hc a q).fst.snd)
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (hc a q).snd.fst (hc a q).snd.snd)
    · simp only [profiles_record]
      exact hω

/-- **Input and all profiles keep their joint law.** -/
theorem rebuilt_joint_law (hx : Core x) {T : CostUnits} (hT : T.Positive) :
    (rebuilt x).primary.law.map (fun e => (surfaceInput (rebuilt x) e,fun g => surfaceProfiles g (rebuilt x) T e)) =
      x.primary.law.map (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω)) := by
  have hp : Measurable fun e => fun g => surfaceProfiles g (rebuilt x) T e :=
    Measurable.of_eval fun g => P1600.profiles_measurable (values_measurable (x := x) g hT)
  refine (map_law hx ((input_aemeasurable hx).prodMk hp.aemeasurable)).trans (congrArg (fun f => x.primary.law.map f) (funext fun ω => ?_))
  exact Prod.ext (input_record ω) (funext fun g => profiles_record g T ω)

end CriticalFK.P2175
