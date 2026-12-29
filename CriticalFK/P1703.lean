import CriticalFK.P1703Tail
import CriticalFK.P1703Free
import CriticalFK.P1637Plan

/-! P1703: `P1637.Gap6` (`ChartsChosen`). The sample space, the maps, the limit and E stay; only the placements are new. They are a
measurable function of the reading (tree, maps, E without marks), selected from the analytic set of `P1703Set`; a placement which is
not positive is replaced by the uniformization (`P1703Tail`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1703
open I01 P557 P1637 P1641

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {L : ST2.State × ST3.Loop → ℝ} {ω : Ω}

def readOf (x : RawSurfaceData Ω) (ω : Ω) : Reading := (mapsRead x ω,erase (embeddedPart x ω))

/-- The charts of x at a sample. -/
def chartsOf (x : RawSurfaceData Ω) (ω : Ω) : ChartSeq := fun j => pairOf (primaryCoordinate x.primary ω j)

/-- The clause of `PrimaryObservationCauchy` at one sample. -/
def CauchyAt (p : PrimaryData Ω) (ω : Ω) : Prop := ∀ h, ∀ᵐ m ∂mosaicMarkLaw,
  (∀ᶠ j in atTop, P1653.AllValid (p.scale j) h (p.finite j ω) m) → ∀ i < (mosaicRequests h).length, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ j ≥ N, ∀ k ≥ N, (∀ z ∈ P1670.obs p h i j ω m, ∃ w ∈ P1670.obs p h i k ω m, dist z w < ε) ∧
      ∀ w ∈ P1670.obs p h i k ω m, ∃ z ∈ P1670.obs p h i j ω m, dist z w < ε

theorem cauchy_iff {p : PrimaryData Ω} : PrimaryObservationCauchy p ↔ ∀ᵐ ω ∂p.law, CauchyAt p ω :=
  ae_all_iff.symm

/-- The length is read by L at the sphere of the sample. -/
def Reads (L : ST2.State × ST3.Loop → ℝ) (x : RawSurfaceData Ω) (ω : Ω) : Prop := ∀ i : ST3.Occurrence (x.sphere ω).1.1.2,
  S09.intrinsicLength (x.sphere ω).1.1.1 (ST3.occurrenceLoop i) = L ((x.sphere ω).1.1.1,ST3.occurrenceLoop i)

/-- **The old charts satisfy the conditions.** -/
theorem fit_old (hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j)
    (hc : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε)
    (h1 : SweepMesh x.primary ω) (h2 : EndMesh x.primary ω) (h3 : RingMesh x.primary ω) (h4 : CauchyAt x.primary ω)
    (hs : BareSpatial x ω) (hL : Reads L x ω) : Fit x.primary.scale L (recOf (readOf x ω,chartsOf x ω)) := by
  have hp (j : ℕ) : place ((recOf (readOf x ω,chartsOf x ω)).1 j) = x.primary.placement ω j := place_stageOf x j ω
  have hq : (fun j => place ((recOf (readOf x ω,chartsOf x ω)).1 j)) = x.primary.placement ω := funext hp
  obtain ⟨η,b1,b2,b3⟩ := hs.central
  have he (j : ℕ) : ST3.loopOf (P1673.tour (stageOf x j ω)) = ST3.loopOf (η j) := by
    refine P192.loopOf_eq_of_range (P1673.tour_injective _) (b1 j).1 ?_
    rw [P1673.tour_range, place_stageOf, (b1 j).2]
    rfl
  refine ⟨⟨?_,fun a n => ?_,P1667.sweepB_record hP h1,P1667.endB_record hP h2,P1668.mesh_record hP h3,fun h => ?_,?_,?_,?_,
    fun side => ?_⟩,(P1672.cmp_iff (e := recOf (readOf x ω,chartsOf x ω)) hL).1 ?_⟩
  · filter_upwards [hs.positive] with j hj
    rw [hp]; exact hj
  · filter_upwards [hc a _ (Nat.one_div_pos_of_nat (n := n))] with j hj
    have e : finitePrimaryCell (copy x.primary.scale 0).primary (recOf (readOf x ω,chartsOf x ω)) j a =
        finitePrimaryCell x.primary ω j a := by
      rw [finiteCell_cellAt, finiteCell_cellAt]
      change place (stageOf x j ω) '' _ = _
      rw [place_stageOf]; rfl
    rw [e]
    exact nearB_of hj
  · filter_upwards [h4 h] with m hm hv i hi n
    obtain ⟨N,hN⟩ := hm hv i hi _ (Nat.one_div_pos_of_nat (n := n))
    refine ⟨N,fun j hj k hk => ?_⟩
    obtain ⟨a1,a2⟩ := hN j hj k hk
    have e1 (l : ℕ) : P1670.obs (copy x.primary.scale 0).primary h i l (recOf (readOf x ω,chartsOf x ω)) m =
        P1670.obs x.primary h i l ω m := by
      change (((finiteMosaicPieces (x.primary.finite l ω) (x.primary.scale l) h m)[i]?).map
        (fun q => place (stageOf x l ω) '' q.cell)).getD ∅ = _
      rw [place_stageOf]; rfl
    rw [e1, e1]
    refine ⟨nearB_of a1,nearB_of fun w hw => ?_⟩
    obtain ⟨z,hz,hd⟩ := a2 w hw
    exact ⟨z,hz,by rwa [dist_comm]⟩
  · refine (P1671.mesh_iff _).1 ?_
    rw [hq]; exact hs.mesh
  · refine (P1671.weak_iff _ _).1 ?_
    simp only [hp]; exact hs.area
  · exact b2.congr fun j => by rw [← he]; rfl
  · refine (b3 side).congr fun j => ?_
    rw [← he]
    refine Eq.trans ?_ (P1673.sideMass_eq side (stageOf x j ω)).symm
    rw [place_stageOf]; rfl
  · unfold P1672.Cmp
    rw [hq]; exact hs.loops

/-! The new extraction. -/

/-- x with the placements which belong to the charts c. -/
def withCharts (x : RawSurfaceData Ω) (c : Ω → ChartSeq) : RawSurfaceData Ω where
  primary := { x.primary with placement := fun ω j => place (x.primary.finite j ω,c ω j) }
  sphere := x.sphere
  height := x.height

variable {c : Ω → ChartSeq}

theorem coordinate_new (ω : Ω) (j : ℕ) : primaryCoordinate (withCharts x c).primary ω j = homeo (c ω j) := by
  ext w
  rw [P539.coordinate_eq]
  refine (P539.unif_eq (x.primary.finite j ω) _).symm.trans ?_
  change P539.unif (x.primary.finite j ω) ((P539.unif (x.primary.finite j ω)).symm (homeo (c ω j) w)) = _
  exact Homeomorph.apply_symm_apply _ _

theorem new_cells (h : Tests x.primary.scale (recOf (readOf x ω,c ω))) (a : S12.Address) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell (withCharts x c).primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [h.cells a n] with j hj
  have e : finitePrimaryCell (copy x.primary.scale 0).primary (recOf (readOf x ω,c ω)) j a =
      finitePrimaryCell (withCharts x c).primary ω j a := by
    rw [finiteCell_cellAt, finiteCell_cellAt]; rfl
  rw [e] at hj
  exact near_of hn hj

theorem new_cauchy (h : Tests x.primary.scale (recOf (readOf x ω,c ω))) : CauchyAt (withCharts x c).primary ω := by
  intro q
  filter_upwards [h.cauchy q] with m hm hv i hi ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := hm hv i hi n
  refine ⟨N,fun j hj k hk => ⟨near_of hn (hN j hj k hk).1,fun w hw => ?_⟩⟩
  obtain ⟨z,hz,hd⟩ := near_of hn (hN j hj k hk).2 w hw
  exact ⟨z,hz,by rwa [dist_comm]⟩

theorem new_spatial (h : Fit x.primary.scale L (recOf (readOf x ω,c ω))) (hs : BareSpatial x ω) (hL : Reads L x ω) :
    BareSpatial (withCharts x c) ω where
  positive := h.1.positive
  mesh := (P1671.mesh_iff (recOf (readOf x ω,c ω)).1).2 h.1.mesh
  area := (P1671.weak_iff (recOf (readOf x ω,c ω)).1 _).2 h.1.area
  loops := (P1672.cmp_iff (e := recOf (readOf x ω,c ω)) hL).2 h.2
  central := ⟨fun j => P1673.tour ((recOf (readOf x ω,c ω)).1 j),fun _ => ⟨P1673.tour_injective _,P1673.tour_range _⟩,h.1.loop,
    fun side => (h.1.sides side).congr fun _ => P1673.sideMass_eq side _⟩
  filling := hs.filling
  degree := hs.degree
  unit := hs.unit

theorem new_joint (h : S12.L7_2_joint_repaired (primaryExperiment x.primary)) :
    S12.L7_2_joint_repaired (primaryExperiment (withCharts x c).primary) := by
  obtain ⟨⟨a,b,c',d,e⟩,f,g,i,k⟩ := h
  have hr : ∀ n, (primaryExperiment (withCharts x c).primary).finiteRead n = (primaryExperiment x.primary).finiteRead n := fun n => by
    funext ω q
    simp only [primaryExperiment, primaryFiniteRead, withCharts]
    cases finiteCaller (x.primary.finite n ω) ((Encodable.decode (Nat.unpair q).1).getD []) <;> rfl
  refine ⟨⟨a,b,c',d,fun n φ hφ hb => ?_⟩,fun n => ?_,g,i,k⟩
  · simp only [hr]; exact e n φ hφ hb
  · rw [hr]; exact f n

theorem new_sweep (h : Tests x.primary.scale (recOf (readOf x ω,c ω))) : SweepMesh (withCharts x c).primary ω := by
  have h1 := P1667.sweep_copy (x := x) h.sweep
  intro a ε hε
  exact h1 a ε hε

theorem new_end (h : Tests x.primary.scale (recOf (readOf x ω,c ω))) : EndMesh (withCharts x c).primary ω := by
  have h1 := P1667.end_copy (x := x) h.ends
  intro a ε hε v hv
  exact h1 a ε hε v hv

theorem new_ring (h : Tests x.primary.scale (recOf (readOf x ω,c ω))) : RingMesh (withCharts x c).primary ω := by
  have h1 := P1668.mesh_copy (x := x) h.rings
  intro ε hε
  exact h1 ε hε

theorem new_balance (h : RingBalance x.primary ω ∧ SliceBalance x.primary ω) :
    RingBalance (withCharts x c).primary ω ∧ SliceBalance (withCharts x c).primary ω := by
  obtain ⟨h1,h2⟩ := h
  exact ⟨fun a ε hε => h1 a ε hε,fun ε hε => h2 ε hε⟩

instance charts_nonempty : Nonempty ChartSeq := ⟨fun _ => pairOf (Homeomorph.refl _)⟩

/-- **`P1637.Gap6`**: the placements may be chosen as random variables, all of them positive. -/
theorem Gap6_of (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1637.Gap6 := by
  intro Ω _ _ x hx
  obtain ⟨⟨L,hL,hL1,-⟩,-⟩ := P189.IntrinsicLengthCorrect_of h9 P192.intrinsic_version_closed
  have hpr := bare_prob hx
  have hreads : ∀ᵐ ω ∂x.primary.law, Reads L x ω := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := S09.sphereMarkedLaw.restrict {z | z.2.2 = false})
      (ν := gaussianReal 0 1)).ae (ae_restrict_of_ae (P192.marked_of_sample hL1))
    exact ae_of_ae_map (hx.sphere.prodMk hx.height).aemeasurable (hx.small.ae_le h1)
  have hE := embedded_ae hx
  have hr : AEMeasurable (readOf x) x.primary.law :=
    (maps_measurable hx).aemeasurable.prodMk (erase_measurable.comp_aemeasurable hE)
  obtain ⟨G,hG,hsel⟩ : ∃ G : Reading → ChartSeq, Measurable G ∧ ∀ᵐ q ∂x.primary.law.map (hr.mk _),
      (∃ y, Fit x.primary.scale L (recOf (q,y))) → Fit x.primary.scale L (recOf (q,G q)) := by
    let _ := upgradeStandardBorel Reading
    let _ := upgradeStandardBorel ChartSeq
    exact IGBlueprint.Lib.N29_12Fin.exists_selection (fit_ana x.primary.scale hL _ inferInstance inferInstance) _
  -- the new charts, as a function of the reading
  let K : Reading → ChartSeq := fun q => fixSeq (q,G q)
  have hK : Measurable K := fixSeq_measurable.comp (measurable_id.prodMk hG)
  let c : Ω → ChartSeq := fun ω => K (hr.mk _ ω)
  have hc : Measurable c := hK.comp hr.measurable_mk
  have hcr : ∀ᵐ ω ∂x.primary.law, c ω = K (readOf x ω) := hr.ae_eq_mk.mono fun ω h => congrArg K h.symm
  have hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j := hx.primary.1.eventually_ge_atTop 1
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩ := hx.primary
  have hfit : ∀ᵐ ω ∂x.primary.law, Fit x.primary.scale L (recOf (readOf x ω,c ω)) := by
    filter_upwards [ae_of_ae_map hr.measurable_mk.aemeasurable hsel, hr.ae_eq_mk, hcr, p7, p9, cauchy_iff.1 p12, hx.spatial, hreads]
      with ω a1 a2 a3 a4 a5 a6 a7 a8
    rw [← a2] at a1
    rw [a3]
    exact fit_fix (z := (readOf x ω,G (readOf x ω))) (a1 ⟨_,fit_old hP a4.1 a5.1 a5.2.1 a5.2.2.1 a6 a7 a8⟩)
  have hprim : IsPrimaryExtraction (withCharts x c).primary := by
    refine ⟨p1,p2,p3,p4,p5,new_joint p6,?_,p8,?_,p10,p11,cauchy_iff.2 (hfit.mono fun ω h => new_cauchy h.1)⟩
    · filter_upwards [hfit] with ω h
      exact ⟨new_cells h.1,(P1671.mesh_iff (recOf (readOf x ω,c ω)).1).2 h.1.mesh⟩
    · filter_upwards [hfit, p9] with ω h h'
      exact ⟨new_sweep h.1,new_end h.1,new_ring h.1,new_balance h'.2.2.2⟩
  have hpair : Measurable fun q : Reading => fun j => pairOf (homeo (K q j)) :=
    measurable_pi_iff.2 fun j => pairOf_homeo_measurable.comp ((measurable_pi_apply j).comp hK)
  refine ⟨Ω,inferInstance,inferInstance,withCharts x c,⟨rfl,rfl⟩,⟨⟨hprim,hx.past,hx.sources,hx.sphere,hx.height,hx.small,hx.large,
    hx.neutral,hx.explored,hx.marks,?_⟩,fun j => ?_,?_,?_⟩⟩
  · filter_upwards [hfit, hx.spatial, hreads] with ω a1 a2 a3 using new_spatial a1 a2 a3
  · have h := pairOf_homeo_measurable.comp ((measurable_pi_apply j).comp hc)
    simp only [coordinate_new]
    exact ⟨h.fst,h.snd⟩
  · filter_upwards [hcr] with ω h j
    have h1 := fit_positive (readOf x ω,G (readOf x ω)) j
    change S09.PositivePlacement (P1671.sampleOf (x.primary.finite j ω,c ω j)) (place (x.primary.finite j ω,c ω j))
    rw [h]; exact h1
  · let Ψ : Reading → S12.PrimaryInput × (ℕ → PalmSample × P1599.MapPair) := fun q =>
      (q.1.1,fun j => (q.1.2 j,pairOf (homeo (K q j))))
    have hΨ : Measurable Ψ := measurable_fst.fst.prodMk (measurable_pi_iff.2 fun j =>
      ((measurable_pi_apply j).comp measurable_fst.snd).prodMk ((measurable_pi_apply j).comp hpair))
    refine freeMarks_congr ?_ (Eventually.of_forall fun _ => rfl)
      (free_push (maps_measurable hx).aemeasurable hE hx.marks hΨ)
    filter_upwards [hcr] with ω h
    refine Prod.ext rfl (funext fun j => Prod.ext rfl ?_)
    change pairOf (homeo (K (readOf x ω) j)) = pairOf (primaryCoordinate (withCharts x c).primary ω j)
    rw [coordinate_new, h]

end CriticalFK.P1703
#print axioms CriticalFK.P1703.Gap6_of
