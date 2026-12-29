import CriticalFK.P2175Cells
import CriticalFK.P1667
import CriticalFK.P1668
import CriticalFK.P1669
import CriticalFK.P1670
import CriticalFK.P1671
import CriticalFK.P1672
import CriticalFK.P1673

/-! P2175: moduli, requests, Cauchy clause and spatial comparison of the copy, for both kinds. The Borel sets are those of P1667 to P1673;
only the last step of each proof is done again with the common clauses `Core`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2175
open I01 P557 P1641

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem scale_ge (hx : Core x) : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j := hx.scale.eventually_ge_atTop 1

/-- P1667 and P1668. -/
theorem rebuilt_expl (hx : Core x) : ExplorationMesh (rebuilt x).primary := by
  have hP := scale_ge hx
  have h1 := ae_rebuilt' hx ((P1667.sweepB_measurable _).and (P1667.endB_measurable _))
    (hx.expl.mono fun ω h => ⟨P1667.sweepB_record hP h.1,P1667.endB_record hP h.2.1⟩)
  have h2 := ae_rebuilt' hx ((P1668.meshB_measurable _).and (P1668.balanceB_measurable _))
    (hx.expl.mono fun ω h => ⟨P1668.mesh_record hP h.2.2.1,P1668.balance_record h.2.2.2.1 h.2.2.2.2⟩)
  change ∀ᵐ e ∂lawOf x, _
  filter_upwards [h1, h2] with e a b
  exact ⟨P1667.sweep_copy a.1,P1667.end_copy a.2,P1668.mesh_copy b.1,P1668.ringBalance_copy hP b.2,P1668.sliceBalance_copy hP b.2⟩

/-- P1669. -/
theorem rebuilt_requests (hx : Core x) : PrimaryRequests (rebuilt x).primary := by
  have h : ∀ᵐ e ∂lawOf x, P1669.Coded x.primary.scale e := by
    refine ae_rebuilt' hx (P1669.coded_measurable _) ?_
    filter_upwards [hx.req] with ω hp a i hai hv
    obtain ⟨face,ε,ε',k,k',t,η,h3,h4,h5,h6,hev⟩ := hp a i hai hv
    obtain ⟨t',ht,ht'⟩ := P1651.exists_after h6
    obtain ⟨η',hη,hη'⟩ := exists_rat_btwn h5
    refine ⟨face,ε,ε',k,k',t',η',h3,h4,by exact_mod_cast hη,ht',eventually_atTop.1 ?_⟩
    filter_upwards [hev, scale_ge hx] with j hj h1
    refine (P1651.found_key _ _ _ _ _ _ _ _ _ _ _).2 ⟨fun e he =>
      (mul_le_mul_of_nonneg_right hη'.le (by linarith)).trans (hj.1 e he),?_⟩
    obtain ⟨s,e,c,b1,b2,b3,b4,b5,b6⟩ := hj.2
    exact ⟨s,e,c,b1,b2,b3,b4.trans (mul_le_mul_of_nonneg_right ht.le (P1651.time_nonneg h1)),b5,b6⟩
  change ∀ᵐ e ∂lawOf x, _
  filter_upwards [h] with e h a i hai hv
  obtain ⟨face,ε,ε',k,k',t,η,h3,h4,h5,h6,hev⟩ := h a i hai hv
  exact ⟨face,ε,ε',k,k',t,η,h3,h4,by exact_mod_cast h5,h6,
    (eventually_atTop.2 hev).mono fun j hj => (P1651.found_key _ _ _ _ _ _ _ _ _ _ _).1 hj⟩

/-- P1670. -/
theorem rebuilt_cauchy (hx : Core x) : PrimaryObservationCauchy (rebuilt x).primary := by
  intro h
  have key : ∀ᵐ e ∂lawOf x, ∀ᵐ m ∂mosaicMarkLaw, P1670.Clause x.primary.scale (lawOf x) h e m := by
    refine ae_rebuilt' hx (P1670.ae_clause_measurable _ _ h) ?_
    filter_upwards [hx.obs h] with ω hω
    filter_upwards [hω] with m hm hv i hi n
    obtain ⟨N,hN⟩ := hm hv i hi _ (Nat.one_div_pos_of_nat (n := n))
    refine ⟨N,fun j hj k hk => ?_⟩
    have h1 := hN j hj k hk
    have e1 (l : ℕ) : P1670.obs (copy x.primary.scale (lawOf x)).primary h i l (record x ω) m = P1670.obs x.primary h i l ω m :=
      P1670.obs_record x h i l ω m
    rw [e1, e1]
    refine ⟨nearB_of h1.1,nearB_of fun w hw => ?_⟩
    obtain ⟨z,hz,hd⟩ := h1.2 w hw
    exact ⟨z,hz,by rwa [dist_comm]⟩
  change ∀ᵐ e ∂lawOf x, _
  filter_upwards [key] with e he
  filter_upwards [he] with m hm hv i hi ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := hm hv i hi n
  refine ⟨N,fun j hj k hk => ⟨near_of hn (hN j hj k hk).1,fun w hw => ?_⟩⟩
  obtain ⟨z,hz,hd⟩ := near_of hn (hN j hj k hk).2 w hw
  exact ⟨z,hz,by rwa [dist_comm]⟩

/-! The spatial comparison. -/

theorem sphere_ae (hx : Core x) {p : S09.SphereMarked → Prop} (h : ∀ᵐ y ∂S09.sphereMarkedLaw, p y) :
    ∀ᵐ ω ∂x.primary.law, p (x.sphere ω) := ae_of_ae_map hx.sphere.aemeasurable (hx.sphere_ac.ae_le h)

theorem sphere_ae_copy (hx : Core x) {p : S09.SphereMarked → Prop} (h : ∀ᵐ y ∂S09.sphereMarkedLaw, p y) :
    ∀ᵐ e ∂lawOf x, p e.2.1.2.1.1 := by
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ e ∂lawOf x, e.2.1.2.1.1 ∉ N := ae_rebuilt hx
    (.of_measurableSet (P1673.sphere_measurable hNm).compl) (sphere_ae hx (measure_eq_zero_iff_ae_notMem.1 hN0))
  exact h1.mono fun y hy => by_contra fun hc => hy (hN hc)

/-- P1672. -/
theorem rebuilt_loops (h9 : CriticalFK.S08.P5_9) (hx : Core x) : ∀ᵐ e ∂lawOf x, P1672.Cmp e := by
  obtain ⟨⟨L,hL,h1,-⟩,-⟩ := P189.IntrinsicLengthCorrect_of h9 P192.intrinsic_version_closed
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hg (e : Rec) (he : P1672.sph e ∉ N) : P1672.Cmp e ↔ P1672.Good L e := P1672.cmp_iff (by by_contra hc; exact he (hN hc))
  have h0 : ∀ᵐ y ∂S09.sphereSamplingLaw, y ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have h2 : ∀ᵐ ω ∂x.primary.law, P1672.sph (record x ω) ∉ N := sphere_ae hx (p := fun y => y.1 ∉ N) (P192.marked_of_sample h0)
  have h3 : ∀ᵐ e ∂lawOf x, P1672.sph e ∉ N := ae_rebuilt hx (.of_measurableSet (P1672.sph_measurable hNm).compl) h2
  have h4 : ∀ᵐ e ∂lawOf x, P1672.Good L e := by
    refine ae_rebuilt hx (P1672.good_umeasurable hL) ?_
    filter_upwards [h2, hx.spatial] with ω a b using (hg _ a).1 (P1672.cmp_record b)
  filter_upwards [h3, h4] with e a b using (hg e a).2 b

/-- P1671, P1672, P1673 together. -/
theorem rebuilt_spatial (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) (hx : Core x) :
    ∀ᵐ e ∂lawOf x, (rebuilt x).SpatialComparison e := by
  obtain ⟨⟨L,hL,-,hl⟩,-⟩ := P189.IntrinsicLengthCorrect_of h9 P192.intrinsic_version_closed
  have hr : ∀ᵐ y ∂S09.sphereMarkedLaw, P191.RegularLoop y := by
    filter_upwards [P191.regular_ae h9 hC, P192.marked_is_loop] with y h ⟨i,hi⟩ using h i hi
  have key : ∀ᵐ e ∂lawOf x, P1673.Clause L e := by
    refine ae_rebuilt' hx (P1673.clause_measurable hL) ?_
    filter_upwards [hx.spatial, sphere_ae hx hr, sphere_ae hx hl] with ω a b c using P1673.clause_record a b c
  have h5 : ∀ᵐ e ∂lawOf x, P1671.Good x.primary.scale e :=
    ae_rebuilt' hx (P1671.good_measurable _) (hx.spatial.mono fun _ h => P1671.good_record h)
  filter_upwards [key, sphere_ae_copy hx hl, h5, rebuilt_loops h9 hx] with e ⟨h1,h2,h3,h4⟩ h5 ⟨a1,a2,a3,a4,a5⟩ b
  have c1 : (∀ j, Function.Injective (P1673.tour (e.1 j)) ∧ Set.range (P1673.tour (e.1 j)) = (rebuilt x).primary.placement e j ''
      ST1.interfaceTrace (ST1.representative ((rebuilt x).primary.finite j e).2.1.1.1).1.val
        (ST1.representative ((rebuilt x).primary.finite j e).2.1.1.1).2 (markedLoop ((rebuilt x).primary.finite j e)).loop) :=
    fun j => ⟨P1673.tour_injective _,P1673.tour_range _⟩
  have c3 : ∀ side : Bool, Tendsto (fun j => (S09.placedArea ((rebuilt x).finiteMarked j e).1 ((rebuilt x).primary.placement e j)
      (S08.sideDomain (ST3.loopOf (P1673.tour (e.1 j))) side)).toReal) atTop
      (𝓝 (((((rebuilt x).sphere e).1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain ((rebuilt x).sphere e).2.1 side)).toReal)) :=
    fun side => (h2 side).congr fun j => P1673.sideMass_eq side (e.1 j)
  have c5 : Tendsto (fun j => (S09.markedDegree ((rebuilt x).finiteMarked j e) : ℝ) / S03.B ((rebuilt x).finiteMarked j e).1.1) atTop
      (𝓝 (S09.intrinsicLength ((rebuilt x).sphere e).1.1.1 ((rebuilt x).sphere e).2.1)) := by
    change Tendsto _ atTop (𝓝 (S09.intrinsicLength e.2.1.2.1.1.1.1.1 e.2.1.2.1.1.2.1))
    rw [h5]
    exact h4
  exact ⟨a1,a2,a3,b,a4,⟨fun j => P1673.tour (e.1 j),c1,h1⟩,
    ⟨_,fun j => P1673.tour (e.1 j),a1,a2,a3,b,c1,h1,c3,a4,h3,c5⟩,a5⟩

end CriticalFK.P2175
