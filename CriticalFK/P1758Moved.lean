import CriticalFK.P1758Gaps
import CriticalFK.P1761Loops
import CriticalFK.P1066Final
import CriticalFK.P801Last
import CriticalFK.P1602Fields
import CriticalFK.P1604Ring
import CriticalFK.P705Walls

/-! P1758: the walls of the auxiliary field commute with similarities of the plane (fact D). The preliminary coupling and its
image have the same loops given the field, by the comparison of P1018, P1064, P1065, P1066. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open S10 P801 P208 P1018 P1065 P1761

/-- Earlier statements on the critical map, used for the comparison. -/
structure MapInputs : Prop where
  chart : CriticalFK.S44.Q13_chart
  fresh : CriticalFK.S44.Q13_fresh
  transport : CriticalFK.S44.Q13_transport
  map : CriticalFK.S44.CritMap_exists
  trunk : CriticalFK.S44.Q13_trunk
  loops : CriticalFK.S44.Q13_loops
  dense : CriticalFK.S44.Q13_dense

theorem exists_coupling (H : WallInputs) (M : MapInputs) : ∃ Q : ProbabilityMeasure WallSample,
    P203.SphereGeometry false (Q : Measure WallSample) ∧ P203.LocalDiskLimit false (Q : Measure WallSample) ∧
      PreliminaryCoupling false (Q : Measure WallSample) := by
  have hF := H.signs
  have hj := P1012.Gap1_of hF
  have hb := P1019.Gap3_of H.two hF hj P802.Extremal_of
  have hx := P1020.Gap5_of hF hj P802.Extremal_of hb
  have hd := P1022.Gap7_of hF hj hb P803.Coalesce_of
  have hM := WholePlaneMobius_of hF H.two M.chart M.fresh M.transport M.map M.trunk M.loops M.dense
  obtain ⟨ν, -, -, hQ⟩ := P1023.Gap8_of hF hd
  obtain ⟨Q, hg, hl, -⟩ := hQ false
  have h9 := P1024.Gap9_of H.two M.chart M.fresh M.transport M.map M.trunk M.loops M.dense
  exact ⟨⟨Q,hg.probability⟩, hg, hl,
    preliminary43_of_palm hg (h9 hF hM H.disk H.thin hj hb hx P1021.Gap6_of hd false Q hg hl)⟩

/-- For an affine map the two systems of the pair have the same loops. -/
theorem pair_sameLoops (H : WallInputs) (M : MapInputs) {Q : ProbabilityMeasure WallSample}
    (hg : P203.SphereGeometry false (Q : Measure WallSample)) (hl : P203.LocalDiskLimit false (Q : Measure WallSample))
    (a b : ℂ) (ha : a ≠ 0) : ∀ᵐ x ∂pairLaw Q (.affine a b ha), SameLoops x.2.1 x.2.2 := by
  have hF := H.signs
  have hj := P1012.Gap1_of hF
  have hb := P1019.Gap3_of H.two hF hj P802.Extremal_of
  have hx := P1020.Gap5_of hF hj P802.Extremal_of hb
  have hd := P1022.Gap7_of hF hj hb P803.Coalesce_of
  have hm := P1063.Gap1_of Q hg (.affine a b ha)
  have hr := P1064.Gap2_of M.chart M.fresh M.transport M.map M.trunk M.loops M.dense hF hj hb hd Q hg hl (.affine a b ha)
  have hc := P1065.Gap3_of hF hj hb hx hd Q hg hl (.affine a b ha)
  filter_upwards [hm.2.2.2, hr, hc, P1066.smallCells_of_certificates hm hr hc] with x hv hr hc hs
  obtain ⟨h, k, hh, hk, ea, eb, hroot, kroot⟩ := hr
  obtain ⟨j, hj⟩ := chart_aligned_of_lifts hh hk
  obtain ⟨c1, c2⟩ := hc h k j hh hk hj hroot kroot
  exact P1120.rerootingOneRoot false pole h k x.2.1 x.2.2 j hv.1 hv.2 ea eb hroot kroot c1 c2 hs

theorem sameLoops_map (f : ST3.Sphere ≃ₜ ST3.Sphere) {S T : WallSystem} (h : SameLoops S T) :
    SameLoops (mapSystem f S) (mapSystem f T) := by
  constructor
  · rintro W ⟨n, hn⟩
    obtain ⟨V, hV, rfl⟩ := (P1063.mapSystem_eq_some f).1 hn
    obtain ⟨U, ⟨m, hm⟩, e⟩ := h.1 V ⟨n,hV⟩
    exact ⟨mapWall f U, ⟨m,(P1063.mapSystem_eq_some f).2 ⟨U,hm,rfl⟩⟩, congrArg (ST3.Loop.map f) e⟩
  · rintro W ⟨n, hn⟩
    obtain ⟨V, hV, rfl⟩ := (P1063.mapSystem_eq_some f).1 hn
    obtain ⟨U, ⟨m, hm⟩, e⟩ := h.2 V ⟨n,hV⟩
    exact ⟨mapWall f U, ⟨m,(P1063.mapSystem_eq_some f).2 ⟨U,hm,rfl⟩⟩, congrArg (ST3.Loop.map f) e⟩

/-- The walls of the moved field have the moved loops. -/
theorem walls_transport (H : WallInputs) (M : MapInputs) (a b : ℂ) (ha : a ≠ 0) : ∀ᵐ J ∂auxiliaryLaw,
    SameLoops (mapSystem (P38.affineSphere a b ha) (walls false J)) (walls false (full (chartTransport (.affine a b ha) J))) := by
  obtain ⟨Q, hg, hl, hQ⟩ := exists_coupling H M
  let g : Generator := .affine a b ha
  have i1 : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  have i2 := P206.auxiliary_standardBorel
  have i3 := chartField_standardBorel
  have n1 : Nonempty WallSystem := ⟨fun _ => none⟩
  have n2 : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
  have n3 : Nonempty ChartField := ⟨Quot.mk _ 0⟩
  have hw := coupled_loops H hQ
  have ml : Measurable fun x : WallSample => (chartPart x.1,x.2) :=
    (P1063.measurable_chartPart.comp measurable_fst).prodMk measurable_snd
  have mr : Measurable fun x : WallSample => (chartTransport g x.1,mapSystem g.homeo x.2) :=
    ((P1063.measurable_chartTransport g).comp measurable_fst).prodMk ((P1063.measurable_mapSystem g.homeo).comp measurable_snd)
  have pl : IsProbabilityMeasure (leftLaw Q) := (Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance
  have pr : IsProbabilityMeasure (rightLaw Q g) := (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 inferInstance
  have hf : ∀ᵐ x ∂(Q : Measure WallSample), full (chartPart x.1) = x.1 := by
    have h := full_chartPart
    rw [← hg.field] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have h1 : ∀ᵐ y ∂leftLaw Q, SameLoops y.2 (walls false (full y.1)) := by
    refine P202.ae_map_of ml ?_
    filter_upwards [hw, hf] with x k1 k2
    simpa only [k2] using k1
  have hlf : (leftLaw Q).fst = chartLaw := by
    rw [Measure.fst, leftLaw, Measure.map_map measurable_fst ml, chartLaw, ← hg.field,
      Measure.map_map P1063.measurable_chartPart measurable_fst]; rfl
  have hrf : (rightLaw Q g).fst = chartLaw := by
    rw [Measure.fst, rightLaw, Measure.map_map measurable_fst mr, ← P1063.map_chartTransport g, ← hg.field,
      Measure.map_map (P1063.measurable_chartTransport g) measurable_fst]; rfl
  have pc : IsProbabilityMeasure chartLaw := by rw [← hlf]; infer_instance
  obtain ⟨e1, e2⟩ := P1063.condProduct_marginals hlf hrf
  have e1' : (pairLaw Q g).map (fun x => (x.1,x.2.1)) = leftLaw Q := e1
  have e2' : (pairLaw Q g).map (fun x => (x.1,x.2.2)) = rightLaw Q g := e2
  have pp : IsProbabilityMeasure (pairLaw Q g) := (P1063.Gap1_of Q hg g).1
  have h2 : ∀ᵐ y ∂rightLaw Q g, SameLoops y.2 (walls false (full y.1)) := by
    rw [← e2']
    refine P202.ae_map_of (by fun_prop) ?_
    rw [← e1'] at h1
    filter_upwards [pair_sameLoops H M hg hl a b ha, ae_of_ae_map (by fun_prop : Measurable fun x : PairSample => (x.1,x.2.1)).aemeasurable h1]
      with x k1 k2
    exact sameLoops_trans (sameLoops_symm k1) k2
  have h3 := ae_of_ae_map mr.aemeasurable h2
  have h4 : ∀ᵐ x ∂(Q : Measure WallSample), SameLoops (mapSystem (P38.affineSphere a b ha) (walls false x.1))
      (walls false (full (chartTransport g x.1))) := by
    filter_upwards [h3, hw] with x k1 k2
    exact sameLoops_trans (sameLoops_map _ (sameLoops_symm k2)) k1
  rw [← hg.field]
  exact P202.ae_map_of measurable_fst h4

theorem affine_back {z : ℂ} {r : ℝ} (hr : 0 < r) (h1 : ((r:ℂ)⁻¹) ≠ 0) :
    P38.affineSphere (r:ℂ)⁻¹ (-((r:ℂ)⁻¹ * z)) h1 = (similar z r hr).symm := by
  have h0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine Homeomorph.ext fun w => ?_
  rw [Homeomorph.eq_symm_apply]
  cases w with
  | none => rfl
  | some w =>
    change OnePoint.some ((r:ℂ) * ((r:ℂ)⁻¹ * w + -((r:ℂ)⁻¹ * z)) + z) = OnePoint.some w
    congr 1
    field_simp
    ring

/-- **(D)** -/
theorem movedWalls_of (H : WallInputs) (M : MapInputs) : MovedWalls := by
  intro z r hr
  have h0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : ((r:ℂ)⁻¹) ≠ 0 := inv_ne_zero h0
  obtain ⟨m1, m2⟩ := P705.affine_field z h0
  have hf := full_chartPart
  rw [← m2] at hf
  filter_upwards [walls_transport H M (r:ℂ)⁻¹ (-((r:ℂ)⁻¹ * z)) h1, ae_of_ae_map m1.aemeasurable hf] with J k1 k2
  rw [affine_back hr h1] at k1
  have e : chartTransport (.affine (r:ℂ)⁻¹ (-((r:ℂ)⁻¹ * z)) h1) J =
      chartPart (scalarPullback ⊤ ⊤ (fun w => z + (r:ℂ) * w) (localField ⊤ J)) := by
    have hc : MoT.Conf (fun w => z + (r:ℂ) * w) ⊤ ⊤ := P519.zoom_conf ⊤ _ hr
    have hi : MoT.Conf (fun w : ℂ => w) deletedPlane ⊤ := ⟨differentiableOn_id, fun _ _ _ _ h => h, fun _ _ => trivial⟩
    have hd : (points deletedPlane).Nonempty := ⟨1, by rw [Lib.N35_1.points_deletedPlane]; simp⟩
    have e1 : ∀ K : AuxiliaryField, chartPart K = scalarPullback ⊤ deletedPlane (fun w => w) K := fun K => by
      have e2 : MoT.S03F1.comp ⊤ (fun w : ℂ => w) K.rep = K.rep := P1604.comp_self (fun _ => rfl) _
      have e3 : restrictField deletedPlane K.rep = MoT.S03F1.comp deletedPlane (fun w : ℂ => w) K.rep := by
        conv_lhs => rw [← e2]
        exact P53.rest_comp (U := ⊤) (V := ⊤) ⟨differentiableOn_id, fun _ _ _ _ h => h, fun _ _ => trivial⟩ le_top _
      conv_rhs => rw [← Lib.N21_2Fin.reduce_rep commonPeriod_pos K, P348.pull_red hd hi]
      exact congrArg (reduceField commonPeriod) e3
    rw [e1, P1602.pull_comp (V := ⊤) ⟨(0:ℂ), trivial⟩ hd hc hi, P1602.local_top]
    change J.inChart deletedPlane _ _ = J.inChart deletedPlane _ _
    congr 1
    funext w
    simp only [Generator.backCoord, Function.comp]
    field_simp
    ring
  rwa [e, k2] at k1

end CriticalFK.P1758
