import CriticalFK.P1758Moved
import CriticalFK.P1064Final
import CriticalFK.P1206Move
import CriticalFK.P1827Good
import CriticalFK.P1917Move
import CriticalFK.P1917Chart

/-! P1915: the walls of the auxiliary field, WITH sides and levels, move along with an affine map of the plane. P1758 gives the
loops; the levels are read from the traces of one real lift in all charts (P1064). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open S10 P801 P208 P1018 P1065 P1064

/-- The auxiliary field in the chart w ↦ z + a w. -/
def pull (z a : ℂ) (J : AuxiliaryField) : AuxiliaryField := scalarPullback ⊤ ⊤ (fun w => z + a * w) (localField ⊤ J)

theorem sameSystem_symm {S T : WallSystem} (h : SameSystem S T) : SameSystem T S :=
  ⟨fun W hW => (h.2 W hW).imp fun _ k => ⟨k.1, sameWall_symm k.2⟩, fun W hW => (h.1 W hW).imp fun _ k => ⟨k.1, sameWall_symm k.2⟩⟩

theorem sameSystem_trans {S T R : WallSystem} (h : SameSystem S T) (k : SameSystem T R) : SameSystem S R := by
  constructor
  · intro W hW
    obtain ⟨V, hV, e⟩ := h.1 W hW
    obtain ⟨U, hU, e'⟩ := k.1 V hV
    exact ⟨U, hU, sameWall_trans e e'⟩
  · intro W hW
    obtain ⟨V, hV, e⟩ := k.2 W hW
    obtain ⟨U, hU, e'⟩ := h.2 V hV
    exact ⟨U, hU, sameWall_trans e' e⟩

theorem sameWall_map (f : ST3.Sphere ≃ₜ ST3.Sphere) {W V : S10.Wall} (hW : W.Valid) (h : SameWall W V) :
    SameWall (mapWall f W) (mapWall f V) :=
  ⟨congrArg (ST3.Loop.map f) h.1, (P204.wallImage_left f hW).trans ((congrArg (f '' ·) h.2.1).trans (P204.wallImage_left f (sameWall_valid h hW)).symm), h.2.2⟩

theorem sameSystem_map (f : ST3.Sphere ≃ₜ ST3.Sphere) {p : Bool} {S T : WallSystem} (hS : ValidSystem p S) (h : SameSystem S T) :
    SameSystem (mapSystem f S) (mapSystem f T) := by
  constructor
  · intro W hW
    obtain ⟨V, hV, rfl⟩ := (P1206.occurs_map f).1 hW
    obtain ⟨U, hU, e⟩ := h.1 V hV
    exact ⟨_, occurs_mapSystem hU, sameWall_map f (hS.1 V hV).1 e⟩
  · intro W hW
    obtain ⟨V, hV, rfl⟩ := (P1206.occurs_map f).1 hW
    obtain ⟨U, hU, e⟩ := h.2 V hV
    exact ⟨_, occurs_mapSystem hU, sameWall_map f (hS.1 U hU).1 e⟩

/-- A level in all charts gives a lift with the prescribed trace. -/
theorem lift_of_full {J : AuxiliaryField} {k : PlaneField} (hk : IsRealLift J k) {W : S10.Wall} (hW : W.Valid) {c : ℝ}
    (h : FullLevel k W c) : ∃ h', LiftAtWall J W h' := by
  obtain ⟨⟨m, hm⟩, hs⟩ := h
  refine ⟨shift k (-(m:ℝ) * commonPeriod), ?_, fun s => ?_⟩
  · refine (Lib.N21_2.reduce_eq_iff.2 ⟨-m, ?_⟩ : reduceField commonPeriod k = _).symm.trans hk
    push_cast; rfl
  · have h1 := P205.trace_shift (P205.sideChart_spec hW s).1 (hs s _ (P205.sideChart_spec hW s).1 (P205.sideChart_spec hW s).2)
      (-(m:ℝ) * commonPeriod)
    convert h1 using 1
    rw [hm, Wall.datum, sideHeight, sideHeight]; ring

/-- The moved walls are walls of the moved field, with their levels. -/
theorem levels_transport (H : P1761.WallInputs) (M : P1758.MapInputs) (g : Generator) : ∃ Q : ProbabilityMeasure WallSample,
    P203.SphereGeometry false (Q : Measure WallSample) ∧ PreliminaryCoupling false (Q : Measure WallSample) ∧
    ∀ᵐ x ∂(Q : Measure WallSample), ∀ W, Occurs (mapSystem g.homeo x.2) W → ∃ h, LiftAtWall (full (chartTransport g x.1)) W h := by
  obtain ⟨Q, hg, hl, hQ⟩ := P1758.exists_coupling H M
  refine ⟨Q, hg, hQ, ?_⟩
  have hF := H.signs
  have hj := P1012.Gap1_of hF
  have hb := P1019.Gap3_of H.two hF hj P802.Extremal_of
  obtain ⟨hforest, hpoint⟩ := P1196.Gap3_of hF hb (P1194.Gap1_of hF)
    (P1195.Gap2_of M.transport M.map M.trunk M.loops M.dense hF M.chart M.fresh) false
  have hz : ∀ z : ℂ, ∀ᵐ x ∂(Q : Measure WallSample), Avoids (pt z) x.2 := fun z => ae_avoids hF hg hl z (hpoint z)
  have hp := P1206.ae_part g
  rw [← hg.field] at hp
  filter_upwards [ae_localForest hF hg hl hforest, hg.valid, hg.avoids_pole, hz 0, avoids_all hg hz (g.homeo.symm (pt 0)),
    avoids_all hg hz (g.homeo.symm pole), ae_of_ae_map measurable_fst.aemeasurable hp] with x hx hv a1 a2 a3 a4 hp
  obtain ⟨h, hh, hr⟩ := forest_of_local hv a1 hx
  set J := full (chartTransport g x.1) with hJ
  have h1 : IsRealLift J J.rep := Lib.N21_2.reduce_rep commonPeriod_pos J
  have h2 : ChartLift (chartTransport g x.1) J.rep := hp ▸ chartLift_of_real h1
  have h3 := P1198.Gap5_of false g x.1 x.2 h J.rep hv a1 a2 a3 a4 hh h2 hr
  intro W hW
  obtain ⟨c, hc⟩ := h3.1 W hW
  exact lift_of_full h1 ((P1063.mapSystem_valid g.homeo hv).1 W hW).1 hc

/-- The walls commute with an affine map. -/
theorem system_transport (H : P1761.WallInputs) (M : P1758.MapInputs) (a b : ℂ) (ha : a ≠ 0) : ∀ᵐ J ∂auxiliaryLaw,
    SameSystem (mapSystem (P38.affineSphere a b ha) (walls false J)) (walls false (full (chartTransport (.affine a b ha) J))) := by
  have i1 : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  have i2 := P206.auxiliary_standardBorel
  have n1 : Nonempty WallSystem := ⟨fun _ => none⟩
  have n2 : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
  let g : Generator := .affine a b ha
  obtain ⟨Q, hg, hQ, h1⟩ := levels_transport H M g
  have h2 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P209.ae_nice P201.U6_1a_new H.six.1 H.six.2.1 H.six.2.2.2.1
  have h3 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice (full (chartTransport g J)) := by
    rw [← P1206.map_mv g] at h2
    exact ae_of_ae_map (P1206.measurable_mv g).aemeasurable h2
  have h4 := P1758.walls_transport H M a b ha
  rw [← hg.field] at h3 h4 ⊢
  refine P202.ae_map_of measurable_fst ?_
  filter_upwards [h1, P1827.coupled_good H hQ, ae_of_ae_map measurable_fst.aemeasurable h3,
    ae_of_ae_map measurable_fst.aemeasurable h4] with x k1 k2 k3 k4
  have v1 := P1063.mapSystem_valid g.homeo k2.valid
  have v2 := k3.valid false
  have hl := P1761.sameLoops_trans (sameSystem_sameLoops (sameSystem_map g.homeo k2.valid k2.same)) k4
  have same {V W : S10.Wall} (hV : Occurs (mapSystem g.homeo x.2) V) (hW : Occurs (walls false (full (chartTransport g x.1))) W)
      (e : V.loop = W.loop) : SameWall V W := by
    obtain ⟨h, hh⟩ := k1 V hV
    exact sameWall_of_loop_eq (v1.1 V hV).1 (v2.1 W hW).1 e (v1.1 V hV).2.2 (v2.1 W hW).2.2 hh (k3.lift false W hW)
  refine sameSystem_trans (sameSystem_map g.homeo (k2.nice.valid false) (sameSystem_symm k2.same)) ⟨fun V hV => ?_, fun W hW => ?_⟩
  · obtain ⟨W, hW, e⟩ := hl.1 V hV; exact ⟨W, hW, same hV hW e⟩
  · obtain ⟨V, hV, e⟩ := hl.2 W hW; exact ⟨V, hV, same hV hW e⟩

theorem affine_back (z : ℂ) {a : ℂ} (ha : a ≠ 0) :
    P38.affineSphere a⁻¹ (-(a⁻¹ * z)) (inv_ne_zero ha) = (P1917.aff z a ha).symm := by
  refine Homeomorph.ext fun w => ?_
  rw [Homeomorph.eq_symm_apply]
  cases w with
  | none => rfl
  | some w =>
    change OnePoint.some (a * (a⁻¹ * w + -(a⁻¹ * z)) + z) = OnePoint.some w
    congr 1
    field_simp
    ring

/-- **The walls of the auxiliary field in an affine chart.** -/
theorem pull_walls (H : P1761.WallInputs) (M : P1758.MapInputs) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ J ∂auxiliaryLaw,
    SameSystem (mapSystem (P1917.aff z a ha).symm (walls false J)) (walls false (pull z a J)) := by
  obtain ⟨m1, m2⟩ := P705.affine_field z ha
  have hf := full_chartPart
  rw [← m2] at hf
  filter_upwards [system_transport H M a⁻¹ (-(a⁻¹ * z)) (inv_ne_zero ha), ae_of_ae_map m1.aemeasurable hf] with J k1 k2
  rw [affine_back z ha] at k1
  have e : chartTransport (.affine a⁻¹ (-(a⁻¹ * z)) (inv_ne_zero ha)) J = chartPart (pull z a J) := by
    have hc : MoT.Conf (fun w => z + a * w) ⊤ ⊤ := P1917.conf_affine z ha
    have hi : MoT.Conf (fun w : ℂ => w) deletedPlane ⊤ := ⟨differentiableOn_id, fun _ _ _ _ h => h, fun _ _ => trivial⟩
    have hd : (points deletedPlane).Nonempty := ⟨1, by rw [Lib.N35_1.points_deletedPlane]; simp⟩
    have e1 : ∀ K : AuxiliaryField, chartPart K = scalarPullback ⊤ deletedPlane (fun w => w) K := fun K => by
      have e2 : MoT.S03F1.comp ⊤ (fun w : ℂ => w) K.rep = K.rep := P1604.comp_self (fun _ => rfl) _
      have e3 : restrictField deletedPlane K.rep = MoT.S03F1.comp deletedPlane (fun w : ℂ => w) K.rep := by
        conv_lhs => rw [← e2]
        exact P53.rest_comp (U := ⊤) (V := ⊤) ⟨differentiableOn_id, fun _ _ _ _ h => h, fun _ _ => trivial⟩ le_top _
      conv_rhs => rw [← Lib.N21_2Fin.reduce_rep commonPeriod_pos K, P348.pull_red hd hi]
      exact congrArg (reduceField commonPeriod) e3
    rw [e1, pull, P1602.pull_comp (V := ⊤) ⟨(0:ℂ), trivial⟩ hd hc hi, P1602.local_top]
    change J.inChart deletedPlane _ _ = J.inChart deletedPlane _ _
    congr 1
    funext w
    simp only [Generator.backCoord, Function.comp]
    field_simp
    ring
  have k2' : full (chartPart (pull z a J)) = pull z a J := k2
  rwa [e, k2'] at k1

end CriticalFK.P1915
#print axioms CriticalFK.P1915.pull_walls
