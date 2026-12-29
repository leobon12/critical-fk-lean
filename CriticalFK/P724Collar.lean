import CriticalFK.P724Extend
import CriticalFK.P612CircleCovariance
import CriticalFK.P613Exterior
import CriticalFK.P613CollarFields

/-! P724, part 2: the length in any conformal collar of a punctured disk. Only one good rotation of the
field is needed: the one whose cut goes to the cut of the collar. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Real
namespace CriticalFK.P724
open S49 P603 P626 P625

variable {s : ℝ} {χ : ℂ → ℂ}

/-- The collar in angle coordinates, turned so that its cut is the cut of the logarithm. -/
def turned (χ : ℂ → ℂ) (z : ℂ) : ℂ := -aligned χ z
def logChart (χ : ℂ → ℂ) (z : ℂ) : ℂ := -Complex.I * Complex.log (turned χ z)

theorem turned_diff (H : Collar s χ) : DifferentiableOn ℂ (turned χ) (points (slab s)) := H.aligned_conf.diff.neg

theorem turned_norm (H : Collar s χ) {z : ℂ} (hz : z ∈ points (slab s)) : 0 < ‖turned χ z‖ ∧ ‖turned χ z‖ < 1 := by
  have h1 : ‖turned χ z‖ = ‖χ (E z)‖ := by
    rw [turned, norm_neg, aligned, norm_div, H.cut_norm, div_one]
  rw [h1]
  have h2 := (conf_angle s).maps hz
  rw [points_ring] at h2
  exact H.maps h2

/-- The part of the slab which avoids the cut. -/
def cutWin (H : Collar s χ) : Window :=
  ⟨points (slab s) ∩ turned χ ⁻¹' Complex.slitPlane,
    (turned_diff H).continuousOn.isOpen_inter_preimage (slab s).isOpen Complex.isOpen_slitPlane⟩

theorem cut_le (H : Collar s χ) : cutWin H ≤ slab s := fun _ hz => hz.1

theorem turned_real (H : Collar s χ) {x : ℝ} (hx : x ∈ Jc) :
    ‖turned χ x‖ = 1 ∧ turned χ x ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := H.aligned_boundary hx
  have hn : ‖turned χ x‖ = 1 := by rw [turned, norm_neg, h1]
  refine ⟨hn, ?_⟩
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun ha => h2 ?_, norm_ne_zero_iff.1 (hn ▸ one_ne_zero)⟩
  have h3 := Complex.norm_mul_exp_arg_mul_I (turned χ x)
  rw [hn, ha, Complex.exp_pi_mul_I, Complex.ofReal_one, one_mul] at h3
  exact (neg_injective h3).symm

theorem turned_cont (H : Collar s χ) {x : ℝ} (hx : x ∈ Jc) :
    ContinuousWithinAt (turned χ) (points (slab s)) (x : ℂ) := (H.aligned_cont hx).neg

theorem cut_flat (H : Collar s χ) : FlatEdge (cutWin H) Jc := by
  refine ⟨isOpen_Ioo, fun x hx => ?_⟩
  obtain ⟨r, hr, he⟩ := (flat_slab H.radius.2).2 x hx
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    ((turned_cont H hx) (Complex.isOpen_slitPlane.mem_nhds (turned_real H hx).2))
  refine ⟨min r t, lt_min hr ht, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    have : z ∈ points (slab s) ∩ Metric.ball (x : ℂ) r := ⟨hz.1, Metric.ball_subset_ball (min_le_left _ _) hb⟩
    rw [he] at this
    exact ⟨hb, this.2⟩
  · rintro ⟨hb, hz⟩
    have : z ∈ Metric.ball (x : ℂ) r ∩ {z | 0 < z.im} := ⟨Metric.ball_subset_ball (min_le_left _ _) hb, hz⟩
    rw [← he] at this
    exact ⟨⟨this.1, hsub ⟨Metric.ball_subset_ball (min_le_right _ _) hb, this.1⟩⟩, hb⟩

theorem E_log (_ : Collar s χ) {z : ℂ} (hz : turned χ z ≠ 0) : E (logChart χ z) = turned χ z := by
  unfold E logChart
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hz]

theorem log_conf (H : Collar s χ) : Conf (logChart χ) (cutWin H) (slab 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((turned_diff H).mono (cut_le H)).clog fun z hz => hz.2).const_mul _
  · intro z hz w hw he
    have h1 : turned χ z = turned χ w := by
      rw [← E_log H (norm_pos_iff.1 (turned_norm H hz.1).1), ← E_log H (norm_pos_iff.1 (turned_norm H hw.1).1), he]
    exact H.aligned_conf.inj hz.1 hw.1 (neg_injective h1)
  · intro z hz
    obtain ⟨h0, h1⟩ := turned_norm H hz.1
    have hre : (logChart χ z).re = (turned χ z).arg := by simp [logChart, Complex.log_im]
    have him : (logChart χ z).im = -Real.log ‖turned χ z‖ := by simp [logChart, Complex.log_re]
    rw [points_slab]
    refine ⟨?_, Real.exp_pos _, ?_⟩
    · rw [him]; exact neg_pos.2 (Real.log_neg h0 h1)
    · rw [hre]
      exact abs_lt.2 ⟨Complex.neg_pi_lt_arg _,
        lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hz.2).1⟩

def edgeArg (χ : ℂ → ℂ) (x : ℝ) : ℝ := (turned χ x).arg

theorem log_real (H : Collar s χ) {x : ℝ} (hx : x ∈ Jc) : logChart χ x = (edgeArg χ x : ℂ) := by
  apply Complex.ext
  · simp [logChart, edgeArg, Complex.log_im]
  · simp [logChart, Complex.log_re, (turned_real H hx).1]

theorem arg_mem (H : Collar s χ) {x : ℝ} (hx : x ∈ Jc) : edgeArg χ x ∈ Jc :=
  ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
    (Complex.mem_slitPlane_iff_arg.1 (turned_real H hx).2).1⟩

theorem log_edge (H : Collar s χ) : EdgeChart (logChart χ) (cutWin H) (slab 0) Jc Jc (edgeArg χ) := by
  refine ⟨log_conf H, cut_flat H, fun x hx => ⟨arg_mem H hx, ?_⟩⟩
  rw [← log_real H hx]
  exact ((((turned_cont H hx).mono (cut_le H)).clog (turned_real H hx).2).const_mul _).tendsto

theorem arg_onto (H : Collar s χ) : edgeArg χ '' Jc = Jc := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact arg_mem H hx
  · intro y hy
    have h1 := angle_mem hy
    have h2 : -E (y : ℂ) ∈ S04.boundaryCircle \ {1} := by
      refine ⟨by show ‖-E (y : ℂ)‖ = 1; rw [norm_neg]; exact h1.1, fun h => h1.2 ?_⟩
      exact neg_eq_iff_eq_neg.1 h
    rw [← H.aligned_image] at h2
    obtain ⟨x, hx, he⟩ := h2
    refine ⟨x, hx, ?_⟩
    have he' : aligned χ x = -E (y : ℂ) := he
    rw [edgeArg, turned, he', neg_neg, E, mul_comm, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self _).2 ⟨hy.1, by have := hy.2; linarith⟩

/-- **One good rotation gives the length in the collar.** -/
theorem collar_cover (H : Collar s χ) {k : PField}
    (hk : BoundaryGood (chg 2 pWin (fun z => -χ (-1) * z) k)) :
    BoundaryGood (chg 2 (ringWin s) χ k) ∧
      (circleLen 2 (chg 2 (ringWin s) χ k)).map χ =
        (circleLen 2 (chg 2 pWin (fun z => -χ (-1) * z) k)).map (fun z => -χ (-1) * z) := by
  have hcn : ‖-χ (-1)‖ = 1 := by rw [norm_neg]; exact H.cut_norm
  have hc0 : χ (-1) ≠ 0 := norm_ne_zero_iff.1 (H.cut_norm ▸ one_ne_zero)
  have hrot := P612.rotation_conf hcn
  let F := chg 2 (slab 0) E (chg 2 pWin (fun z => -χ (-1) * z) k)
  let f := chg 2 (slab s) E (chg 2 (ringWin s) χ k)
  have hback {z : ℂ} (hz : turned χ z ≠ 0) : -χ (-1) * E (logChart χ z) = χ (E z) := by
    rw [E_log H hz, turned, aligned]; field_simp
  have hf : restrictField (cutWin H) f = chg 2 (cutWin H) (logChart χ) F := by
    have e1 : f = chg 2 (slab s) (χ ∘ E) k := chg_comp 2 H.conf (conf_angle s) k
    have e2 : F = chg 2 (slab 0) ((fun z => -χ (-1) * z) ∘ E) k := chg_comp 2 hrot (conf_angle 0) k
    rw [e1, e2, P612.restrict_chg 2 (cut_le H) (H.conf.comp (conf_angle s)),
      chg_comp 2 (hrot.comp (conf_angle 0)) (log_conf H)]
    exact S03S2.chg_congr' 2 (fun z (hz : z ∈ points (cutWin H)) => (hback (norm_pos_iff.1 (turned_norm H hz.1).1)).symm) k
  have hF : P291.CG Jc F := hk
  have hJ := flat_slab (r := 0) one_pos
  have hC := (P291.cg_chart hJ hF (log_edge H)).1
  have hm := critical_map hJ hF (log_edge H) (arg_onto H)
  rw [← hf] at hC hm
  obtain ⟨h1, h2⟩ := cg_extend (cut_le H) (cut_flat H) (flat_slab H.radius.2) hC
  refine ⟨h1, ?_⟩
  have mE : Measurable (fun x : ℝ => E x) := (continuous_E.comp Complex.continuous_ofReal).measurable
  have hsup : S04.boundaryCritical (cutWin H) Jc (restrictField (cutWin H) f) Jcᶜ = 0 := (hC.spec isOpen_Ioo).1
  have mg := aem_supported isOpen_Ioo.measurableSet hsup (S03A4.edge_cont hJ (log_edge H))
  have l1 : circleLen 2 (chg 2 (ringWin s) χ k) = ENNReal.ofReal (S04.boundaryScale 2) •
      (S04.boundaryCritical (cutWin H) Jc (restrictField (cutWin H) f)).map (fun x : ℝ => E x) := by
    rw [← h2]
    unfold circleLen S04.boundaryInitial
    rw [ite_eq_left rfl]; rfl
  have l2 : circleLen 2 (chg 2 pWin (fun z => -χ (-1) * z) k) = ENNReal.ofReal (S04.boundaryScale 2) •
      (S04.boundaryCritical (slab 0) Jc F).map (fun x : ℝ => E x) := by
    unfold circleLen S04.boundaryInitial
    rw [ite_eq_left rfl]; rfl
  have mχ := H.length_aem (chg 2 (ringWin s) χ k)
  have mχ' : AEMeasurable χ ((S04.boundaryCritical (cutWin H) Jc (restrictField (cutWin H) f)).map
      (fun x : ℝ => E x)) := by
    refine aem_supported P88.meas_circle ?_ (H.cont.mono subset_union_right)
    rw [Measure.map_apply mE P88.meas_circle.compl]
    exact measure_mono_null (fun x hx => (hx (norm_Er x)).elim) (measure_empty (μ := S04.boundaryCritical _ _ _))
  rw [l1, l2, Measure.map_smul _ mχ', Measure.map_smul _ (by fun_prop),
    AEMeasurable.map_map_of_aemeasurable mχ' mE.aemeasurable, Measure.map_map (by fun_prop) mE, ← hm,
    AEMeasurable.map_map_of_aemeasurable
      ((show Measurable fun z : ℂ => -χ (-1) * z by fun_prop).comp mE).aemeasurable mg]
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsup] with x hx
  have hx : x ∈ Jc := not_not.1 hx
  have h3 := hback (z := x) (norm_ne_zero_iff.1 (by rw [(turned_real H hx).1]; exact one_ne_zero))
  rw [log_real H hx] at h3
  exact h3.symm

end CriticalFK.P724
