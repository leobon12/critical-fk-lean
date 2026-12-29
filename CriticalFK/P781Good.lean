import CriticalFK.P781Code
import CriticalFK.P46Triples
import CriticalFK.P46Transfer
import CriticalFK.P189Cut

/-! P781, part 3a: Borel witnesses for the holomorphic chart: the coefficients of a
Mobius map and the restrictions of a holomorphic map to an exhaustion by closed disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P781
open S08

def rad (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 1)

theorem rad_lt (m : ℕ) : rad m < 1 := by
  have : 0 < 1 / ((m : ℝ) + 1) := by positivity
  unfold rad; linarith

theorem rad_nonneg (m : ℕ) : 0 ≤ rad m := by
  have : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  unfold rad; linarith

theorem exists_rad {r : ℝ} (h : r < 1) : ∃ m, r < rad m := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h)
  exact ⟨m, by unfold rad; linarith⟩

abbrev Part (m : ℕ) := closedBall (0 : ℂ) (rad m)
instance (m : ℕ) : Nonempty (Part m) := ⟨⟨0, by simpa using rad_nonneg m⟩⟩
instance (m : ℕ) : CompactSpace (Part m) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

def incl (m : ℕ) (z : Part m) : S07.ClosedDisk :=
  ⟨z, closedBall_subset_closedBall (rad_lt m).le z.2⟩

abbrev Parts := ∀ m : ℕ, C(Part m, ℂ)
abbrev Wit := P46.Coefficients × Parts

instance part_polish (m : ℕ) : PolishSpace C(Part m, ℂ) := LQGMetric.polishSpace_continuousMap _ _

/-- A continuous map of a part as a map of the plane. -/
def ext {m : ℕ} (b : C(Part m, ℂ)) (z : ℂ) : ℂ := if h : z ∈ Part m then b ⟨z, h⟩ else 0

theorem ext_in {m : ℕ} (b : C(Part m, ℂ)) {z : ℂ} (h : z ∈ Part m) : ext b z = b ⟨z, h⟩ :=
  dite_eq_left h

theorem measurable_ext1 {m : ℕ} (z : ℂ) : Measurable fun b : C(Part m, ℂ) => ext b z := by
  by_cases h : z ∈ Part m
  · simp only [ext_in _ h]
    exact (continuous_eval_const (F := C(Part m, ℂ)) _).measurable
  · have : (fun b : C(Part m, ℂ) => ext b z) = fun _ => 0 := funext fun b => dite_eq_right h
    rw [this]; exact measurable_const

theorem isClosed_hol (m : ℕ) :
    IsClosed {b : C(Part m, ℂ) | DifferentiableOn ℂ (ext b) (ball 0 (rad m))} := by
  refine isClosed_of_closure_subset fun b hb => ?_
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hb
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) (F := fun n => ext (u n)) ?_
    (Eventually.of_forall hu) isOpen_ball
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  have h1 := ContinuousMap.tendsto_iff_tendstoUniformly.1 hl
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 h1 ε hε] with n hn z hz
  rw [ext_in _ (ball_subset_closedBall hz), ext_in _ (ball_subset_closedBall hz)]
  exact hn _

/-- One map of the open disk from its parts. -/
def glue (b : Parts) (z : ℂ) : ℂ :=
  if h : ∃ m, z ∈ Part m then ext (b (Nat.find h)) z else 0

theorem measurable_glue (z : ℂ) : Measurable fun b : Parts => glue b z := by
  by_cases h : ∃ m, z ∈ Part m
  · simp only [glue, dite_eq_left h]
    exact (measurable_ext1 z).comp (measurable_pi_apply _)
  · have : (fun b : Parts => glue b z) = fun _ => 0 := funext fun b => dite_eq_right h
    rw [this]; exact measurable_const

/-- The parts are holomorphic and give the chart `e` through the Mobius map. -/
def Good (q : Wit × SphereClosureMap) : Prop :=
  (∀ m, DifferentiableOn ℂ (ext (q.1.2 m)) (ball 0 (rad m))) ∧
  ∀ m (z : Part m), P46.coefficientMap q.1.1 (OnePoint.some (q.1.2 m z)) = q.2 (incl m z)

theorem measurable_frac : Measurable fun q : P46.Coefficients × ℂ =>
    P46.coefficientMap q.1 (OnePoint.some q.2) := by
  have he : (fun q : P46.Coefficients × ℂ => P46.coefficientMap q.1 (OnePoint.some q.2)) =
      fun q => if q.1.1.2.1 * q.2 + q.1.1.2.2 = 0 then pole
        else pt ((q.1.1.1.1 * q.2 + q.1.1.1.2) / (q.1.1.2.1 * q.2 + q.1.1.2.2)) := by
    funext q
    rw [P46.coefficientMap_values]
    exact P10.frac_pt _ _ _ _ _
  rw [he]
  have hd : Measurable fun q : P46.Coefficients × ℂ => q.1.1.2.1 * q.2 + q.1.1.2.2 := by fun_prop
  have hn : Measurable fun q : P46.Coefficients × ℂ => q.1.1.1.1 * q.2 + q.1.1.1.2 := by fun_prop
  exact Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const
    (OnePoint.continuous_coe.measurable.comp (hn.div hd))

theorem measurableSet_good : MeasurableSet {q | Good q} := by
  refine MeasurableSet.inter ?_ ?_
  · exact forall_meas fun m => (isClosed_hol m).measurableSet.preimage
      ((measurable_pi_apply m).comp measurable_fst.snd)
  · have he : {q : Wit × SphereClosureMap | ∀ m (z : Part m),
        P46.coefficientMap q.1.1 (OnePoint.some (q.1.2 m z)) = q.2 (incl m z)} =
        {q | ∀ m n : ℕ, P46.coefficientMap q.1.1
          (OnePoint.some (q.1.2 m (TopologicalSpace.denseSeq (Part m) n))) =
            q.2 (incl m (TopologicalSpace.denseSeq (Part m) n))} := by
      ext q
      refine ⟨fun h m n => h m _, fun h m => ?_⟩
      have h1 : Continuous fun z : Part m => P46.coefficientMap q.1.1 (OnePoint.some (q.1.2 m z)) :=
        (P46.coefficientMap q.1.1).continuous.comp (OnePoint.continuous_coe.comp (q.1.2 m).continuous)
      have h2 : Continuous fun z : Part m => q.2 (incl m z) :=
        q.2.continuous.comp (continuous_subtype_val.subtype_mk _)
      exact congrFun (h1.ext_on (TopologicalSpace.denseRange_denseSeq (Part m)) h2
        (by rintro _ ⟨n, rfl⟩; exact h m n))
    refine (congrArg MeasurableSet he).mpr ?_
    refine forall_meas fun m => forall_meas fun n => measurableSet_eq_fun ?_ ?_
    · exact measurable_frac.comp (measurable_fst.fst.prodMk
        ((continuous_eval_const (F := C(Part m, ℂ)) _).measurable.comp
          ((measurable_pi_apply m).comp measurable_fst.snd)))
    · exact (continuous_eval_const (F := SphereClosureMap) _).measurable.comp measurable_snd

variable {q : Wit × SphereClosureMap}

theorem ext_glue (h : Good q) {m : ℕ} {z : ℂ} (hz : z ∈ Part m) : glue q.1.2 z = ext (q.1.2 m) z := by
  have hx : ∃ m, z ∈ Part m := ⟨m, hz⟩
  rw [glue, dite_eq_left hx, ext_in _ (Nat.find_spec hx), ext_in _ hz]
  have h1 := h.2 _ ⟨z, Nat.find_spec hx⟩
  have h2 := h.2 m ⟨z, hz⟩
  exact OnePoint.coe_injective ((P46.coefficientMap q.1.1).injective (h1.trans h2.symm))

theorem ball_part {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ∃ m, z ∈ ball (0 : ℂ) (rad m) := by
  obtain ⟨m, hm⟩ := exists_rad (mem_ball_zero_iff.1 hz)
  exact ⟨m, mem_ball_zero_iff.2 hm⟩

theorem glue_value (h : Good q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    closureExtension q.2 z = P46.coefficientMap q.1.1 (OnePoint.some (glue q.1.2 z)) := by
  obtain ⟨m, hm⟩ := ball_part hz
  have hm := ball_subset_closedBall hm
  rw [ext_glue h hm, ext_in _ hm, h.2 m ⟨z, hm⟩]
  exact dite_eq_left (ball_subset_closedBall hz)

theorem glue_hol (h : Good q) : DifferentiableOn ℂ (glue q.1.2) (ball 0 1) := by
  intro z hz
  obtain ⟨m, hm⟩ := ball_part hz
  have h1 : DifferentiableOn ℂ (glue q.1.2) (ball 0 (rad m)) :=
    (h.1 m).congr fun w hw => ext_glue h (ball_subset_closedBall hw)
  exact (h1.differentiableAt (isOpen_ball.mem_nhds hm)).differentiableWithinAt

theorem glue_inj (h : Good q) (hi : Function.Injective q.2) : InjOn (glue q.1.2) (ball 0 1) := by
  intro z hz w hw he
  have h1 := glue_value h hz
  rw [he, ← glue_value h hw] at h1
  have h2 : closureExtension q.2 z = q.2 ⟨z, ball_subset_closedBall hz⟩ :=
    dite_eq_left (ball_subset_closedBall hz)
  have h3 : closureExtension q.2 w = q.2 ⟨w, ball_subset_closedBall hw⟩ :=
    dite_eq_left (ball_subset_closedBall hw)
  exact congrArg Subtype.val (hi (h2.symm.trans (h1.trans h3)))

/-- Every chart as in `InteriorCut` has a witness. -/
theorem exists_good {M : ST3.Sphere ≃ₜ ST3.Sphere} (hM : ST2.IsMobius M) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) {e : SphereClosureMap}
    (he : ∀ z ∈ ball (0 : ℂ) 1, closureExtension e z = M (OnePoint.some (φ z))) :
    ∃ w : Wit, Good (w, e) ∧ P46.coefficientMap w.1 = M ∧ EqOn (glue w.2) φ (ball 0 1) := by
  obtain ⟨a, b, c, d, hd, hf⟩ := hM
  let t : P46.Coefficients := ⟨((a, b), (c, d)), hd⟩
  have ht : P46.coefficientMap t = M := by
    ext1 z
    rw [P46.coefficientMap_values, hf]
    rfl
  have hs (m : ℕ) : Part m ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (rad_lt m)
  let B : Parts := fun m => ⟨(Part m).domRestrict φ, (hφ.continuousOn.mono (hs m)).domRestrict⟩
  have hB (m : ℕ) {z : ℂ} (hz : z ∈ Part m) : ext (B m) z = φ z := ext_in _ hz
  have hG : Good ((t, B), e) := by
    refine ⟨fun m => (hφ.mono ((ball_subset_closedBall).trans (hs m))).congr
      fun z hz => hB m (ball_subset_closedBall hz), fun m z => ?_⟩
    change P46.coefficientMap t (OnePoint.some (φ z)) = e (incl m z)
    rw [ht, ← he z (hs m z.2)]
    exact dite_eq_left (ball_subset_closedBall (hs m z.2))
  refine ⟨(t, B), hG, ht, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := ball_part hz
  exact (ext_glue hG (ball_subset_closedBall hm)).trans (hB m (ball_subset_closedBall hm))

theorem strip_ball {z : ℂ} (hz : z ∈ points quantumStrip) : S04.compactify z ∈ ball (0 : ℂ) 1 := by
  have h := P189.conf_compactify.maps hz
  rwa [show points dWin = ball (0 : ℂ) 1 from Lib.N21_1Pair.points_diskWin] at h

theorem glue_conf (h : Good q) (hi : Function.Injective q.2) :
    Conf (fun z => glue q.1.2 (S04.compactify z)) quantumStrip ⊤ where
  diff := (glue_hol h).comp P189.conf_compactify.diff fun _ hz => strip_ball hz
  inj := (glue_inj h hi).comp P189.conf_compactify.inj fun _ hz => strip_ball hz
  maps _ _ := trivial

end CriticalFK.P781
