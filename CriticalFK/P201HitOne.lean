import CriticalFK.P201Side
import CriticalFK.P201SubEv
import CriticalFK.P201Chain
import MoT.S16C2C

/-! P201: one line touches a fixed boundary interval with a probability which depends only on the ratio of
the ends; the boundary points which stay in one arc, and their measurability. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal
namespace CriticalFK.P201
open CriticalFK.P25 CriticalFK.P25.Tr

/-- The line does not touch the interval `(a, b)`, in the coordinate of the left ray. -/
def Av (σ : Side) (a b : ℝ) : Set Curve := {c | Disjoint c.realTrace {x | -σ.sign * x ∈ Ioo a b}}

theorem sg_sq (σ : Side) : -σ.sign * (-σ.sign) = 1 := by cases σ <;> simp [Side.sign]

theorem meas_Av (σ : Side) (a b : ℝ) : MeasurableSet (Av σ a b) :=
  N5_1.measurableSet_disjoint (isOpen_Ioo.preimage (continuous_const.mul continuous_id))

variable {l r : ℝ} {σ : Side}

theorem Av_scale (a b : ℝ) {s : ℝ} (hs : 0 < s) : ln l r (Av σ (s * a) (s * b)) = ln l r (Av σ a b) := by
  have hc : Continuous (dilation s) := N61_1.continuous_dilation hs.ne'
  have h1 : (ln l r).map (fun c => c.map (dilation s)) = ln l r := MoT.S16C2.law_dil (by norm_num) hs
  conv_lhs => rw [← h1]
  rw [Measure.map_apply (N61_1.measurable_cmap hc) (meas_Av _ _ _)]
  congr 1
  ext c
  have e : ∀ x : ℝ, x ∈ (c.map (dilation s)).realTrace ↔ s⁻¹ * x ∈ c.realTrace := fun x => by
    show realPt x ∈ (c.map (dilation s)).trace ↔ realPt (s⁻¹ * x) ∈ c.trace
    rw [N6_3Fin.map_trace_of hc]
    constructor
    · rintro ⟨z, hz, e⟩
      have : z = realPt (s⁻¹ * x) := by
        induction z using OnePoint.rec with
        | infty => exact absurd e.symm (OnePoint.coe_ne_infty _)
        | coe w =>
          have e1 : (s : ℂ) * w = x := OnePoint.coe_injective e
          show IGBlueprint.pt w = IGBlueprint.pt _
          congr 1
          have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
          rw [Complex.ofReal_mul, Complex.ofReal_inv, ← e1, inv_mul_cancel_left₀ hs0]
      rwa [← this]
    · refine fun h => ⟨_, h, ?_⟩
      show IGBlueprint.pt ((s : ℂ) * ((s⁻¹ * x : ℝ) : ℂ)) = IGBlueprint.pt (x : ℂ)
      congr 1
      rw [← Complex.ofReal_mul, mul_inv_cancel_left₀ hs.ne']
  show Disjoint _ _ ↔ Disjoint _ _
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h x hx hx2
    refine h ((e (s * x)).2 (by rwa [inv_mul_cancel_left₀ hs.ne'])) ?_
    have hx2 : -σ.sign * x ∈ Ioo a b := hx2
    show -σ.sign * (s * x) ∈ Ioo (s * a) (s * b)
    rw [mul_left_comm]
    exact ⟨mul_lt_mul_of_pos_left hx2.1 hs, mul_lt_mul_of_pos_left hx2.2 hs⟩
  · intro h x hx hx2
    refine h ((e x).1 hx) ?_
    have hx2 : -σ.sign * x ∈ Ioo (s * a) (s * b) := hx2
    show -σ.sign * (s⁻¹ * x) ∈ Ioo a b
    rw [mul_left_comm]
    exact ⟨by rw [lt_inv_mul_iff₀ hs]; exact hx2.1, by rw [inv_mul_lt_iff₀ hs]; exact hx2.2⟩

/-- An interval with a ratio of at least `t`. -/
theorem Av_le {t a b : ℝ} (hb : b < 0) (h : t ≤ a / b) : ln l r (Av σ a b) ≤ ln l r (Av σ (-t) (-1)) := by
  rw [← Av_scale (-t) (-1) (neg_pos.2 hb)]
  refine measure_mono fun c hc => ?_
  refine Disjoint.mono_right (fun x hx => ?_) hc
  have hx : -σ.sign * x ∈ Ioo (-b * -t) (-b * -1) := hx
  have h1 : a ≤ t * b := by rwa [le_div_iff_of_neg hb] at h
  exact ⟨lt_of_le_of_lt (by linarith) hx.1, by linarith [hx.2]⟩

/-- **The line touches an interval with a positive probability.** -/
theorem Av_lt (hl : -2 < l) (hr : -2 < r) (hσ : σ.select l r < avoid 4) {t : ℝ} (ht : 1 < t) :
    ln l r (Av σ (-t) (-1)) < 1 := by
  have := ln_prob hl hr
  refine lt_of_le_of_ne prob_le_one fun e => ?_
  have h1 : ∀ s : ℚ, 0 < s → ∀ᵐ c ∂ln l r, c ∈ Av σ (s * -t) (s * -1) := fun s hs => by
    have h2 := (Av_scale (l := l) (r := r) (σ := σ) (-t) (-1) (s := (s : ℝ)) (by exact_mod_cast hs)).trans e
    exact (prob_compl_eq_zero_iff (meas_Av _ _ _)).2 h2
  have h2 : ∀ᵐ c ∂ln l r, ∀ s : ℚ, 0 < s → c ∈ Av σ (s * -t) (s * -1) := ae_all_iff.2 fun s =>
    ae_all_iff.2 fun hs => h1 s hs
  obtain ⟨c, h3, h4⟩ := (h2.and (ae_near4 hl hr σ hσ)).exists
  obtain ⟨x, hx, -, hxt⟩ := h4 1 one_pos
  have hx : 0 < σ.sign * x := hx
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show σ.sign * x / t < σ.sign * x from div_lt_self hx ht)
  have hs0 : (0 : ℝ) < s := lt_trans (by positivity) hs1
  refine disjoint_left.1 (h3 s (by exact_mod_cast hs0)) hxt ?_
  show -σ.sign * x ∈ Ioo ((s : ℝ) * -t) (s * -1)
  rw [div_lt_iff₀ (by linarith)] at hs1
  exact ⟨by linarith, by linarith⟩

/-! ### The points which stay in one arc -/

variable {T : Tr} {B : ℝ}

/-- The chart of a node in the coordinate of the left ray. -/
def clf (T : Tr) (σ : Side) (κ : Nd) (ω : Om) : SphereMap := cj σ (T.ch κ ω)

/-- Both points `p` and `q` belong to the boundary arc of the node. -/
def In (T : Tr) (σ : Side) (p q : ℝ) (κ : Nd) : Set Om :=
  {ω | ω ∈ T.ex κ ∧ ∃ a b : ℝ, a < 0 ∧ b < 0 ∧ rv (clf T σ κ ω) a = p ∧ rv (clf T σ κ ω) b = q}

/-- The charts of the node preserve the left ray. -/
def Kp (T : Tr) (σ : Side) (κ : Nd) : Prop := ∀ ω ∈ T.ex κ, Lft (clf T σ κ ω)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem meas_rv (h : T.Ok B) (σ : Side) (κ : Nd) {a : ℝ} (ha : a < 0) : Measurable fun ω => rv (clf T σ κ ω) a := by
  have h1 : Measurable fun ω => clf T σ κ ω (realPt a) := by
    have hz : ∀ n : ℕ, (a + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I : ℂ) ∈ H := fun n => by
      exact vert_mem a (by positivity)
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => clf T σ κ ω
      (IGBlueprint.pt (a + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I))) (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
    · obtain ⟨w, hw, e⟩ := fl_half σ ⟨_, hz n, rfl⟩
      show Measurable fun ω => fl σ (T.ch κ ω (fl σ (IGBlueprint.pt _)))
      rw [← e]
      exact (fl_cont σ).measurable.comp (h.mch κ w hw)
    · have hc : ContinuousWithinAt (clf T σ κ ω) (closure half) (realPt a) :=
        ((fl_cont σ).comp_continuousOn ((h.gd κ ω).cont.comp (fl_cont σ).continuousOn (fl_closed σ))) _
          (N5_3Fin.shore_subset (mem_shoreL ha.le))
      refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
        subset_closure ⟨_, hz n, rfl⟩⟩)
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      have h2 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h3 := (h2.mul_const Complex.I).const_add (a : ℂ)
      simpa using h3
  exact Complex.measurable_re.comp (N1_1.measurable_value.comp h1)

/-- The same with rational points. -/
theorem In_iff {p q : ℝ} (hpq : p < q) {κ : Nd} (hK : Kp T σ κ) (ω : Om) : ω ∈ In T σ p q κ ↔ ω ∈ T.ex κ ∧
    ∃ a b : ℚ, (a : ℝ) < 0 ∧ (b : ℝ) < 0 ∧ rv (clf T σ κ ω) a < p ∧ q < rv (clf T σ κ ω) b := by
  constructor
  · rintro ⟨hex, a, b, ha, hb, e1, e2⟩
    have hL := hK ω hex
    obtain ⟨a', h1⟩ := exists_rat_btwn (sub_one_lt a)
    obtain ⟨b', h2⟩ := exists_rat_btwn hb
    exact ⟨hex, a', b', h1.2.trans ha, h2.2, e1 ▸ (hL.lt h1.2 ha).1, e2 ▸ (hL.lt h2.1 h2.2).1⟩
  · rintro ⟨hex, a, b, ha, hb, h1, h2⟩
    have hL := hK ω hex
    have hab : (a : ℝ) < b := by
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h3 | h3
      · linarith [(hL.lt h3 ha).1]
      · rw [h3] at h2; linarith
    obtain ⟨x, hx, ex⟩ := hL.surj hab.le hb ⟨h1.le, by linarith⟩
    obtain ⟨y, hy, ey⟩ := hL.surj hab.le hb (s := q) ⟨by linarith, h2.le⟩
    exact ⟨hex, x, y, hx.2.trans_lt hb, hy.2.trans_lt hb, ex, ey⟩

theorem meas_In (h : T.Ok B) {p q : ℝ} (hpq : p < q) {κ : Nd} (hK : Kp T σ κ) :
    MeasurableSet (In T σ p q κ) := by
  have e : In T σ p q κ = T.ex κ ∩ ⋃ (a : ℚ) (b : ℚ) (_ : (a : ℝ) < 0 ∧ (b : ℝ) < 0),
      ({ω | rv (clf T σ κ ω) a < p} ∩ {ω | q < rv (clf T σ κ ω) b}) := by
    ext ω
    rw [In_iff hpq hK]
    simp only [mem_inter_iff, mem_iUnion, exists_prop, mem_ofPred_eq, and_assoc]
  rw [e]
  exact (h.mex κ).inter (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun hab =>
    (measurableSet_lt (meas_rv h σ κ hab.1) measurable_const).inter
      (measurableSet_lt measurable_const (meas_rv h σ κ hab.2)))

theorem cl_rs (κ : Nd) (ω : Om) : clf T σ κ (rs κ.length ω) = clf T σ κ ω := by
  unfold clf; rw [rs_ch T ω κ _ le_rfl]

theorem In_rs {p q : ℝ} (κ : Nd) (ω : Om) : rs κ.length ω ∈ In T σ p q κ ↔ ω ∈ In T σ p q κ := by
  unfold In
  simp only [mem_ofPred_eq, cl_rs, rs_ex T ω κ _ le_rfl]

end CriticalFK.P201
