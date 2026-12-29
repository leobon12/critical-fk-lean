import CriticalFK.P201EvP

/-! P201: the event that the line of a node goes far away from a boundary ray, in the picture in the disc. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed
open CriticalFK.P25.Tr (rs)

/-- The chart in the disc, up to the boundary. -/
def Gb (f : SphereMap) (z : ℂ) : ℂ := cayley (f (IGBlueprint.pt z))

theorem pt_cl {z : ℂ} (h : 0 ≤ z.im) : IGBlueprint.pt z ∈ closure half := by
  have : z ∈ closure H := by
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; exact h
  exact mem_closure_image OnePoint.continuous_coe.continuousAt this

theorem Gb_cont {f : SphereMap} (hf : Gd f) : ContinuousOn (Gb f) {z : ℂ | 0 ≤ z.im} :=
  MoT.S26TR7.continuousOn_cayley.comp
    (hf.cont.comp OnePoint.continuous_coe.continuousOn fun _ hz => pt_cl hz) fun _ hz => maps_cl hf (pt_cl hz)

theorem H_sub_cl : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => by
  have h : 0 < z.im := hz
  exact h.le

theorem Gb_eq {f : SphereMap} (hf : Gd f) : EqOn (Gb f) (Fn f) H := fun _ hz => (Fn_eq hf hz).symm

theorem Gb_real {f : SphereMap} (hf : Gd f) : Continuous fun u : ℝ => Gb f u :=
  (Gb_cont hf).comp_continuous Complex.continuous_ofReal fun u => by simp

variable {T : Tr} {τ : Nd → Ty} {B : ℝ}

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem mch_cl (h : T.Ok B) (ν : Nd) {x : Sph} (hx : x ∈ closure half) : Measurable fun ω => T.ch ν ω x := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => T.ch ν ω (u n)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => ?_)
  · obtain ⟨z, hz, e⟩ := hu n
    simp only [← e]
    exact h.mch ν z hz
  · exact ((h.gd ν ω).cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun n => subset_closure (hu n)⟩)

/-- The line of the node goes to a point which is far from the ray on the side `σ`. -/
def FarE (T : Tr) (σ : Side) (ρ : ℝ) (ω : Om) (ν : Nd) : Prop :=
  ∃ w ∈ Lp (ω ν), ∀ u : ℝ, 0 < σ.sign * u → ρ ≤ ‖Gb (T.ch ν ω) w - Gb (T.ch ν ω) u‖

variable {α C l r : ℝ}

theorem far_le (hE : Est α C) (h : T.Ok B) {ν : Nd} (hw : Wt l r) (hlaw : (T.S ν).law = ln l r) (σ : Side)
    {ρ : ℝ} (hρ : 0 < ρ) :
    T.P {ω | ω ∈ T.ex ν ∧ FarE T σ ρ ω ν} ≤ ENNReal.ofReal (Kf α C / (ρ / 2) ^ 2) * ∫⁻ ω, ar T ν ω ∂T.P := by
  have hs' := sub_ok h ν
  have hprs := fun κ => (hs' κ).prob
  obtain ⟨s, hs, -⟩ := exists_dq I_mem_H
  have hGm : ∀ z : ℂ, 0 ≤ z.im → Measurable fun ω => Gb (T.ch ν ω) z := fun z hz =>
    MoT.S26TR7.measurable_cayley.comp (mch_cl h ν (pt_cl hz))
  have hreal : ∀ u : ℝ, 0 ≤ (u : ℂ).im := fun u => by simp
  let Q : ℕ → ℕ → Set Om := fun i j => {ω | 2 / ((j : ℝ) + 1) < (s i).im ∧ ∀ k, dist (s k) (s i) < 2 / ((j : ℝ) + 1) →
    ∀ q : ℚ, 0 < σ.sign * q → ρ / 2 ≤ ‖Gb (T.ch ν ω) (s k) - Gb (T.ch ν ω) (q : ℝ)‖}
  have hQ : ∀ i j, MeasurableSet (Q i j) := fun i j => by
    have e : Q i j = {_ω | 2 / ((j : ℝ) + 1) < (s i).im} ∩ ⋂ (k : ℕ) (_ : dist (s k) (s i) < 2 / ((j : ℝ) + 1)) (q : ℚ)
        (_ : 0 < σ.sign * (q : ℝ)), {ω | ρ / 2 ≤ ‖Gb (T.ch ν ω) (s k) - Gb (T.ch ν ω) (q : ℝ)‖} := by
      ext ω; simp only [Q, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const ((hGm _ (le_of_lt (hs.mem k))).sub (hGm _ (hreal q))).norm)
  set M : Set (Om × Om) := ⋃ (i : ℕ) (j : ℕ), (Prod.fst ⁻¹' Q i j ∩
    Prod.snd ⁻¹' {ω' | (closedBall (s i) (1 / ((j : ℝ) + 1)) ∩ (ω' []).finiteTrace).Nonempty}) with hMd
  have hM0 : ∀ (z : ℂ) (δ : ℝ), MeasurableSet {ω' : Om | (closedBall z δ ∩ (ω' []).finiteTrace).Nonempty} :=
    fun z δ => by
      have hS := meas_hits z δ
      set S := {c : Curve | (closedBall z δ ∩ c.finiteTrace).Nonempty} with hSd
      have h1 : MeasurableSet ((fun ω' : Om => ω' []) ⁻¹' S) := measurable_pi_apply ([] : Nd) hS
      exact h1
  have hM : MeasurableSet M := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (measurable_fst (hQ i j)).inter (measurable_snd (hM0 _ _))
  have him : ∀ z w : ℂ, z.im - dist w z ≤ w.im := fun z w => by
    have h3 := (Complex.abs_im_le_norm (w - z)).trans (le_of_eq (dist_eq_norm _ _).symm)
    rw [Complex.sub_im, abs_le] at h3
    linarith [h3.1]
  refine le_trans (measure_mono ?_) (node_int h ν hM ENNReal.ofReal_ne_top fun ω _ => ?_)
  · rintro ω ⟨hex, w, hwL, hfar⟩
    refine ⟨hex, ?_⟩
    have hG := h.gd ν ω
    have hcH : ContinuousOn (Gb (T.ch ν ω)) H := (Gb_cont hG).mono H_sub_cl
    have hO : IsOpen (H ∩ {z | ‖Gb (T.ch ν ω) z - Gb (T.ch ν ω) w‖ < ρ / 2}) :=
      ((hcH.sub continuousOn_const).norm).isOpen_inter_preimage QuantumZipper.isOpen_H isOpen_Iio
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO w ⟨hwL.1, by show ‖_‖ < _; rw [sub_self, norm_zero]; linarith⟩
    have hw0 : 0 < w.im := hwL.1
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < min (ε / 3) (w.im / 3) from lt_min (by linarith) (by linarith))
    obtain ⟨j1, j2⟩ := lt_min_iff.1 hj
    have hj0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have h2j : 2 / ((j : ℝ) + 1) = 2 * (1 / ((j : ℝ) + 1)) := by ring
    obtain ⟨i, hi⟩ := hs.dense (H ∩ ball w (1 / ((j : ℝ) + 1))) (QuantumZipper.isOpen_H.inter isOpen_ball)
      inter_subset_left ⟨w, hwL.1, mem_ball_self hj0⟩
    have hi2 := mem_ball.1 hi.2
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ⟨?_, fun k hk q hq => ?_⟩, w, ?_, ?_⟩⟩
    · rw [h2j]; linarith [him w (s i)]
    · have h5 := (hb (mem_ball.2 (show dist (s k) w < ε by linarith [dist_triangle (s k) (s i) w]))).2
      have h5 : ‖Gb (T.ch ν ω) (s k) - Gb (T.ch ν ω) w‖ < ρ / 2 := h5
      show ρ / 2 ≤ ‖Gb (T.ch ν (rs ν.length ω)) (s k) - Gb (T.ch ν (rs ν.length ω)) (q : ℝ)‖
      rw [rs_ch T ω ν _ le_rfl]
      have h6 := hfar q hq
      have h7 := norm_sub_le_norm_sub_add_norm_sub (Gb (T.ch ν ω) w) (Gb (T.ch ν ω) (s k)) (Gb (T.ch ν ω) (q : ℝ))
      have h8 := norm_sub_rev (Gb (T.ch ν ω) w) (Gb (T.ch ν ω) (s k))
      linarith
    · rw [mem_closedBall, dist_comm]; exact hi2.le
    · exact hwL.2
  · have hG := h.gd ν ω
    rw [← Fn_area hG, ← (Gb_eq hG).image_eq]
    have hp := far_prob hE hw (F := Gb (T.ch ν ω)) ((Fn_diff hG).congr (Gb_eq hG)) ((Fn_inj hG).congr (Gb_eq hG).symm)
      (s := σ.sign) (by cases σ <;> simp [Side.sign]) (fun u _ => (Gb_cont hG _ (hreal u)).mono fun z hz => by
        rcases hz with rfl | hz
        · exact hreal u
        · exact H_sub_cl hz) (by positivity : 0 < ρ / 2)
    have hmp : MeasurePreserving (fun ω' : Om => ω' []) (sub T ν).P (ln l r) := by
      rw [← hlaw]
      exact measurePreserving_eval_infinitePi (fun κ => ((sub T ν).S κ).law) []
    refine le_trans (measure_mono fun ω' hω' => ?_) ((hmp.measure_preimage_le _).trans hp)
    obtain ⟨i, hω'⟩ := mem_iUnion.1 hω'
    obtain ⟨j, ⟨h1, h2⟩, w, hw1, hw2⟩ := mem_iUnion.1 hω'
    have hj0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have h2j : 2 / ((j : ℝ) + 1) = 2 * (1 / ((j : ℝ) + 1)) := by ring
    rw [mem_closedBall] at hw1
    have hwH : w ∈ H := by
      show 0 < w.im
      rw [h2j] at h1; linarith [him (s i) w]
    refine ⟨w, ⟨hwH, hw2⟩, fun u hu => ?_⟩
    have hq : ∀ q : ℚ, 0 < σ.sign * (q : ℝ) → ρ / 2 ≤ ‖Gb (T.ch ν ω) w - Gb (T.ch ν ω) (q : ℝ)‖ := fun q hq => by
      by_contra hcon
      have hcH : ContinuousOn (Gb (T.ch ν ω)) H := (Gb_cont hG).mono H_sub_cl
      have hO : IsOpen (H ∩ {z | ‖Gb (T.ch ν ω) z - Gb (T.ch ν ω) (q : ℝ)‖ < ρ / 2}) :=
        ((hcH.sub continuousOn_const).norm).isOpen_inter_preimage QuantumZipper.isOpen_H isOpen_Iio
      obtain ⟨k, k1, k2⟩ := hs.dense _ (hO.inter (isOpen_ball (x := s i) (ε := 2 / ((j : ℝ) + 1))))
        (inter_subset_left.trans inter_subset_left) ⟨w, ⟨hwH, not_le.1 hcon⟩, mem_ball.2 (by rw [h2j]; linarith)⟩
      exact absurd (h2 k (mem_ball.1 k2) q hq) (not_le.2 k1.2)
    by_contra hcon
    have hOu : IsOpen ({v : ℝ | 0 < σ.sign * v} ∩ {v : ℝ | ‖Gb (T.ch ν ω) w - Gb (T.ch ν ω) v‖ < ρ / 2}) :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
        (isOpen_lt (continuous_const.sub (Gb_real hG)).norm continuous_const)
    obtain ⟨q, hq1, hq2⟩ := Rat.denseRange_cast.exists_mem_open hOu ⟨u, hu, not_le.1 hcon⟩
    exact absurd (hq q hq1) (not_le.2 hq2)

end CriticalFK.P201
