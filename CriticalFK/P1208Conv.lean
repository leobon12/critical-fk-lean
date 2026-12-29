import CriticalFK.P1208Joint
import CriticalFK.P1208Dirs

/-! P1208: the field, tested against directions which converge to the projection of a test on the
energy space of a random window, converges almost surely. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open scoped Real ENNReal NNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

/-- All directions with support in the random window are fresh, on every recorded event. -/
structure FreshOn {Ω : Type} (𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (K : Ω → PlaneField) (G : Set Ω) (W : Ω → Window) : Prop where
  le : 𝒥 ≤ mΩ
  hK : Measurable K
  hG : MeasurableSet[𝒥] G
  hW : Measurable[𝒥] W
  adm : ∀ᵐ ω ∂P, ω ∈ G → ZBAdmissible (W ω)
  fresh : ∀ (θ : Dir) (S : Set Ω), MeasurableSet[𝒥] S → S ⊆ G →
    (∀ ω ∈ S, tsupport θ.1 ⊆ points (W ω)) → Fresh P K θ (S.indicator fun _ => 1)

/-- The first absolute moment of the standard Gaussian law. -/
def gone : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1

theorem gone_lt : gone < ⊤ :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)).2

theorem lintegral_gauss (c : ℝ) :
    ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 (Real.toNNReal (c ^ 2)) = ‖c‖ₑ * gone := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) c
  have e : (NNReal.mk (c ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = Real.toNNReal (c ^ 2) := by
    rw [mul_one]; exact (Real.toNNReal_of_nonneg (sq_nonneg c)).symm
  rw [mul_zero, e] at h
  rw [← h, lintegral_map (by fun_prop) (by fun_prop), gone, ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_congr fun x => enorm_mul c x

section One
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {K : Ω → PlaneField}

/-- The size of one fresh direction. -/
theorem fresh_size (hK : Measurable K) {θ : Dir} {S : Set Ω} (hS : MeasurableSet S)
    (h : Fresh P K θ (S.indicator fun _ => 1)) :
    ∫⁻ ω in S, ‖K ω (lap θ)‖ₑ ∂P = P S * (‖‖gd θ‖‖ₑ * gone) := by
  have hX : Measurable fun ω => K ω (lap θ) := (measurable_distOn_apply _).comp hK
  have hlaw : (P.restrict S).map (fun ω => K ω (lap θ)) =
      P S • gaussianReal 0 (Real.toNNReal (‖gd θ‖ ^ 2)) := by
    have : IsFiniteMeasure (P S • gaussianReal 0 (Real.toNNReal (‖gd θ‖ ^ 2))) :=
      Measure.smul_finite _ (measure_ne_top P S)
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop), charFun_apply_real,
      integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal]
    have h1 := h t 0
    have e1 : ∀ φ : PlaneTest, ∫ ω, S.indicator (fun _ => (1 : ℂ)) ω * cis (K ω φ) ∂P =
        ∫ ω in S, cis (K ω φ) ∂P := fun φ => by
      rw [← integral_indicator hS]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ S <;> simp [hω]
    rw [e1, e1, zero_add] at h1
    have e2 : ∫ ω in S, cis (K ω (t • lap θ)) ∂P =
        ∫ ω in S, Complex.exp (t * (K ω (lap θ) : ℝ) * Complex.I) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show cis _ = _
      rw [map_smul, smul_eq_mul]; unfold cis; push_cast; rfl
    have e3 : ∫ ω in S, cis (K ω 0) ∂P = ((P S).toReal : ℂ) := by
      simp [cis, Measure.real]
    rw [← e2, h1, e3]
    have e4 : fac θ t 0 = Complex.exp (t * (0 : ℝ) * Complex.I -
        ((‖gd θ‖ ^ 2).toNNReal : ℝ) * t ^ 2 / 2) := by
      unfold fac
      have : ∫ z, (0 : PlaneTest) z * θ.1 z = 0 := by simp
      rw [this, Real.coe_toNNReal _ (sq_nonneg _), norm_gd_sq, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [e4, mul_comm]
    simp [Complex.real_smul]
  rw [← lintegral_map (f := fun x : ℝ => ‖x‖ₑ) (by fun_prop) hX, hlaw, lintegral_smul_measure,
    lintegral_gauss, smul_eq_mul]

end One

variable {Ω : Type} {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {K : Ω → PlaneField} {G : Set Ω} {W : Ω → Window}

/-- The field at the `n`-th direction chosen for `φ`. -/
def Dn (K : Ω → PlaneField) (W : Ω → Window) (n : ℕ) (φ : PlaneTest) (ω : Ω) : ℝ :=
  K ω (lap (dir (sel φ n (W ω))))

theorem FreshOn.meas_ix (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) (n : ℕ) :
    Measurable[𝒥] fun ω => sel φ n (W ω) := (measurable_sel φ n).comp F.hW

omit mΩ in
theorem measurable_Dn [mΩ : MeasurableSpace Ω] (hK : Measurable K) (hW : Measurable W) (n : ℕ)
    (φ : PlaneTest) : Measurable (Dn K W n φ) := by
  have h : Measurable fun p : Ω × ℕ => K p.1 (lap (dir p.2)) :=
    measurable_from_prod_countable_left fun k => (measurable_distOn_apply (lap (dir k))).comp hK
  exact h.comp (measurable_id.prodMk ((measurable_sel φ n).comp hW))

theorem FreshOn.meas_Dn (F : FreshOn 𝒥 P K G W) (n : ℕ) (φ : PlaneTest) :
    Measurable (Dn K W n φ) := measurable_Dn F.hK (F.hW.mono F.le le_rfl) n φ

/-- The part of the field in the energy space of the window. -/
def Dlim (K : Ω → PlaneField) (W : Ω → Window) (φ : PlaneTest) (ω : Ω) : ℝ :=
  limUnder atTop fun n => Dn K W n φ ω

omit mΩ in
theorem measurable_Dlim [mΩ : MeasurableSpace Ω] (hK : Measurable K) (hW : Measurable W)
    (φ : PlaneTest) : Measurable (Dlim K W φ) :=
  (StronglyMeasurable.limUnder fun n => (measurable_Dn hK hW n φ).stronglyMeasurable).measurable

theorem lap_sub (a b : Dir) : lap (a - b) = lap a - lap b := by
  have h := cmTest_add (a - b).2 b.2 ((a - b) + b).2
  have h2 : lap (a - b + b) = lap (a - b) + lap b := h
  rw [sub_add_cancel] at h2
  exact (sub_eq_of_eq_add h2).symm

/-- Recorded countable partitions. -/
theorem lint_pieces {C : Type} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {ρ : Ω → C} (hρ : Measurable ρ) {B : Set Ω} (hB : MeasurableSet B) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω in B, f ω ∂P = ∑' c, ∫⁻ ω in B ∩ ρ ⁻¹' {c}, f ω ∂P := by
  have e : B = ⋃ c, B ∩ ρ ⁻¹' {c} := by ext ω; simp
  conv_lhs => rw [e]
  refine lintegral_iUnion (fun c => hB.inter (hρ (measurableSet_singleton c))) ?_ f
  intro c d hcd
  refine disjoint_left.2 fun ω h1 h2 => hcd ?_
  exact h1.2.symm.trans h2.2

theorem FreshOn.step [IsFiniteMeasure P] (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) (n : ℕ) :
    ∫⁻ ω in G, edist (Dn K W n φ ω) (Dn K W (n + 1) φ ω) ∂P ≤
      P G * (ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) * gone) := by
  let ρ : Ω → ℕ × ℕ := fun ω => (sel φ n (W ω), sel φ (n + 1) (W ω))
  have hρ𝒥 : Measurable[𝒥] ρ := (F.meas_ix φ n).prodMk (F.meas_ix φ (n + 1))
  have hρ : Measurable ρ := hρ𝒥.mono F.le le_rfl
  have hGm := F.le _ F.hG
  have hP : P G = ∑' c, P (G ∩ ρ ⁻¹' {c}) := by
    have := lint_pieces (P := P) hρ hGm fun _ => 1
    simpa using this
  rw [lint_pieces hρ hGm, hP, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun c => ?_
  -- the part of the piece where both supports lie in the window
  let Q : Set Window := {V | (tsupport (dir c.1).1 ⊆ points V ∧ tsupport (dir c.2).1 ⊆ points V) ∧
    ‖gd (dir c.2 - dir c.1)‖ ≤ 2 * (1 / 2 : ℝ) ^ n}
  have hQ : MeasurableSet Q :=
    ((meas_supp c.1).inter (meas_supp c.2)).inter (MeasurableSet.const _)
  let S : Set Ω := (G ∩ ρ ⁻¹' {c}) ∩ W ⁻¹' Q
  have hS𝒥 : MeasurableSet[𝒥] S :=
    (F.hG.inter (hρ𝒥 (measurableSet_singleton c))).inter (F.hW hQ)
  have hS := F.le _ hS𝒥
  have hae : (G ∩ ρ ⁻¹' {c} : Set Ω) =ᵐ[P] S := by
    filter_upwards [F.adm] with ω hω
    refine propext ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    have hA := hω h.1
    have hc : ρ ω = c := h.2
    obtain ⟨a1, a2⟩ := sel_dist hA φ n
    obtain ⟨b1, b2⟩ := sel_dist hA φ (n + 1)
    have h1 : sel φ n (W ω) = c.1 := congrArg Prod.fst hc
    have h2 : sel φ (n + 1) (W ω) = c.2 := congrArg Prod.snd hc
    rw [h1] at a1 a2
    rw [h2] at b1 b2
    refine ⟨⟨a1, b1⟩, ?_⟩
    have e : gd (dir c.2 - dir c.1) = (rv (W ω) φ - gd (dir c.1)) - (rv (W ω) φ - gd (dir c.2)) := by
      rw [map_sub]; abel
    rw [e]
    have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    linarith [norm_sub_le (rv (W ω) φ - gd (dir c.1)) (rv (W ω) φ - gd (dir c.2))]
  rw [setLIntegral_congr hae, measure_congr hae]
  by_cases hne : S.Nonempty
  · obtain ⟨ω₀, h0⟩ := hne
    have hsize := fresh_size F.hK hS (F.fresh (dir c.2 - dir c.1) S hS𝒥 (fun ω h => h.1.1)
      fun ω h => (tsupport_sub (dir c.2).1 (dir c.1).1).trans
        (union_subset h.2.1.2 h.2.1.1))
    have e : ∫⁻ ω in S, edist (Dn K W n φ ω) (Dn K W (n + 1) φ ω) ∂P =
        ∫⁻ ω in S, ‖K ω (lap (dir c.2 - dir c.1))‖ₑ ∂P := by
      refine setLIntegral_congr_fun hS fun ω h => ?_
      have hc : ρ ω = c := h.1.2
      have h1 : sel φ n (W ω) = c.1 := congrArg Prod.fst hc
      have h2 : sel φ (n + 1) (W ω) = c.2 := congrArg Prod.snd hc
      show edist _ _ = _
      rw [edist_comm, edist_eq_enorm_sub, Dn, Dn, h1, h2, ← map_sub, lap_sub]
    rw [e, hsize]
    gcongr
    rw [Real.enorm_eq_ofReal (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h0.2.2
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp

theorem FreshOn.lim [IsFiniteMeasure P] (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) :
    ∀ᵐ ω ∂P, ω ∈ G → Tendsto (fun n => Dn K W n φ ω) atTop (𝓝 (Dlim K W φ ω)) := by
  have hGm := F.le _ F.hG
  have hm : ∀ n, Measurable fun ω => edist (Dn K W n φ ω) (Dn K W (n + 1) φ ω) := fun n =>
    (F.meas_Dn n φ).edist (F.meas_Dn (n + 1) φ)
  have h1 : ∫⁻ ω in G, ∑' n, edist (Dn K W n φ ω) (Dn K W (n + 1) φ ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    have h2 : ∑' n : ℕ, P G * (ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) * gone) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      refine ENNReal.mul_ne_top (measure_ne_top P G) (ENNReal.mul_ne_top ?_ gone_lt.ne)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_two.mul_left 2)]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top h2 (ENNReal.tsum_le_tsum fun n => F.step φ n)
  have h3 := ae_lt_top (Measurable.tsum hm) h1
  refine (ae_restrict_iff' hGm).1 ?_
  filter_upwards [h3] with ω hω
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun n => le_rfl) hω.ne))

end CriticalFK.P1208
