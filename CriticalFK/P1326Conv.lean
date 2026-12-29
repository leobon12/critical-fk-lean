import CriticalFK.P1308Plan
import CriticalFK.P1208Limit

/-! P1326: a field on a fixed admissible window `U`, tested against directions which converge to the
projection of a test on the energy space of a random window `W ≤ U`, converges almost surely.
This is `P1208Conv` with tests of `U` in the place of plane tests. The choice of the directions
(`P1208.dir`, `P1208.sel`) is reused through the extension by zero. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N37_4Fin (lapT lapT_apply)
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped Real ENNReal NNReal InnerProductSpace
namespace CriticalFK.P1326
open S10 P1180 P1208 P1308

variable {U : Window}

/-- Extension by zero to the plane. -/
def pl (φ : Test U) : PlaneTest := testIncl U ⊤ φ

theorem coe_pl (φ : Test U) : (pl φ : ℂ → ℝ) = φ := coe_testIncl le_top φ

theorem pl_add (φ ψ : Test U) : pl (φ + ψ) = pl φ + pl ψ := map_add _ _ _
theorem pl_smul (a : ℝ) (φ : Test U) : pl (a • φ) = a • pl φ := map_smul _ _ _

/-- A test of `U` as a direction of the plane. -/
def dr (θ : Test U) : Dir := ⟨θ, θ.contDiff, θ.hasCompactSupport, fun _ _ => trivial⟩

theorem pl_lap (θ : Test U) : pl (lapT U θ) = lap (dr θ) := TestFunction.ext fun z => by
  rw [coe_pl, lapT_apply]; rfl

/-- The `k`-th direction, if it has its support in `U`. -/
def du (U : Window) (k : ℕ) : Test U := by
  classical
  exact if h : tsupport (dir k).1 ⊆ points U then
    ⟨(dir k).1, (dir k).2.1, (dir k).2.2.1, h⟩ else 0

theorem coe_du {k : ℕ} (h : tsupport (dir k).1 ⊆ points U) : (du U k : ℂ → ℝ) = (dir k).1 := by
  unfold du; rw [dite_eq_left h]; rfl

theorem dr_du {k : ℕ} (h : tsupport (dir k).1 ⊆ points U) : dr (du U k) = dir k :=
  Subtype.ext (coe_du h)

theorem dr_sub (a b : Test U) : dr (a - b) = dr a - dr b := rfl

theorem factor_eq (θ χ : Test U) (a : ℝ) : factor θ χ a = fac (dr θ) a (pl χ) := by
  unfold factor fac
  rw [coe_pl]; rfl

/-- All directions with support in the random window are fresh, on every recorded event. -/
structure FreshIn {Ω : Type} (𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (K : Ω → Fld U) (W : Ω → Window) : Prop where
  le : 𝒥 ≤ mΩ
  hK : Measurable K
  hW : Measurable[𝒥] W
  sub : ∀ᵐ ω ∂P, W ω ≤ U
  adm : ZBAdmissible U
  fresh : ∀ (θ : Test U) (S : Set Ω), MeasurableSet[𝒥] S →
    (∀ ω ∈ S, tsupport θ ⊆ points (W ω)) → DirectionOn P U K θ S

section One
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {K : Ω → Fld U}

/-- The size of one fresh direction. -/
theorem size (hK : Measurable K) {θ : Test U} {S : Set Ω} (h : DirectionOn P U K θ S) :
    ∫⁻ ω in S, ‖K ω (lapT U θ)‖ₑ ∂P = P S * (‖‖gd (dr θ)‖‖ₑ * gone) := by
  have hX : Measurable fun ω => K ω (lapT U θ) := (measurable_distOn_apply _).comp hK
  have hlaw : (P.restrict S).map (fun ω => K ω (lapT U θ)) =
      P S • gaussianReal 0 (Real.toNNReal (‖gd (dr θ)‖ ^ 2)) := by
    have : IsFiniteMeasure (P S • gaussianReal 0 (Real.toNNReal (‖gd (dr θ)‖ ^ 2))) :=
      Measure.smul_finite _ (measure_ne_top P S)
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop), charFun_apply_real,
      integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal]
    have h1 := h t 0
    rw [zero_add] at h1
    have e2 : ∫ ω in S, cis (K ω (t • lapT U θ)) ∂P =
        ∫ ω in S, Complex.exp (t * (K ω (lapT U θ) : ℝ) * Complex.I) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show cis _ = _
      rw [map_smul, smul_eq_mul]; unfold cis; push_cast; rfl
    have e3 : ∫ ω in S, cis (K ω 0) ∂P = ((P S).toReal : ℂ) := by
      simp [cis, Measure.real]
    have h2 : ∫ ω in S, cis (K ω (t • lapT U θ)) ∂P =
        factor θ 0 t * ∫ ω in S, cis (K ω 0) ∂P := h1
    rw [← e2, h2, e3]
    have e4 : factor θ 0 t = Complex.exp (t * (0 : ℝ) * Complex.I -
        ((‖gd (dr θ)‖ ^ 2).toNNReal : ℝ) * t ^ 2 / 2) := by
      unfold factor
      have : ∫ z, (0 : Test U) z * θ z = 0 := by simp
      have h3 : gradEnergy θ = gradEnergy (dr θ).1 := rfl
      rw [this, Real.coe_toNNReal _ (sq_nonneg _), norm_gd_sq, h3, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [e4, mul_comm]
    simp [Complex.real_smul]
  rw [← lintegral_map (f := fun x : ℝ => ‖x‖ₑ) (by fun_prop) hX, hlaw, lintegral_smul_measure,
    lintegral_gauss, smul_eq_mul]

end One

variable {Ω : Type} {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {K : Ω → Fld U} {W : Ω → Window}

/-- The field at the `n`-th direction chosen for `φ`. -/
def Dn (K : Ω → Fld U) (W : Ω → Window) (n : ℕ) (φ : Test U) (ω : Ω) : ℝ :=
  K ω (lapT U (du U (sel (pl φ) n (W ω))))

omit mΩ in
theorem measurable_Dn [mΩ : MeasurableSpace Ω] (hK : Measurable K) (hW : Measurable W) (n : ℕ)
    (φ : Test U) : Measurable (Dn K W n φ) := by
  have h : Measurable fun p : Ω × ℕ => K p.1 (lapT U (du U p.2)) :=
    measurable_from_prod_countable_left fun k =>
      (measurable_distOn_apply (lapT U (du U k))).comp hK
  exact h.comp (measurable_id.prodMk ((measurable_sel (pl φ) n).comp hW))

theorem FreshIn.meas_W (F : FreshIn 𝒥 P U K W) : Measurable W := F.hW.mono F.le le_rfl

theorem FreshIn.meas_Dn (F : FreshIn 𝒥 P U K W) (n : ℕ) (φ : Test U) :
    Measurable (Dn K W n φ) := measurable_Dn F.hK F.meas_W n φ

theorem FreshIn.admW (F : FreshIn 𝒥 P U K W) :
    ∀ᵐ ω ∂P, W ω ≤ U ∧ ZBAdmissible (W ω) :=
  F.sub.mono fun _ h => ⟨h, N26_1Fin.adm_mono F.adm h⟩

/-- The part of the field in the energy space of the window. -/
def Dlim (K : Ω → Fld U) (W : Ω → Window) (φ : Test U) (ω : Ω) : ℝ :=
  limUnder atTop fun n => Dn K W n φ ω

omit mΩ in
theorem measurable_Dlim [mΩ : MeasurableSpace Ω] (hK : Measurable K) (hW : Measurable W)
    (φ : Test U) : Measurable (Dlim K W φ) :=
  (StronglyMeasurable.limUnder fun n => (measurable_Dn hK hW n φ).stronglyMeasurable).measurable

theorem FreshIn.step [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) (φ : Test U) (n : ℕ) :
    ∫⁻ ω, edist (Dn K W n φ ω) (Dn K W (n + 1) φ ω) ∂P ≤
      P univ * (ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) * gone) := by
  let ρ : Ω → ℕ × ℕ := fun ω => (sel (pl φ) n (W ω), sel (pl φ) (n + 1) (W ω))
  have hρ𝒥 : Measurable[𝒥] ρ :=
    ((measurable_sel (pl φ) n).comp F.hW).prodMk ((measurable_sel (pl φ) (n + 1)).comp F.hW)
  have hρ : Measurable ρ := hρ𝒥.mono F.le le_rfl
  have hP : P univ = ∑' c, P (univ ∩ ρ ⁻¹' {c}) := by
    have := lint_pieces (P := P) hρ MeasurableSet.univ fun _ => 1
    simpa using this
  rw [← setLIntegral_univ, lint_pieces hρ MeasurableSet.univ, hP, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun c => ?_
  -- the part of the piece where both supports lie in the window
  let Q : Set Window := {V | (tsupport (dir c.1).1 ⊆ points V ∧ tsupport (dir c.2).1 ⊆ points V) ∧
    (tsupport (dir c.1).1 ⊆ points U ∧ tsupport (dir c.2).1 ⊆ points U) ∧
    ‖gd (dir c.2 - dir c.1)‖ ≤ 2 * (1 / 2 : ℝ) ^ n}
  have hQ : MeasurableSet Q :=
    ((meas_supp c.1).inter (meas_supp c.2)).inter (MeasurableSet.const _)
  let S : Set Ω := (univ ∩ ρ ⁻¹' {c}) ∩ W ⁻¹' Q
  have hS𝒥 : MeasurableSet[𝒥] S :=
    ((@MeasurableSet.univ _ 𝒥).inter (hρ𝒥 (measurableSet_singleton c))).inter (F.hW hQ)
  have hS := F.le _ hS𝒥
  have hae : (univ ∩ ρ ⁻¹' {c} : Set Ω) =ᵐ[P] S := by
    filter_upwards [F.admW] with ω hω
    refine propext ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    obtain ⟨hsU, hA⟩ := hω
    have hc : ρ ω = c := h.2
    obtain ⟨a1, a2⟩ := sel_dist hA (pl φ) n
    obtain ⟨b1, b2⟩ := sel_dist hA (pl φ) (n + 1)
    have h1 : sel (pl φ) n (W ω) = c.1 := congrArg Prod.fst hc
    have h2 : sel (pl φ) (n + 1) (W ω) = c.2 := congrArg Prod.snd hc
    rw [h1] at a1 a2
    rw [h2] at b1 b2
    refine ⟨⟨a1, b1⟩, ⟨a1.trans hsU, b1.trans hsU⟩, ?_⟩
    have e : gd (dir c.2 - dir c.1) =
        (rv (W ω) (pl φ) - gd (dir c.1)) - (rv (W ω) (pl φ) - gd (dir c.2)) := by
      rw [map_sub]; abel
    rw [e]
    have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    linarith [norm_sub_le (rv (W ω) (pl φ) - gd (dir c.1)) (rv (W ω) (pl φ) - gd (dir c.2))]
  rw [setLIntegral_congr hae, measure_congr hae]
  by_cases hne : S.Nonempty
  · obtain ⟨ω₀, h0⟩ := hne
    obtain ⟨u1, u2⟩ := h0.2.2.1
    have hsize := size F.hK (F.fresh (du U c.2 - du U c.1) S hS𝒥
      fun ω h => (tsupport_sub (du U c.2 : ℂ → ℝ) (du U c.1)).trans (by
        rw [coe_du u1, coe_du u2]; exact union_subset h.2.1.2 h.2.1.1))
    have e : ∫⁻ ω in S, edist (Dn K W n φ ω) (Dn K W (n + 1) φ ω) ∂P =
        ∫⁻ ω in S, ‖K ω (lapT U (du U c.2 - du U c.1))‖ₑ ∂P := by
      refine setLIntegral_congr_fun hS fun ω h => ?_
      have hc : ρ ω = c := h.1.2
      have h1 : sel (pl φ) n (W ω) = c.1 := congrArg Prod.fst hc
      have h2 : sel (pl φ) (n + 1) (W ω) = c.2 := congrArg Prod.snd hc
      show edist _ _ = _
      rw [edist_comm, edist_eq_enorm_sub, Dn, Dn, h1, h2, ← map_sub, map_sub (lapT U)]
    rw [e, hsize, dr_sub, dr_du u1, dr_du u2]
    gcongr
    rw [Real.enorm_eq_ofReal (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h0.2.2.2
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp

theorem FreshIn.lim [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) (φ : Test U) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Dn K W n φ ω) atTop (𝓝 (Dlim K W φ ω)) := by
  have hm : ∀ n, Measurable fun ω => edist (Dn K W n φ ω) (Dn K W (n + 1) φ ω) := fun n =>
    (F.meas_Dn n φ).edist (F.meas_Dn (n + 1) φ)
  have h1 : ∫⁻ ω, ∑' n, edist (Dn K W n φ ω) (Dn K W (n + 1) φ ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    have h2 : ∑' n : ℕ, P univ * (ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) * gone) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      refine ENNReal.mul_ne_top (measure_ne_top P _) (ENNReal.mul_ne_top ?_ gone_lt.ne)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_two.mul_left 2)]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top h2 (ENNReal.tsum_le_tsum fun n => F.step φ n)
  filter_upwards [ae_lt_top (Measurable.tsum hm) h1] with ω hω
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun n => le_rfl) hω.ne))

end CriticalFK.P1326
