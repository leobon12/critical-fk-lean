import CriticalFK.P93Copies
import CriticalFK.S04Statements2

/-! The field with a controlled correction: its law, and the comparison of
its boundary mass with that of the reflected field alone. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.S03A9A
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {x r : ℝ}
  {Z : Ω → Fld (ballW x r)} {u : Ω → ℂ → ℝ}

/-- The hypothesis on the correction in Lemma 4.1. -/
def Controlled (P : Measure Ω) (x r : ℝ) (u : Ω → ℂ → ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im} →
    S04.ControlledCorrection P K u

/-- The corrected field of Lemma 4.1. -/
def corr (x r : ℝ) (Z : Ω → Fld (ballW x r)) (u : Ω → ℂ → ℝ) (ω : Ω) : Fld (halfBallW x r) :=
  S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u ω)

theorem closed_half (x r : ℝ) : points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r)) ⊆
    Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im} := by
  rintro z (hz | ⟨t, ht, rfl⟩)
  · exact ⟨hz.1, (show 0 < z.im from hz.2).le⟩
  · exact ⟨real_ball.2 ht, by simp⟩

theorem Controlled.cont (hr : 0 < r) (hu : Controlled P x r u) :
    ∀ᵐ ω ∂P, ContinuousOn (u ω) (points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r))) := by
  let K : ℕ → Set ℂ := fun n => Metric.closedBall (x : ℂ) (r - r / (n + 2)) ∩ {z | 0 ≤ z.im}
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have h1 : ∀ n, ∀ᵐ ω ∂P, ContinuousOn (u ω) (K n) := fun n =>
    (hu (K n) ((isCompact_closedBall _ _).inter_right hcl) (inter_subset_inter_left _
      (Metric.closedBall_subset_ball (sub_lt_self r (by positivity))))).2.1
  filter_upwards [ae_all_iff.2 h1] with ω hω
  refine ContinuousOn.mono (fun z hz => ?_) (closed_half x r)
  have h2 : 0 < r - dist z x := sub_pos.2 hz.1
  obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist z x))
  have h3 : dist z x < r - r / (n + 2) := by
    have : r / ((n : ℝ) + 2) < r - dist z x := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ h2] at hn
      nlinarith
    linarith
  refine (hω n z ⟨h3.le, hz.2⟩).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨Metric.ball (x : ℂ) (r - r / (n + 2)), Metric.isOpen_ball, h3, ?_⟩
  exact fun w hw => ⟨Metric.ball_subset_closedBall hw.1, hw.2.2⟩

theorem Controlled.meas (hu : Controlled P x r u) (z : ℂ) : Measurable fun ω => u ω z :=
  (hu ∅ isCompact_empty (empty_subset _)).1.comp (measurable_id.prodMk measurable_const)

theorem corr_loc (hr : 0 < r) (hZ : GFF P Z fun _ => 0) (hu : Controlled P x r u) :
    AEMeasurable (corr x r Z u) P ∧
      LocGFFEdge (halfBallW x r) (Ioo (x - r) (x + r)) (P.map (corr x r Z u)) := by
  have := (S03S2.gff_iff_zb.1 hZ).1
  have hm := (meas_even hZ).aemeasurable (μ := P)
  refine ⟨?_, S03S2.locGFFEdge_add isOpen_Ioo hm hu.meas (hu.cont hr) (loc_even hZ)⟩
  obtain ⟨u', h1, h2, h3⟩ := S03S2.fix_ae hu.meas
    ((hu.cont hr).mono fun ω h => h.mono subset_union_left)
  exact (S03S2.aem_add hm h1 h2).congr (h3.mono fun ω h => by simp only [corr, h])

/-- `sup |u|` on a real interval. -/
def sup (a b : ℝ) (v : ℂ → ℝ) : ℝ := S04.compactSup (onLine (Icc a b)) v

theorem line_compact (a b : ℝ) : IsCompact (onLine (Icc a b)) :=
  isCompact_Icc.image Complex.continuous_ofReal

theorem line_in {a b : ℝ} (h : Icc a b ⊆ Ioo (x - r) (x + r)) :
    onLine (Icc a b) ⊆ Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im} :=
  (image_mono h).trans (subset_union_right.trans (closed_half x r))

theorem le_sup {a b t : ℝ} {v : ℂ → ℝ} (hv : ContinuousOn v (onLine (Icc a b))) (ht : t ∈ Icc a b) :
    |v t| ≤ sup a b v :=
  le_csSup ((line_compact a b).image_of_continuousOn hv.abs).bddAbove ⟨t, mem_image_of_mem _ ht, rfl⟩

/-- Densities bounded above. -/
theorem dens_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {A : Set X} (hA : MeasurableSet A)
    {f : X → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ x ∈ A, f x ≤ a) : ν.withDensity f A ≤ a * ν A := by
  rw [withDensity_apply _ hA, ← setLIntegral_const]
  exact setLIntegral_mono' hA h

/-- Weyl comparison on an edge, for any field in the good set. -/
theorem weyl_bounds {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {h : Fld U} (hh : Sk03.EdgeGood γ I h) {v : ℂ → ℝ} (hv : ContinuousOn v (points U ∪ onLine I))
    {J : Set ℝ} (hJ : MeasurableSet J) {M : ℝ} (hM : ∀ t ∈ J, |v (t : ℂ)| ≤ M) :
    ENNReal.ofReal (Real.exp (-M)) * S04.boundaryBelow γ I h J ≤
        S04.boundaryBelow γ I (h + regular U v) J ∧
      S04.boundaryBelow γ I (h + regular U v) J ≤
        ENNReal.ofReal (Real.exp M) * S04.boundaryBelow γ I h J := by
  have e : ∀ k : Fld U, S04.boundaryBelow γ I k J = (ENNReal.ofReal (S04.gap γ))⁻¹ * edgeLen γ I k J :=
    fun _ => rfl
  have hb : ∀ t ∈ J, |γ / 2 * v t| ≤ M := fun t ht => by
    rw [abs_mul, abs_of_pos (by linarith [hγ.1])]
    have := abs_nonneg (v t)
    nlinarith [hM t ht, hγ.1, hγ.2]
  rw [e, e, edge_add hI hh hv]
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_right (dens_ge hJ fun t ht =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (hb t ht)).1)) _
  · rw [mul_left_comm]
    exact mul_le_mul_right (dens_le hJ fun t ht =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (hb t ht)).2)) _

theorem corr_bounds (hr : 0 < r) (hZ : GFF P Z fun _ => 0) (hu : Controlled P x r u) {γ : ℝ}
    (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (hab : Icc a b ⊆ Ioo (x - r) (x + r)) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJab : J ⊆ Icc a b) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-sup a b (u ω))) * mass γ x r (Z ω) J ≤
        S04.boundaryBelow γ (Ioo (x - r) (x + r)) (corr x r Z u ω) J ∧
      S04.boundaryBelow γ (Ioo (x - r) (x + r)) (corr x r Z u ω) J ≤
        ENNReal.ofReal (Real.exp (sup a b (u ω))) * mass γ x r (Z ω) J := by
  filter_upwards [ae_edge hγ hZ, hu.cont hr] with ω h1 h2
  exact weyl_bounds hγ (flat_half x r) h1 h2 hJ fun t ht =>
    le_sup (h2.mono ((image_mono hab).trans subset_union_right)) (hJab ht)

theorem sup_moment (hu : Controlled P x r u) {a b : ℝ} (hab : Icc a b ⊆ Ioo (x - r) (x + r))
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (q * sup a b (u ω))) ∂P < ⊤ :=
  (hu _ (line_compact a b) (line_in hab)).2.2 q hq

/-- Moments of the reference law on any space. -/
theorem mass_law (hZ : GFF P Z fun _ => 0) (γ : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) (s : ℝ) :
    ∫⁻ ω, mass γ x r (Z ω) J ^ s ∂P = ∫⁻ T, mass γ x r T J ^ s ∂law x r := by
  obtain ⟨hP, hz⟩ := S03S2.gff_iff_zb.1 hZ
  have he : law x r = P.map Z :=
    (Lib.N25_2.map_eq_gffLaw_zero (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz).symm
  rw [he, lintegral_map ((measurable_mass γ x r hJ).pow_const s) hz.measurable]

theorem measurable_massZ (hZ : GFF P Z fun _ => 0) (γ : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable fun ω => mass γ x r (Z ω) J :=
  (measurable_mass γ x r hJ).comp (S03S2.gff_iff_zb.1 hZ).2.measurable

end CriticalFK.P93
