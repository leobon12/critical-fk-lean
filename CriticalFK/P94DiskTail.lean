import CriticalFK.P94WholeTail
import CriticalFK.P05DiskCeiling
import CriticalFK.P56Covariance
import CriticalFK.P56Regularity
import CriticalFK.P57BrownianTilt
import CriticalFK.P58Ceilings

/-! The strict ceiling of S31 fails with exponentially small probability in its level. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal
open LQGMetric DFGPS
open IGBlueprint IGBlueprint.Lib.N76_1Fin
namespace CriticalFK.P94
open P05

/-- Equal laws of the sequences transfer an exponential tail of their upper envelope. -/
lemma ExpTail.of_law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℕ → ℝ} {Y : Ω' → ℕ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (he : P.map X = Q.map Y) (c : ℕ → ℝ)
    (hb : ExpTail Q (fun b => {ω | ∃ n, b < Y ω n - c n})) :
    ExpTail P (fun b => {ω | ∃ n, b < X ω n - c n}) := by
  obtain ⟨C, d, hC, hd, hb⟩ := hb
  refine ⟨C, d, hC, hd, fun b => ?_⟩
  have hE : MeasurableSet {f : ℕ → ℝ | ∃ n, b < f n - c n} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const ((measurable_pi_apply n).sub measurable_const)
  have h1 : P {ω | ∃ n, b < X ω n - c n} = P.map X {f : ℕ → ℝ | ∃ n, b < f n - c n} :=
    (Measure.map_apply hX hE).symm
  have h2 : Q {ω | ∃ n, b < Y ω n - c n} = Q.map Y {f : ℕ → ℝ | ∃ n, b < f n - c n} :=
    (Measure.map_apply hY hE).symm
  change P {ω | ∃ n, b < X ω n - c n} ≤ _
  rw [h1, he, ← h2]
  exact hb b

lemma ExpTail.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : ℝ → Set Ω}
    (hA : ExpTail P A) (h : ∀ b, B b ⊆ A b) : ExpTail P B := by
  obtain ⟨C, d, hC, hd, hb⟩ := hA
  exact ⟨C, d, hC, hd, fun b => (measure_mono (h b)).trans (hb b)⟩

/-- The circle averages at the coarse radius. -/
lemma coarse_tail {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ} (ha : S31.Admissible z r K t₀) :
    ExpTail (S01.diskLaw z r) (fun u => {g : Fld (S01.diskWindow z r) |
      ∃ t : K, u < |quantumCircle g t (Real.exp (-t₀))|}) := by
  let _ := P58.diskLaw_probability z r
  have : CompactSpace K := isCompact_iff_compactSpace.1 ha.2.1
  obtain ⟨hG, h0, -, -⟩ := P56.A1_ExactCovariance_of z r K t₀ ha
  have hG' : IsGaussianProcess (fun (t : K) (g : Fld (S01.diskWindow z r)) =>
      quantumCircle g t (Real.exp (-t₀))) (S01.diskLaw z r) :=
    hG.comp_right fun t : K => ((t, ⟨t₀, self_mem_Ici⟩) : K × Ici t₀)
  have hc : ∀ᵐ g ∂S01.diskLaw z r, Continuous (fun t : K =>
      quantumCircle (U := S01.diskWindow z r) g t (Real.exp (-t₀))) := by
    filter_upwards [(P56.A3_Regularity_of z r ha.1).2 K t₀ ha] with g hg
    exact hg.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun t => ⟨t.2, self_mem_Ici⟩)
  exact ExpTail.of_exp (gaussian_sup_tail (fun t => P57.measurable_circle _ _) hG'
    (fun t => (h0 t t.2 t₀ le_rfl).1) hc)

theorem ceiling_tail {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ} (ha : S31.Admissible z r K t₀) :
    ExpTail (S01.diskLaw z r)
      (fun b => (S31.ceiling (U := S01.diskWindow z r) K t₀ b)ᶜ) := by
  classical
  let _ := P58.diskLaw_probability z r
  by_cases hKn : K.Nonempty
  swap
  · have he : K = ∅ := not_nonempty_iff_eq_empty.1 hKn
    refine ⟨0, 1, le_rfl, one_pos, fun b => ?_⟩
    simp [S31.ceiling, he]
  let U := S01.diskWindow z r
  have hU : Bornology.IsBounded (points U) := isBounded_ball
  have hK := ha.2.1
  let R := Real.exp (-t₀)
  have hR : R ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _,
    Real.exp_lt_one_iff.2 (by linarith [ha.2.2.2.1])⟩
  have hKR : ∀ x ∈ K, closedBall x R ⊆ points U := fun x hx =>
    (closedBall_subset_closedBall (by linarith [hR.1] : R ≤ 2 * Real.exp (-t₀))).trans
      (ha.2.2.2.2 x hx)
  let T := K × Ioo (0 : ℝ) R
  have : Nonempty T := ⟨⟨⟨hKn.choose, hKn.choose_spec⟩,
    ⟨R / 2, by constructor <;> linarith [hR.1]⟩⟩⟩
  obtain ⟨v, hv⟩ := exists_dense_seq T
  have hh := P40.wholePlaneLaw_normalized
  obtain ⟨H, hH, hm⟩ := exists_measurable_circle_version hh.1
  have hgood := ae_circleGood_bounded U hU
  have hraw : ∀ᵐ g ∂gffLaw U 0, RawGood g := hgood.mono fun _ hg => hg.1
  let X : Fld U → ℕ → ℝ := fun g n =>
    quantumCircle g (v n).1 (v n).2 - quantumCircle g (v n).1 R
  let Y : _ → ℕ → ℝ := fun ω n => H (v n).2 (v n).1 ω - H R (v n).1 ω
  let c : ℕ → ℝ := fun n => 2 * Real.log (1 / ((v n).2 : ℝ))
  have hlaw : (gffLaw U 0).map X = S01.wholePlaneLaw.map Y :=
    dirichlet_increment_law hh.1 hH hm (zbAdmissible_of_isBounded hU) hraw
      (fun n => (v n).1) (fun n => (v n).2) (fun _ => R)
      (fun n => (v n).2.2.1) (fun n => (v n).2.2.2.le)
      (fun n => hKR _ (v n).1.2)
  have hq := IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U
  have hXm : Measurable X := measurable_pi_iff.2 fun n =>
    (hq.comp (measurable_id.prodMk (measurable_const (a := ((v n).1.val, (v n).2.val))))).sub
      (hq.comp (measurable_id.prodMk (measurable_const (a := ((v n).1.val, R)))))
  have hYm : Measurable Y := measurable_pi_iff.2 fun n =>
    (hm _ (v n).2.2.1 _).sub (hm R hR.1 _)
  have hYt : ExpTail S01.wholePlaneLaw (fun b => {ω | ∃ n, b < Y ω n - c n}) :=
    (whole_increment_tail hh hH hm hK hR.1).mono fun b ω ⟨n, hn⟩ =>
      ⟨_, (v n).1.2, _, ⟨(v n).2.2.1, (v n).2.2.2.trans hR.2⟩, hn⟩
  have hXt : ExpTail (S01.diskLaw z r) (fun b => {ω | ∃ n, b < X ω n - c n}) :=
    ExpTail.of_law_eq hXm hYm hlaw c hYt
  have hct := coarse_tail ha
  refine hXt.union hct (u := 1 / 2) (v := 1 / 3) (by norm_num) (by norm_num) fun b hb => ?_
  filter_upwards [hgood] with g hg hgc
  simp only [S31.ceiling, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hgc
  obtain ⟨x, hx, s, hs, hh⟩ := hgc
  by_cases hco : 1 / 3 * b < |quantumCircle g x R|
  · exact Or.inr ⟨⟨x, hx⟩, hco⟩
  left
  by_contra hn
  have hC : ∀ n, X g n - c n ≤ 1 / 2 * b := fun n => not_lt.1 fun h => hn ⟨n, h⟩
  have hco' := (le_abs_self _).trans (not_lt.1 hco)
  rcases eq_or_lt_of_le (show t₀ ≤ s from hs) with he | he
  · rw [← he] at hh
    change 2 * t₀ + b ≤ quantumCircle g x R at hh
    linarith [ha.2.2.2.1]
  · have hs' : Real.exp (-s) ∈ Ioo (0 : ℝ) R :=
      ⟨Real.exp_pos _, Real.exp_lt_exp.2 (neg_lt_neg he)⟩
    have hext := ceiling_of_dense hv (continuous_circle_increment hg hR.1 hKR)
      (continuous_circle_log_correction K R) hC (⟨x, hx⟩, ⟨Real.exp (-s), hs'⟩)
    change quantumCircle g x (Real.exp (-s)) - quantumCircle g x R -
      2 * Real.log (1 / Real.exp (-s)) ≤ _ at hext
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp] at hext
    change 2 * s + b ≤ quantumCircle g x (Real.exp (-s)) at hh
    linarith

end CriticalFK.P94
