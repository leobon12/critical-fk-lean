import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! Weak convergence on a product of two separable metrizable spaces from tests φ(x) ψ(y).
No tightness and no completeness is needed. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1299

/-- Continuous functions with values in [0,1]. -/
def Unit01 {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  Continuous f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem Unit01.mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Unit01 f)
    (hg : Unit01 g) : Unit01 fun x => f x * g x :=
  ⟨hf.1.mul hg.1, fun x => ⟨mul_nonneg (hf.2 x).1 (hg.2 x).1,
    (mul_le_of_le_one_left (hg.2 x).1 (hf.2 x).2).trans (hg.2 x).2⟩⟩

theorem Unit01.one_sub {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Unit01 f) :
    Unit01 fun x => 1 - f x :=
  ⟨continuous_const.sub hf.1, fun x => ⟨by linarith [(hf.2 x).2], by linarith [(hf.2 x).1]⟩⟩

theorem unit01_const {X : Type*} [TopologicalSpace X] : Unit01 fun _ : X => (1:ℝ) :=
  ⟨continuous_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

theorem unit01_zero {X : Type*} [TopologicalSpace X] : Unit01 fun _ : X => (0:ℝ) :=
  ⟨continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩

theorem Unit01.integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : Unit01 f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := Integrable.of_bound hf.1.measurable.aestronglyMeasurable 1
  (.of_forall fun x => by rw [Real.norm_of_nonneg (hf.2 x).1]; exact (hf.2 x).2)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The product of the factors 1 - φ ψ. -/
def rest (T : ℕ → (X → ℝ) × (Y → ℝ)) : ℕ → X × Y → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun p => rest T n p * (1 - (T n).1 p.1 * (T n).2 p.2)

theorem rest_unit {T : ℕ → (X → ℝ) × (Y → ℝ)} (hT : ∀ n, Unit01 (T n).1 ∧ Unit01 (T n).2) :
    ∀ n, Unit01 (rest T n)
  | 0 => unit01_const
  | n + 1 => (rest_unit hT n).mul (Unit01.one_sub (Unit01.mul
      ⟨(hT n).1.1.comp continuous_fst, fun p => (hT n).1.2 p.1⟩
      ⟨(hT n).2.1.comp continuous_snd, fun p => (hT n).2.2 p.2⟩))

variable [MeasurableSpace X] [MeasurableSpace Y] [SecondCountableTopology X]
  [SecondCountableTopology Y] [BorelSpace X] [BorelSpace Y]
  {μ : ℕ → Measure (X × Y)} {ν : Measure (X × Y)}

theorem rest_limit [∀ j, IsFiniteMeasure (μ j)] [IsFiniteMeasure ν]
    (h : ∀ (φ : X → ℝ) (ψ : Y → ℝ), Unit01 φ → Unit01 ψ →
      Tendsto (fun j => ∫ p, φ p.1 * ψ p.2 ∂μ j) atTop (𝓝 (∫ p, φ p.1 * ψ p.2 ∂ν)))
    {T : ℕ → (X → ℝ) × (Y → ℝ)} (hT : ∀ n, Unit01 (T n).1 ∧ Unit01 (T n).2) (n : ℕ) :
    ∀ (φ : X → ℝ) (ψ : Y → ℝ), Unit01 φ → Unit01 ψ →
      Tendsto (fun j => ∫ p, rest T n p * (φ p.1 * ψ p.2) ∂μ j) atTop
        (𝓝 (∫ p, rest T n p * (φ p.1 * ψ p.2) ∂ν)) := by
  induction n with
  | zero => intro φ ψ hφ hψ; simpa [rest] using h φ ψ hφ hψ
  | succ n ih =>
    intro φ ψ hφ hψ
    have a := (ih φ ψ hφ hψ).sub (ih (fun x => (T n).1 x * φ x) (fun y => (T n).2 y * ψ y)
      ((hT n).1.mul hφ) ((hT n).2.mul hψ))
    have up : ∀ {φ : X → ℝ} {ψ : Y → ℝ}, Unit01 φ → Unit01 ψ →
        Unit01 fun p : X × Y => rest T n p * (φ p.1 * ψ p.2) := fun hφ hψ =>
      (rest_unit hT n).mul (Unit01.mul ⟨hφ.1.comp continuous_fst, fun p => hφ.2 p.1⟩
        ⟨hψ.1.comp continuous_snd, fun p => hψ.2 p.2⟩)
    have e : ∀ m : Measure (X × Y), IsFiniteMeasure m →
        ∫ p, rest T (n+1) p * (φ p.1 * ψ p.2) ∂m = ∫ p, rest T n p * (φ p.1 * ψ p.2) ∂m -
          ∫ p, rest T n p * ((T n).1 p.1 * φ p.1 * ((T n).2 p.2 * ψ p.2)) ∂m := by
      intro m hm
      rw [← integral_sub ((up hφ hψ).integrable m)
        ((up ((hT n).1.mul hφ) ((hT n).2.mul hψ)).integrable m)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [rest]
      ring
    rw [e ν inferInstance]
    exact a.congr fun j => (e (μ j) inferInstance).symm

/-- An open set is the increasing union of the sets where a continuous function is 1. -/
theorem open_tests {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] {U : Set X}
    (hU : IsOpen U) : ∃ f : ℕ → X → ℝ, (∀ k, Unit01 (f k)) ∧ (∀ k, ∀ x ∉ U, f k x = 0) ∧
      ∀ x ∈ U, ∃ k, f k x = 1 := by
  let _ := pseudoMetrizableSpacePseudoMetric X
  by_cases hne : (Uᶜ).Nonempty
  · refine ⟨fun k x => min 1 (k * Metric.infDist x Uᶜ), fun k => ⟨?_, fun x => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · exact continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
    · exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg)
    · exact min_le_left _ _
    · intro k x hx
      simp [Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)]
    · intro x hx
      have hp : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun hn => hn hx)
      obtain ⟨k, hk⟩ := exists_nat_gt (Metric.infDist x Uᶜ)⁻¹
      refine ⟨k, min_eq_left ?_⟩
      have := mul_lt_mul_of_pos_right hk hp
      rw [inv_mul_cancel₀ hp.ne'] at this
      exact this.le
  · have : U = univ := by rw [← compl_empty_iff, ← not_nonempty_iff_eq_empty]; exact hne
    exact ⟨fun _ _ => 1, fun _ => unit01_const, fun _ x hx => absurd (this ▸ mem_univ x) hx,
      fun x _ => ⟨0, rfl⟩⟩

/-- Tests which exhaust one open set of the product. -/
theorem open_products [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y] {G : Set (X × Y)}
    (hG : IsOpen G) : ∃ T : ℕ → (X → ℝ) × (Y → ℝ), (∀ n, Unit01 (T n).1 ∧ Unit01 (T n).2) ∧
      (∀ n, ∀ p ∉ G, (T n).1 p.1 * (T n).2 p.2 = 0) ∧
      ∀ p ∈ G, ∃ n, (T n).1 p.1 * (T n).2 p.2 = 1 := by
  classical
  let bX := countableBasis X
  let bY := countableBasis Y
  let I := {r : Set X × Set Y // r.1 ∈ bX ∧ r.2 ∈ bY ∧ r.1 ×ˢ r.2 ⊆ G}
  have hI : Countable I := by
    have h1 : (bX ×ˢ bY).Countable := (countable_countableBasis X).prod (countable_countableBasis Y)
    have h2 : {r : Set X × Set Y | r.1 ∈ bX ∧ r.2 ∈ bY ∧ r.1 ×ˢ r.2 ⊆ G}.Countable :=
      h1.mono fun r hr => Set.mem_prod.2 ⟨hr.1, hr.2.1⟩
    exact h2.to_subtype
  have oX : ∀ i : I, IsOpen i.1.1 := fun i => isOpen_of_mem_countableBasis i.2.1
  have oY : ∀ i : I, IsOpen i.1.2 := fun i => isOpen_of_mem_countableBasis i.2.2.1
  choose f hf1 hf2 hf3 using fun i => open_tests (oX i)
  choose g hg1 hg2 hg3 using fun i => open_tests (oY i)
  let J := Option (I × ℕ × ℕ)
  obtain ⟨e, he⟩ := exists_surjective_nat J
  let S : J → (X → ℝ) × (Y → ℝ)
    | none => (fun _ => 0, fun _ => 0)
    | some (i, k, l) => (f i k, g i l)
  refine ⟨fun n => S (e n), fun n => ?_, fun n p hp => ?_, fun p hp => ?_⟩
  · dsimp only
    rcases e n with _ | ⟨i, k, l⟩
    · exact ⟨unit01_zero, unit01_zero⟩
    · exact ⟨hf1 i k, hg1 i l⟩
  · dsimp only
    rcases e n with _ | ⟨i, k, l⟩
    · simp [S]
    · by_cases h1 : p.1 ∈ i.1.1
      · have h2 : p.2 ∉ i.1.2 := fun h2 => hp (i.2.2.2 ⟨h1, h2⟩)
        simp only [S, hg2 i l _ h2, mul_zero]
      · simp only [S, hf2 i k _ h1, zero_mul]
  · obtain ⟨A, B, hA, hB, h1, h2, hAB⟩ := isOpen_prod_iff.1 hG p.1 p.2 hp
    obtain ⟨A', hA', h1', hA''⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open h1 hA
    obtain ⟨B', hB', h2', hB''⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open h2 hB
    let i : I := ⟨(A', B'), hA', hB', (prod_mono hA'' hB'').trans hAB⟩
    obtain ⟨k, hk⟩ := hf3 i p.1 h1'
    obtain ⟨l, hl⟩ := hg3 i p.2 h2'
    obtain ⟨n, hn⟩ := he (some (i, k, l))
    exact ⟨n, by simp only [hn, S, hk, hl, mul_one]⟩

theorem open_liminf [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    [∀ j, IsFiniteMeasure (μ j)] [IsFiniteMeasure ν]
    (h : ∀ (φ : X → ℝ) (ψ : Y → ℝ), Unit01 φ → Unit01 ψ →
      Tendsto (fun j => ∫ p, φ p.1 * ψ p.2 ∂μ j) atTop (𝓝 (∫ p, φ p.1 * ψ p.2 ∂ν)))
    {G : Set (X × Y)} (hG : IsOpen G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ν.real G ≤ (μ j).real G + ε := by
  obtain ⟨T, hT, h0, h1⟩ := open_products hG
  let F : ℕ → X × Y → ℝ := fun n p => 1 - rest T n p
  have hF : ∀ n, Unit01 (F n) := fun n => (rest_unit hT n).one_sub
  have hF0 : ∀ n, ∀ p ∉ G, F n p = 0 := by
    intro n p hp
    have : rest T n p = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [rest, ih, h0 n p hp]; norm_num
    simp only [F, this, sub_self]
  have hF1 : ∀ p ∈ G, ∀ᶠ n in atTop, F n p = 1 := by
    intro p hp
    obtain ⟨n, hn⟩ := h1 p hp
    filter_upwards [eventually_gt_atTop n] with m hm
    have : rest T m p = 0 := by
      induction m, hm using Nat.le_induction with
      | base => simp only [rest, hn]; norm_num
      | succ m _ ih => simp only [rest, ih, zero_mul]
    simp only [F, this, sub_zero]
  have hle : ∀ n p, F n p ≤ G.indicator (fun _ => (1:ℝ)) p := by
    intro n p
    by_cases hp : p ∈ G
    · rw [indicator_of_mem hp]; exact ((hF n).2 p).2
    · rw [indicator_of_notMem hp, hF0 n p hp]
  have hGm := hG.measurableSet
  have L : Tendsto (fun n => ∫ p, F n p ∂ν) atTop (𝓝 (ν.real G)) := by
    have a := tendsto_integral_of_dominated_convergence (μ := ν) (F := F)
      (f := G.indicator fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (fun n => (hF n).1.measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun p => by
        rw [Real.norm_of_nonneg ((hF n).2 p).1]; exact ((hF n).2 p).2)
      (.of_forall fun p => by
        by_cases hp : p ∈ G
        · rw [indicator_of_mem hp]
          exact tendsto_const_nhds.congr' ((hF1 p hp).mono fun n hn => hn.symm)
        · rw [indicator_of_notMem hp]
          exact tendsto_const_nhds.congr fun n => (hF0 n p hp).symm)
    rwa [integral_indicator_const _ hGm, smul_eq_mul, mul_one] at a
  obtain ⟨n, hn⟩ := (L.eventually (lt_mem_nhds (by linarith : ν.real G - ε / 2 < ν.real G))).exists
  have e : ∀ m : Measure (X × Y), IsFiniteMeasure m → ∫ p, F n p ∂m =
      ∫ p, (1:ℝ) * 1 ∂m - ∫ p, rest T n p * (1 * 1) ∂m := by
    intro m hm
    simp only [mul_one]
    exact integral_sub (integrable_const _) ((rest_unit hT n).integrable m)
  have M : Tendsto (fun j => ∫ p, F n p ∂μ j) atTop (𝓝 (∫ p, F n p ∂ν)) := by
    rw [e ν inferInstance]
    refine ((h _ _ unit01_const unit01_const).sub
      (rest_limit h hT n _ _ unit01_const unit01_const)).congr fun j => ?_
    exact (e (μ j) inferInstance).symm
  filter_upwards [M.eventually (lt_mem_nhds (by linarith :
    ∫ p, F n p ∂ν - ε / 2 < ∫ p, F n p ∂ν))] with j hj
  have : ∫ p, F n p ∂μ j ≤ (μ j).real G := by
    refine (integral_mono ((hF n).integrable (μ j)) ((integrable_const (1:ℝ)).indicator hGm)
      (hle n)).trans ?_
    rw [integral_indicator_const _ hGm, smul_eq_mul, mul_one]
  linarith

/-- Weak convergence of finite measures from open sets, first for tests in [0,1]. -/
theorem unit_limit [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    [∀ j, IsFiniteMeasure (μ j)] [IsFiniteMeasure ν]
    (h : ∀ (φ : X → ℝ) (ψ : Y → ℝ), Unit01 φ → Unit01 ψ →
      Tendsto (fun j => ∫ p, φ p.1 * ψ p.2 ∂μ j) atTop (𝓝 (∫ p, φ p.1 * ψ p.2 ∂ν)))
    {f : X × Y → ℝ} (hf : Unit01 f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∫ p, f p ∂ν ≤ ∫ p, f p ∂μ j + ε := by
  let a : Measure (X × Y) → ℝ → ℝ := fun m t => m.real {p | t < f p}
  have hanti : ∀ m : Measure (X × Y), IsFiniteMeasure m → Antitone (a m) := fun m hm s t hst =>
    measureReal_mono fun p hp => hst.trans_lt hp
  have hae : ∀ m : Measure (X × Y), IsFiniteMeasure m → ∫ p, f p ∂m = ∫ t in Ioi 0, a m t :=
    fun m hm => (hf.integrable m).integral_eq_integral_meas_lt (.of_forall fun p => (hf.2 p).1)
  have hz : ∀ (m : Measure (X × Y)), ∀ t, 1 ≤ t → a m t = 0 := by
    intro m t ht
    have : {p | t < f p} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hf.2 p).2.trans ht
    simp only [a, this, measureReal_empty]
  let B : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator fun _ => ν.real univ
  have hB : Integrable B (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)).integrableOn
  have hai : ∀ m : Measure (X × Y), IsFiniteMeasure m → IntegrableOn (a m) (Ioi 0) := by
    intro m hm
    have hC : Integrable ((Ioc (0:ℝ) 1).indicator fun _ => m.real univ) (volume.restrict (Ioi 0)) :=
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)).integrableOn
    refine hC.mono' (hanti m hm).measurable.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    by_cases h1 : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht, h1⟩)]
      exact measureReal_mono (subset_univ _)
    · change a m t ≤ _
      rw [hz m t (not_le.1 h1).le]
      exact indicator_nonneg (fun _ _ => measureReal_nonneg) _
  let g : ℕ → ℝ → ℝ := fun j t => max (a ν t - a (μ j) t) 0
  have hg : Tendsto (fun j => ∫ t in Ioi 0, g j t) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
      (F := g) (f := fun _ => 0) B (fun j => ?_) hB (fun j => ?_) (.of_forall fun t => ?_)
    · simpa using this
    · exact (((hanti ν inferInstance).measurable.sub (hanti (μ j) inferInstance).measurable).max
        measurable_const).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      by_cases h1 : t ≤ 1
      · simp only [B, indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht, h1⟩)]
        refine max_le ((sub_le_self _ measureReal_nonneg).trans (measureReal_mono (subset_univ _)))
          measureReal_nonneg
      · simp only [g, hz _ t (not_le.1 h1).le, sub_self, max_self]
        exact indicator_nonneg (fun _ _ => measureReal_nonneg) _
    · rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [open_liminf h (isOpen_lt continuous_const hf.1 : IsOpen {p | t < f p})
        (half_pos hδ)] with j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      refine max_lt ?_ hδ
      change ν.real {p | t < f p} - (μ j).real {p | t < f p} < δ
      linarith
  filter_upwards [hg.eventually (gt_mem_nhds hε)] with j hj
  rw [hae ν inferInstance, hae (μ j) inferInstance]
  have h1 : ∫ t in Ioi 0, (a ν t - a (μ j) t) ≤ ∫ t in Ioi 0, g j t := by
    have hd := (hai ν inferInstance).sub (hai (μ j) inferInstance)
    exact integral_mono hd (hd.sup (integrable_zero _ _ _)) fun t => le_max_left _ _
  rw [integral_sub (hai ν inferInstance) (hai (μ j) inferInstance)] at h1
  linarith

/-- Products of continuous functions with values in [0,1] determine weak limits. -/
theorem weak_of_products [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    [∀ j, IsFiniteMeasure (μ j)] [IsFiniteMeasure ν]
    (h : ∀ (φ : X → ℝ) (ψ : Y → ℝ), Unit01 φ → Unit01 ψ →
      Tendsto (fun j => ∫ p, φ p.1 * ψ p.2 ∂μ j) atTop (𝓝 (∫ p, φ p.1 * ψ p.2 ∂ν))) :
    S03.WeakLimit μ ν := by
  have hu : ∀ {f : X × Y → ℝ}, Unit01 f →
      Tendsto (fun j => ∫ p, f p ∂μ j) atTop (𝓝 (∫ p, f p ∂ν)) := by
    intro f hf
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hm := Metric.tendsto_nhds.1 (h _ _ unit01_const unit01_const) (ε / 3) (by positivity)
    filter_upwards [hm, unit_limit h hf (ε := ε / 3) (by positivity),
      unit_limit h hf.one_sub (ε := ε / 3) (by positivity)] with j h1 h2 h3
    rw [integral_sub (integrable_const _) (hf.integrable _),
      integral_sub (integrable_const _) (hf.integrable _)] at h3
    simp only [mul_one, Real.dist_eq] at h1
    have h1' := abs_lt.1 h1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h1'.1, h1'.2]
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  let C := ‖f‖ + 1
  have hC : 0 < C := by positivity
  have hf : Unit01 fun p => (f p + C) / (2 * C) := by
    refine ⟨(f.continuous.add continuous_const).div_const _, fun p => ?_⟩
    have := abs_le.1 (f.norm_coe_le_norm p)
    constructor
    · exact div_nonneg (by simp only [C]; linarith [this.1]) (by positivity)
    · rw [div_le_one (by positivity)]; simp only [C]; linarith [this.2]
  have e : ∀ m : Measure (X × Y), IsFiniteMeasure m → ∫ p, f p ∂m =
      2 * C * ∫ p, (f p + C) / (2 * C) ∂m - C * ∫ p, (1:ℝ) * 1 ∂m := by
    intro m hm
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hf.integrable m).const_mul _)
      ((integrable_const _).const_mul _)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    field_simp
    ring
  rw [e ν inferInstance]
  refine (((hu hf).const_mul (2 * C)).sub
    ((h _ _ unit01_const unit01_const).const_mul C)).congr fun j => ?_
  exact (e (μ j) inferInstance).symm

#print axioms weak_of_products
end CriticalFK.P1299
