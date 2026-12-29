import CriticalFK.P557Small
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P1917: the measure theory of `Spread`, without fields. A function g ≤ 1 on Y × F has the same value at (y,F) and at the
image (bk m y, red (F,m)) for (y,m) in D. If its mean is at least c, then its mean over S × F is at least c', where c' does not depend on g. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P1917

/-- `P557.small_mean` for finite measures. -/
theorem small_mean {L : Type} [MeasurableSpace L] {γ ρ : Measure L} [IsFiniteMeasure γ] [IsFiniteMeasure ρ]
    (h : γ ≪ ρ) {q : ℝ≥0∞} (hq : 0 < q) (hq' : q ≠ ∞) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ g : L → ℝ≥0∞, Measurable g → (∀ l, g l ≤ 1) → ∫⁻ l, g l ∂ρ ≤ η → ∫⁻ l, g l ∂γ ≤ q := by
  set k : ℝ≥0∞ := (γ univ + 1)⁻¹
  have hk0 : k ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
  have hk1 : k ≠ ∞ := ENNReal.inv_ne_top.2 (by positivity)
  have hf : IsFiniteMeasure (k • γ) := Measure.smul_finite γ hk1
  have h1 : (k • γ) univ ≤ 1 := by
    rw [Measure.smul_apply, smul_eq_mul]
    calc k * γ univ ≤ k * (γ univ + 1) := by gcongr; exact le_self_add
      _ = 1 := ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  obtain ⟨η, h2, h3⟩ := P557.small_mean h1 (Measure.smul_absolutelyContinuous.trans h) (ENNReal.mul_pos hk0 hq.ne') (ENNReal.mul_ne_top hk1 hq')
  refine ⟨η, h2, fun g hg hg1 hm => ?_⟩
  have h4 := h3 g hg hg1 hm
  rw [lintegral_smul_measure, smul_eq_mul] at h4
  exact (ENNReal.mul_le_mul_iff_right hk0 hk1).1 h4

variable {Y F M : Type} [MeasurableSpace Y] [MeasurableSpace F] [MeasurableSpace M]

/-- Null sets of a product, by sections over the second variable. -/
theorem null_iff {μ : Measure Y} [SFinite μ] {ν : Measure F} [SFinite ν] {N : Set (Y × F)} (hN : MeasurableSet N) :
    μ.prod ν N = 0 ↔ ∀ᵐ u ∂ν, μ {y | (y, u) ∈ N} = 0 := by
  rw [Measure.prod_apply_symm hN, lintegral_eq_zero_iff (measurable_measure_prodMk_right hN)]
  rfl

theorem spread_mean {σ : Measure Y} [IsFiniteMeasure σ] {ν : Measure F} [IsFiniteMeasure ν] {m : Kernel F M} [IsMarkovKernel m]
    {red : F × M → F} (hr : AEMeasurable red (ν ⊗ₘ m)) (hrν : (ν ⊗ₘ m).map red ≪ ν)
    {bk : M → Y → Y} (hb : Measurable fun p : Y × M => bk p.2 p.1) {D : Set (Y × M)} (hD : MeasurableSet D) {S : Set Y}
    (hS : ∀ y m, (y, m) ∈ D → bk m y ∈ S) (hbσ : ∀ y m, (y, m) ∈ D → ∀ N, MeasurableSet N → σ N = 0 → σ (bk m ⁻¹' N) = 0)
    (hpos : ∀ᵐ p ∂σ.prod ν, m p.2 {u | (p.1, u) ∈ D} ≠ 0) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ c' : ℝ≥0∞, 0 < c' ∧ ∀ g : Y × F → ℝ≥0∞, AEMeasurable g (σ.prod ν) → (∀ p, g p ≤ 1) →
      (∀ᵐ s ∂ν ⊗ₘ m, ∀ y, (y, s.2) ∈ D → g (bk s.2 y, red s) = g (y, s.1)) →
      c ≤ ∫⁻ p, g p ∂σ.prod ν → c' ≤ ∫⁻ p, g p ∂(σ.restrict S).prod ν := by
  set φ : Y × F → ℝ≥0∞ := fun p => m p.2 {u | (p.1, u) ∈ D} with hφ
  have hφm : Measurable φ := by
    have h := Kernel.measurable_kernel_prodMk_left (κ := m.comap (Prod.snd : Y × F → F) measurable_snd)
      (t := {q : (Y × F) × M | (q.1.1, q.2) ∈ D}) (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hD)
    exact h
  have hφ1 : ∀ p, φ p ≤ 1 := fun p => prob_le_one
  set ρ := (σ.prod ν).withDensity φ
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top (σ.prod ν) univ)
    ((lintegral_mono hφ1).trans (by simp)))
  have a1 : σ.prod ν ≪ ρ := withDensity_absolutelyContinuous' hφm.aemeasurable hpos
  set Q := σ.prod (ν ⊗ₘ m)
  set D' : Set (Y × (F × M)) := {q | (q.1, q.2.2) ∈ D}
  have hD' : MeasurableSet D' := (measurable_fst.prodMk measurable_snd.snd) hD
  set T : Y × (F × M) → Y × F := fun q => (bk q.2.2 q.1, hr.mk red q.2)
  have hT : Measurable T := (hb.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk (hr.measurable_mk.comp measurable_snd)
  set γ := (Q.restrict D').map T
  have a2 : γ ≪ (σ.restrict S).prod ν := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply hT hN, Measure.restrict_apply (hT hN)]
    have h1 : ∀ᵐ u ∂ν, (σ.restrict S) {y | (y, u) ∈ N} = 0 := (null_iff hN).1 h0
    have h2 : ∀ᵐ s ∂ν ⊗ₘ m, (σ.restrict S) {y | (y, red s) ∈ N} = 0 := ae_of_ae_map hr (hrν.ae_le h1)
    refine (null_iff ((hT hN).inter hD')).2 ?_
    filter_upwards [h2, hr.ae_eq_mk] with s hs he
    have hNs : MeasurableSet {y | (y, red s) ∈ N} := measurable_prodMk_right hN
    rw [Measure.restrict_apply hNs] at hs
    set N1 := toMeasurable σ ({y | (y, red s) ∈ N} ∩ S)
    have hN1 : σ N1 = 0 := (measure_toMeasurable _).trans hs
    by_cases hne : ∃ y, (y, s.2) ∈ D
    · obtain ⟨y0, hy0⟩ := hne
      refine measure_mono_null ?_ (hbσ y0 s.2 hy0 N1 (measurableSet_toMeasurable _ _) hN1)
      rintro y ⟨hy1, hy2⟩
      refine subset_toMeasurable _ _ ⟨?_, hS _ _ hy2⟩
      change (bk s.2 y, red s) ∈ N
      rw [he]; exact hy1
    · exact measure_mono_null (fun y hy => (hne ⟨y, hy.2⟩).elim) (measure_empty (μ := σ))
  have hc1 : min c 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hc0 : 0 < min c 1 := lt_min hc one_pos
  obtain ⟨η1, e1, H1⟩ := small_mean a1 (ENNReal.half_pos hc0.ne') (ENNReal.div_ne_top hc1 (by norm_num))
  have he1 : min η1 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨η2, e2, H2⟩ := small_mean a2 (lt_min e1 one_pos) he1
  refine ⟨η2, e2, fun g hg hg1 hinv hcg => ?_⟩
  by_contra hlt
  push Not at hlt
  have a3 : (σ.restrict S).prod ν ≪ σ.prod ν := Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.prod Measure.AbsolutelyContinuous.rfl
  set g' : Y × F → ℝ≥0∞ := fun p => min (hg.mk g p) 1
  have hg'm : Measurable g' := hg.measurable_mk.min measurable_const
  have hgg : g =ᵐ[σ.prod ν] g' := by
    filter_upwards [hg.ae_eq_mk] with p hp
    change g p = min (hg.mk g p) 1
    rw [← hp, min_eq_left (hg1 p)]
  have b1 : ∫⁻ p, g' p ∂γ ≤ min η1 1 := by
    refine H2 g' hg'm (fun _ => min_le_right _ _) ?_
    rw [← lintegral_congr_ae (a3.ae_le hgg)]; exact hlt.le
  have b2 : ∫⁻ p, g' p ∂γ = ∫⁻ p, g' p ∂ρ := by
    have hP : Measurable fun q : Y × (F × M) => (q.1, q.2.1) := measurable_fst.prodMk measurable_snd.fst
    have hQ : Q.map (fun q => (q.1, q.2.1)) = σ.prod ν := by
      have h1 : Q.map (Prod.map id Prod.fst) = (σ.map id).prod ((ν ⊗ₘ m).map Prod.fst) := (Measure.map_prod_map _ _ measurable_id measurable_fst).symm
      rw [Measure.map_id, ← Measure.fst, Measure.fst_compProd] at h1
      exact h1
    have t1 : ∀ᵐ q ∂Q.restrict D', g (T q) = g' (T q) := ae_of_ae_map hT.aemeasurable ((a2.trans a3).ae_le hgg)
    have t2 : ∀ᵐ q ∂Q.restrict D', g (q.1, q.2.1) = g' (q.1, q.2.1) := ae_restrict_of_ae (ae_of_ae_map hP.aemeasurable (by rw [hQ]; exact hgg))
    have t3 : ∀ᵐ q ∂Q.restrict D', (∀ y, (y, q.2.2) ∈ D → g (bk q.2.2 y, red q.2) = g (y, q.2.1)) ∧ red q.2 = hr.mk red q.2 :=
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae (hinv.and hr.ae_eq_mk))
    have hI : Measurable (D'.indicator fun q : Y × (F × M) => g' (q.1, q.2.1)) := (hg'm.comp hP).indicator hD'
    rw [lintegral_map hg'm hT, lintegral_congr_ae (g := fun q => g' (q.1, q.2.1)) (by
      filter_upwards [t1, t2, t3, ae_restrict_mem hD'] with q q1 q2 q3 q4
      rw [← q1, ← q2, ← q3.1 _ q4]
      change g (bk q.2.2 q.1, hr.mk red q.2) = _
      rw [q3.2]), ← lintegral_indicator hD', lintegral_prod _ hI.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hφm hg'm, lintegral_prod _ (hφm.mul hg'm).aemeasurable]
    refine lintegral_congr fun y => ?_
    refine (Measure.lintegral_compProd (f := fun s => D'.indicator (fun q : Y × (F × M) => g' (q.1, q.2.1)) (y, s)) (hI.comp measurable_prodMk_left)).trans ?_
    refine lintegral_congr fun u => ?_
    have e : (fun v => D'.indicator (fun q : Y × (F × M) => g' (q.1, q.2.1)) (y, u, v)) = {v | (y, v) ∈ D}.indicator fun _ => g' (y, u) := by
      funext v; rfl
    have hu : MeasurableSet {v | (y, v) ∈ D} := measurable_prodMk_left hD
    refine (congrArg (lintegral (m u)) e).trans ((lintegral_indicator_const hu _).trans ?_)
    exact mul_comm _ _
  have b3 := H1 g' hg'm (fun _ => min_le_right _ _) (b2 ▸ b1.trans (min_le_left _ _))
  rw [← lintegral_congr_ae hgg] at b3
  exact absurd (((min_le_left c 1).trans hcg).trans b3) (not_le.2 (ENNReal.half_lt_self hc0.ne' hc1))

end CriticalFK.P1917
#print axioms CriticalFK.P1917.spread_mean
