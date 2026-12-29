import CriticalFK.P192Sum

/-! P192: a good coupling of one window, reweighted by the inverse count, is a piece of the
coupling of the ordinary laws. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P192

theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {Q : Measure X}
    {T : X → Y} (hT : Measurable T) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (Q.withDensity (fun x => f (T x))).map T = (Q.map T).withDensity f := by
  ext A hA
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA,
    setLIntegral_map hA hf hT]

theorem normalized_withDensity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h0 : μ univ ≠ 0) (ht : μ univ ≠ ⊤) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (S09.normalizedFinite μ).withDensity (fun x => μ univ * g x) = μ.withDensity g := by
  unfold S09.normalizedFinite
  have e : (fun x => μ univ * g x) = μ univ • g := rfl
  rw [withDensity_smul_measure, e, withDensity_smul _ hg, smul_smul,
    ENNReal.inv_mul_cancel h0 ht, one_smul]

theorem mass_of_normalized {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h : IsProbabilityMeasure (S09.normalizedFinite μ)) : μ univ ≠ 0 ∧ μ univ ≠ ⊤ := by
  have h1 : (μ univ)⁻¹ * μ univ = 1 := by
    have := h.measure_univ
    rwa [S09.normalizedFinite, Measure.smul_apply, smul_eq_mul] at this
  constructor <;> intro hc <;> simp [hc] at h1

theorem piece_of_good {A B E F : Type} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [StandardBorelSpace B] [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace F] [StandardBorelSpace F] {μ : ℕ → Measure A} {ν : Measure B}
    {good' : (ℕ → ℕ) → (ℕ → A) → B → Prop} (hG : S09.GoodSubsequences μ ν good')
    {p : A → E} {q : B → F} (hp : Measurable p) (hq : Measurable q)
    {g : A → ℝ≥0∞} {g' : B → ℝ≥0∞} (hg : Measurable g) (hg' : Measurable g')
    (ht : ∀ b, g' b ≠ ⊤) (hf : IsFiniteMeasure (ν.withDensity g'))
    {good : (ℕ → E) → F → Prop}
    (hgood : ∀ᵐ b ∂ν, ∀ r x, good' r x b →
      Tendsto (fun j => g (x j)) atTop (𝓝 (g' b)) ∧ good (fun j => p (x j)) (q b)) :
    PieceCoupling (fun n => ((μ n).withDensity g).map p) ((ν.withDensity g').map q) good := by
  intro r hr
  by_cases h0 : ν univ = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.1 h0
    refine ⟨id, strictMono_id, 0, ⟨by simp [hν], by simp, fun j => ?_, by simp, by simp⟩⟩
    rw [withDensity_zero_left, Measure.map_zero]
    exact Measure.zero_le _
  obtain ⟨s, hs, Q, hQ, hQ1, hQ2, hQ3⟩ := hG.2 h0 r hr
  refine ⟨s, hs, ?_⟩
  have hx (j : ℕ) : Measurable (fun w : (ℕ → A) × B => w.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hM : ν univ ≠ 0 ∧ ν univ ≠ ⊤ := mass_of_normalized
    (hQ2 ▸ (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hQ)
  have hM' (j) : μ (r (s j)) univ ≠ 0 ∧ μ (r (s j)) univ ≠ ⊤ := mass_of_normalized
    (hQ1 j ▸ (Measure.isProbabilityMeasure_map_iff (hx j).aemeasurable).2 hQ)
  let u : ℕ → (ℕ → A) × B → ℝ≥0∞ := fun j w => μ (r (s j)) univ * g (w.1 j)
  let v : (ℕ → A) × B → ℝ≥0∞ := fun w => ν univ * g' w.2
  have hu (j) : Measurable (u j) := measurable_const.mul (hg.comp (hx j))
  have hv : Measurable v := measurable_const.mul (hg'.comp measurable_snd)
  have hvt (w) : v w ≠ ⊤ := ENNReal.mul_ne_top hM.2 (ht _)
  let H : ℕ → (ℕ → A) × B → ℝ≥0∞ := fun j w => min (u j w) (v w) / v w
  have hH (j) : Measurable (H j) := ((hu j).min hv).div hv
  let Φ : (ℕ → A) × B → Rec E F := fun w => (fun j => p (w.1 j), q w.2, fun j => H j w)
  have hΦ : Measurable Φ := (Measurable.of_eval fun j => hp.comp (hx j)).prodMk
    ((hq.comp measurable_snd).prodMk (Measurable.of_eval fun j => hH j))
  have h2 : (Q.withDensity v).map Prod.snd = ν.withDensity g' := by
    rw [map_withDensity_comp (T := Prod.snd) measurable_snd (f := fun b => ν univ * g' b)
      (measurable_const.mul hg'), hQ2, normalized_withDensity hM.1 hM.2 hg']
  have hfin : IsFiniteMeasure (Q.withDensity v) := by
    refine ⟨?_⟩
    have e := congrArg (fun m => m univ) h2
    simp only [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at e
    rw [e]
    exact measure_lt_top _ _
  have hae : ∀ᵐ w ∂Q, Tendsto (fun j => g (w.1 j)) atTop (𝓝 (g' w.2)) ∧
      good (fun j => p (w.1 j)) (q w.2) := by
    have h1 : ∀ᵐ b ∂Q.map Prod.snd, ∀ r x, good' r x b →
        Tendsto (fun j => g (x j)) atTop (𝓝 (g' b)) ∧ good (fun j => p (x j)) (q b) := by
      rw [hQ2]
      exact Measure.ae_smul_measure hgood _
    filter_upwards [hQ3, ae_of_ae_map measurable_snd.aemeasurable h1] with w a b using b _ _ a
  have hac : Q.withDensity v ≪ Q := withDensity_absolutelyContinuous _ _
  refine ⟨(Q.withDensity v).map Φ, ⟨?_, ?_, fun j => ?_, ?_, ?_⟩⟩
  · rw [Measure.map_map measurable_snd.fst hΦ, ← h2, Measure.map_map hq measurable_snd]
    rfl
  · refine ae_map_push hΦ (ae_of_all _ fun w j => ?_)
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_right _ _)
  · have hj : Measurable (fun w : Rec E F => w.1 j) := (measurable_pi_apply j).comp measurable_fst
    have hj' : Measurable (fun w : Rec E F => w.2.2 j) :=
      (measurable_pi_apply j).comp measurable_snd.snd
    rw [← map_withDensity_comp hΦ hj', Measure.map_map hj hΦ]
    change ((Q.withDensity v).withDensity (H j)).map (fun w => p (w.1 j)) ≤ _
    rw [← withDensity_mul _ hv (hH j)]
    have hle : Q.withDensity (v * H j) ≤ Q.withDensity (u j) :=
      withDensity_mono (ae_of_all _ fun w => ENNReal.mul_div_le.trans (min_le_left _ _))
    refine (Measure.map_mono hle (hp.comp (hx j))).trans (le_of_eq ?_)
    change (Q.withDensity (u j)).map (p ∘ fun w => w.1 j) = _
    rw [← Measure.map_map hp (hx j), map_withDensity_comp (T := fun w : (ℕ → A) × B => w.1 j) (hx j)
      (f := fun a => μ (r (s j)) univ * g a) (measurable_const.mul hg), hQ1 j,
      normalized_withDensity (hM' j).1 (hM' j).2 hg]
    rfl
  · refine ae_map_push hΦ ?_
    refine (ae_withDensity_iff hv).2 (hae.mono fun w hw h0 => ?_)
    have h1 : Tendsto (fun j => u j w) atTop (𝓝 (v w)) :=
      ENNReal.Tendsto.mul (hG.1.comp (hr.comp hs).tendsto_atTop) (Or.inl hM.1) hw.1 (Or.inr hM.2)
    have h3 : Tendsto (fun j => min (u j w) (v w) / v w) atTop (𝓝 (min (v w) (v w) / v w)) :=
      ENNReal.Tendsto.div_const (h1.min tendsto_const_nhds) (Or.inr h0)
    rwa [min_self, ENNReal.div_self h0 (hvt w)] at h3
  · exact ae_map_push hΦ (hac.ae_le (hae.mono fun w hw => hw.2))

/-! ### Inverse counting for a measurable marking kernel -/

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Inverse of the number of marks in `S`, for a mark in `S` over a point of `D`. -/
def weight (κ : X → Measure Y) (p : Y → X) (S : Set Y) (D : Set X) (y : Y) : ℝ≥0∞ :=
  if y ∈ S ∧ p y ∈ D ∧ κ (p y) S ≠ 0 then (κ (p y) S)⁻¹ else 0

omit [MeasurableSpace X] in
theorem weight_ne_top (κ : X → Measure Y) (p : Y → X) (S : Set Y) (D : Set X) (y : Y) :
    weight κ p S D y ≠ ⊤ := by
  unfold weight
  split_ifs with h
  · exact ENNReal.inv_ne_top.2 h.2.2
  · exact ENNReal.zero_ne_top

theorem measurable_weight {κ : X → Measure Y} (hκ : Measurable κ) {p : Y → X} (hp : Measurable p)
    {S : Set Y} (hS : MeasurableSet S) {D : Set X} (hD : MeasurableSet D) :
    Measurable (weight κ p S D) := by
  have hc : Measurable (fun y => κ (p y) S) := ((Measure.measurable_coe hS).comp hκ).comp hp
  exact Measurable.ite (hS.inter ((hp hD).inter (hc (measurableSet_singleton 0)).compl)) hc.inv
    measurable_const

omit [MeasurableSpace X] in
theorem weight_indicator (κ : X → Measure Y) (p : Y → X) {S W : Set Y} (h : S ⊆ W) (D : Set X) :
    W.indicator (weight κ p S D) = weight κ p S D := by
  funext y
  by_cases hy : y ∈ W
  · exact indicator_of_mem hy _
  · rw [indicator_of_notMem hy, weight, ite_eq_right (fun hc => hy (h hc.1))]

theorem inverse_count {μ : Measure X} {κ : X → Measure Y} (hκ : Measurable κ) {p : Y → X}
    (hp : Measurable p) (hfib : ∀ x, ∀ᵐ y ∂κ x, p y = x) {S W : Set Y} (hS : MeasurableSet S)
    (hW : MeasurableSet W) (hSW : S ⊆ W) {D : Set X} (hD : MeasurableSet D) :
    (((μ.bind κ).restrict W).withDensity (weight κ p S D)).map p =
      μ.restrict (D ∩ {x | κ x S ≠ 0 ∧ κ x S ≠ ⊤}) := by
  have hc : Measurable (fun x => κ x S) := (Measure.measurable_coe hS).comp hκ
  have hN : MeasurableSet {x | κ x S ≠ 0 ∧ κ x S ≠ ⊤} :=
    (hc (measurableSet_singleton 0)).compl.inter (hc (measurableSet_singleton ⊤)).compl
  have hw := measurable_weight hκ hp hS hD
  rw [← withDensity_indicator hW, weight_indicator κ p hSW D]
  ext A hA
  rw [Measure.map_apply hp hA, withDensity_apply _ (hp hA), ← lintegral_indicator (hp hA),
    Measure.lintegral_bind hκ.aemeasurable (hw.indicator (hp hA)).aemeasurable,
    Measure.restrict_apply hA, ← lintegral_indicator_one (hA.inter (hD.inter hN))]
  refine lintegral_congr fun x => ?_
  have e : ∀ᵐ y ∂κ x, (p ⁻¹' A).indicator (weight κ p S D) y =
      S.indicator (fun _ => (A ∩ D).indicator (fun x => if κ x S ≠ 0 then (κ x S)⁻¹ else 0) x) y := by
    filter_upwards [hfib x] with y hy
    by_cases hA' : x ∈ A
    · rw [indicator_of_mem (by change p y ∈ A; rwa [hy]), weight, hy]
      by_cases hS' : y ∈ S
      · rw [indicator_of_mem hS']
        by_cases hD' : x ∈ D
        · rw [indicator_of_mem (show x ∈ A ∩ D from ⟨hA', hD'⟩)]
          simp only [hS', hD', true_and]
        · rw [indicator_of_notMem (show x ∉ A ∩ D from fun h => hD' h.2),
            ite_eq_right (fun h => hD' h.2.1)]
      · rw [indicator_of_notMem hS', ite_eq_right (fun h => hS' h.1)]
    · rw [indicator_of_notMem (by change p y ∉ A; rwa [hy]), indicator_of_notMem (show x ∉ A ∩ D from fun h => hA' h.1)]
      simp
  rw [lintegral_congr_ae e, lintegral_indicator hS, setLIntegral_const]
  by_cases hAD : x ∈ A ∩ D
  · rw [indicator_of_mem hAD]
    by_cases h0 : κ x S = 0
    · rw [indicator_of_notMem (show x ∉ A ∩ (D ∩ {x | κ x S ≠ 0 ∧ κ x S ≠ ⊤}) from fun h => h.2.2.1 h0)]; simp [h0]
    · by_cases ht : κ x S = ⊤
      · rw [indicator_of_notMem (show x ∉ A ∩ (D ∩ {x | κ x S ≠ 0 ∧ κ x S ≠ ⊤}) from fun h => h.2.2.2 ht)]; simp [ht]
      · rw [indicator_of_mem (show x ∈ A ∩ (D ∩ {x | κ x S ≠ 0 ∧ κ x S ≠ ⊤}) from ⟨hAD.1, hAD.2, h0, ht⟩), ite_eq_left h0, ENNReal.inv_mul_cancel h0 ht]; rfl
  · rw [indicator_of_notMem hAD, zero_mul,
      indicator_of_notMem (show x ∉ A ∩ (D ∩ {x | κ x S ≠ 0 ∧ κ x S ≠ ⊤}) from fun h => hAD ⟨h.1, h.2.1⟩)]

#print axioms piece_of_good
#print axioms inverse_count
end CriticalFK.P192
