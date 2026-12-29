import CriticalFK.P1382Cantor
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.ProductMeasure

/-! P1382: conditional laws realized by a fresh uniform variable. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1382

variable {Ω S U V : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace V]

/-- A fresh uniform variable read by f gives the second coordinate its conditional law. -/
theorem law_lift {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → U} {Y : Ω → V}
    {κ : Kernel U V} [IsMarkovKernel κ]
    (hκ : P.map (fun ω => (X ω, Y ω)) = P.map X ⊗ₘ κ) {f : U → I → V}
    (hf : Measurable (Function.uncurry f)) (h : ∀ u, (volume : Measure I).map (f u) = κ u)
    {ν : Measure S} [IsProbabilityMeasure ν] {X' : S → U} (hX' : Measurable X')
    (h' : ν.map X' = P.map X) :
    (ν.prod (volume : Measure I)).map (fun z => (X' z.1, f (X' z.1) z.2)) =
      P.map (fun ω => (X ω, Y ω)) := by
  have hg : Measurable (fun z : S × I => (X' z.1, f (X' z.1) z.2)) :=
    (hX'.comp measurable_fst).prodMk (hf.comp ((hX'.comp measurable_fst).prodMk measurable_snd))
  have : IsProbabilityMeasure (ν.map X') :=
    (Measure.isProbabilityMeasure_map_iff hX'.aemeasurable).2 inferInstance
  rw [hκ, ← h']
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hX']
  refine lintegral_congr fun y => ?_
  have hy : Measurable (f (X' y)) := hf.comp measurable_prodMk_left
  rw [← h, Measure.map_apply hy (measurable_prodMk_left hs)]
  rfl

/-- One coordinate of a sequence of uniform variables. -/
theorem map_eval (ν : Measure S) [IsProbabilityMeasure ν] (j : ℕ) :
    (ν.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).map
      (fun z => (z.1, z.2 j)) = ν.prod volume := by
  have := Measure.map_prod_map ν (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
    measurable_id (measurable_pi_apply j)
  rw [Measure.map_id, Measure.infinitePi_map_eval] at this
  exact this.symm

/-- The projection of a composition product keeps outer measures, also of sets which are not measurable. -/
theorem compProd_fst_outer {T : Type} [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (A : Set Ω) : (P ⊗ₘ κ) (Prod.fst ⁻¹' A) = P A := by
  have hf : ∀ B, MeasurableSet B → (P ⊗ₘ κ) (Prod.fst ⁻¹' B) = P B := fun B hB => by
    rw [← Measure.map_apply measurable_fst hB]
    exact congrArg (fun μ : Measure Ω => μ B) (Measure.fst_compProd P κ)
  refine le_antisymm ?_ ?_
  · refine (measure_mono (preimage_mono (subset_toMeasurable P A))).trans ?_
    rw [hf _ (measurableSet_toMeasurable _ _), measure_toMeasurable]
  · let M := toMeasurable (P ⊗ₘ κ) (Prod.fst ⁻¹' A)
    have hM : MeasurableSet M := measurableSet_toMeasurable _ _
    have hk : Measurable fun ω => κ ω (Prod.mk ω ⁻¹' M) := Kernel.measurable_kernel_prodMk_left hM
    let G : Set Ω := {ω | κ ω (Prod.mk ω ⁻¹' M) = 1}
    have hG : MeasurableSet G := hk (measurableSet_singleton 1)
    have hA : A ⊆ G := fun ω hω => by
      have : Prod.mk ω ⁻¹' M = univ := eq_univ_of_forall fun t =>
        subset_toMeasurable (P ⊗ₘ κ) (Prod.fst ⁻¹' A) (show (ω, t).1 ∈ A from hω)
      change κ ω (Prod.mk ω ⁻¹' M) = 1
      rw [this, measure_univ]
    calc P A ≤ P G := measure_mono hA
      _ = ∫⁻ ω in G, κ ω (Prod.mk ω ⁻¹' M) ∂P := by
        rw [setLIntegral_congr_fun hG fun ω hω => hω, setLIntegral_one]
      _ ≤ ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' M) ∂P := setLIntegral_le_lintegral _ _
      _ = (P ⊗ₘ κ) M := (Measure.compProd_apply hM).symm
      _ = _ := measure_toMeasurable _

/-- Lift along a map: a law on L × T with first marginal the law of ℓ is carried by Ω × T. -/
theorem exists_lift {L T : Type} [MeasurableSpace L] [MeasurableSpace T] [StandardBorelSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Ω → L} (hl : Measurable l)
    {N : Measure S} [IsProbabilityMeasure N] {l' : S → L} (hl' : Measurable l') {t : S → T}
    (ht : Measurable t) (h : N.map l' = P.map l) :
    ∃ Q : Measure (Ω × T), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      (∀ A, Q (Prod.fst ⁻¹' A) = P A) ∧
      Q.map (fun z => (l z.1, z.2)) = N.map (fun s => (l' s, t s)) := by
  have : Nonempty T := (nonempty_of_isProbabilityMeasure N).map t
  let κ : Kernel L T := condDistrib t l' N
  let κ' : Kernel Ω T := κ.comap l hl
  refine ⟨P ⊗ₘ κ', inferInstance, Measure.fst_compProd _ _, compProd_fst_outer κ', ?_⟩
  have hg : Measurable (fun z : Ω × T => (l z.1, z.2)) :=
    (hl.comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure (P.map l) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).2 inferInstance
  rw [← compProd_map_condDistrib hl'.aemeasurable ht.aemeasurable, h]
  ext s hs
  rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hl]
  rfl

/-- A bounded real sequence whose rational threshold tests settle converges. -/
theorem tendsto_of_tests {x : ℕ → ℝ} (h0 : ∀ j, 0 ≤ x j) (h1 : ∀ j, x j ≤ 1)
    (h : ∀ s : ℚ, ∃ b : Bool, ∀ᶠ j in atTop, decide ((s : ℝ) < x j) = b) :
    ∃ l, Tendsto x atTop (𝓝 l) := by
  refine tendsto_of_no_upcrossings (s := range ((↑) : ℚ → ℝ)) Rat.denseRange_cast ?_
    (isBoundedUnder_of ⟨1, h1⟩) (isBoundedUnder_of ⟨0, h0⟩)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
  obtain ⟨c, hc⟩ := h a
  cases c
  · obtain ⟨j, h2, h3⟩ := (hb.and_eventually hc).exists
    simp only [decide_eq_false_iff_not, not_lt] at h3
    linarith
  · obtain ⟨j, h2, h3⟩ := (ha.and_eventually hc).exists
    simp only [decide_eq_true_eq] at h3
    linarith

/-- If the tests settle at those of l, the limit is l. -/
theorem tendsto_of_tests' {x : ℕ → ℝ} {l : ℝ}
    (h : ∀ s : ℚ, ∀ᶠ j in atTop, decide ((s : ℝ) < x j) = decide ((s : ℝ) < l)) :
    Tendsto x atTop (𝓝 l) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨s, h1, h2⟩ := exists_rat_btwn ha
    filter_upwards [h s] with j hj
    simp only [h2, decide_true, decide_eq_true_eq] at hj
    exact h1.trans hj
  · obtain ⟨s, h1, h2⟩ := exists_rat_btwn ha
    filter_upwards [h s] with j hj
    simp only [not_lt.2 h1.le, decide_false, decide_eq_false_iff_not, not_lt] at hj
    exact hj.trans_lt h2

/-- Masses converge along a subsequence. -/
theorem masses_subseq {m : ℕ → List Bool → ℝ} (h : ∀ j, Masses (m j)) :
    ∃ (r : ℕ → ℕ) (m' : List Bool → ℝ), StrictMono r ∧
      ∀ s, Tendsto (fun j => m (r j) s) atTop (𝓝 (m' s)) := by
  have hc : IsCompact (pi univ fun _ : List Bool => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨m', -, r, hr, ht⟩ := hc.tendsto_subseq (x := m) fun j s _ =>
    ⟨(h j).nonneg s, by have := low_le (h j) s; have := low_nonneg (h j) s; linarith⟩
  exact ⟨r, m', hr, fun s => (tendsto_pi_nhds.1 ht) s⟩

end CriticalFK.P1382
