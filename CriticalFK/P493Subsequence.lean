import CriticalFK.P493OpenNumbers
import CriticalFK.P192Push
import CriticalFK.P191Standard

/-! Subsequence and sample-space forms of the named level statements. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

variable {Ω : Type} [MeasurableSpace Ω]

theorem markedPreterminal_sub {P : ℕ → ℝ} {b : ℕ → S08.SideLengths}
    {w : ℕ → S08.PeelingSequence} {v : S07.CornerPath}
    (h : S08.MarkedPreterminal P b w v) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    S08.MarkedPreterminal (P ∘ r) (b ∘ r) (w ∘ r) v := by
  refine ⟨fun H hH ε hε => hr.eventually (h.1 H hH ε hε), ?_⟩
  intro t a ha
  obtain ⟨i, s, c, h1, h2, h3, h4, h5, h6⟩ := h.2 t a ha
  exact ⟨i ∘ r, s ∘ r, c ∘ r, hr.eventually h1, h2.comp hr, h3.comp hr,
    h4.comp hr, h5.comp hr, fun ε hε => hr.eventually (h6 ε hε)⟩

theorem level_sub {T : TreeSpace Ω} {ω : Ω} {L : LevelData}
    (h : Level T ω L) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Level T ω (L.sub r) := by
  exact ⟨h.1.comp hr, fun n => h.2.1 (r n), markedPreterminal_sub h.2.2.1 hr,
    h.2.2.2.1, h.2.2.2.2.1,
    fun j c hc ε hε => hr.eventually (h.2.2.2.2.2.1 j c hc ε hε),
    fun ε hε => hr.eventually (h.2.2.2.2.2.2 ε hε)⟩

theorem stepArea_on (hA : StepArea) {X : Type} [MeasurableSpace X]
    [StandardBorelSpace X] [StandardBorelSpace Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] {T : TreeSpace Ω} (hT : IsDiskTree T)
    (x : ℕ → X → FDisk) (y : X → Ω)
    (hx : ∀ n, Measurable (x n)) (hy : Measurable y)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hlaw : ∀ n, μ.map (x n) = finiteLaw (k n)) (hylaw : μ.map y = T.law)
    (hL : ∀ᵐ z ∂μ, ∃ L : LevelData, L.x = (fun n => x n z) ∧ Level T (y z) L ∧
      ∀ j, (T.piece (y z) j).isSome →
        Tendsto (fun n => finiteArea (L.child j n)) atTop
          (𝓝 (T.disk (T.shift j (y z))).totalArea)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ z ∂μ,
      Tendsto (fun n => finiteArea (x (r n) z)) atTop (𝓝 (T.disk (y z)).totalArea) := by
  letI : MeasurableEq FDisk := P191.eq_prod
  letI : MeasurableEq (ℕ → FDisk) := P191.eq_seq
  letI : MeasurableEq ((ℕ → FDisk) × Ω) := P191.eq_prod
  let Φ : X → (ℕ → FDisk) × Ω := fun z => (fun n => x n z, y z)
  have hm : Measurable Φ := (Measurable.of_eval hx).prodMk hy
  have hQ : SequenceCoupling T k (μ.map Φ) := by
    refine ⟨inferInstance, fun n => ?_, ?_⟩
    · rw [Measure.map_map (show Measurable (fun z : (ℕ → FDisk) × Ω => z.1 n) from
        (measurable_pi_apply n).comp measurable_fst) hm]
      exact hlaw n
    · rw [Measure.map_map measurable_snd hm]
      exact hylaw
  obtain ⟨r, hr, hg⟩ := hA Ω T hT k (μ.map Φ) hk hQ (P192.ae_map_push hm hL)
  exact ⟨r, hr, ae_of_ae_map hm.aemeasurable hg⟩

#print axioms stepArea_on
end CriticalFK.P493
