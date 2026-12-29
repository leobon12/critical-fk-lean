import CriticalFK.P2126Thin
import CriticalFK.P2126Rare

/-! P2126: for almost every limit scale the new labels which fit keep positive mass in the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2126
open I01 P564 P1192 P2164

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}

/-- The first n labels of the pools in A, without those which the key contains. -/
def firstLabels (c : FiniteChartCode) (A : Finset S12.Address) (n : ℕ) : Finset (S12.Address × ℕ) :=
  (A ×ˢ Finset.range n).filter fun e => (e.1,e.2+1) ∉ c.key.marks

theorem mem_first {A : Finset S12.Address} {n : ℕ} {e : S12.Address × ℕ} :
    e ∈ firstLabels c A n ↔ (e.1 ∈ A ∧ e.2 < n) ∧ (e.1,e.2+1) ∉ c.key.marks := by simp [firstLabels]

/-- **Positive mass in the limit.** -/
theorem mass_ae (h : IsBlockExtraction p F L) (hc : c.Separable) (hs : Started c) (B : BorelReads) (bound : ℕ) :
    ∀ᵐ s ∂scaleLaw p L c bound, ∀ A : Finset S12.Address, (∀ a ∈ A, a ∈ chartCallers c) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ N, ∃ n ≥ N, ¬ Surely p c bound s fun j z => (∀ e ∈ firstLabels c A n, P2126.Born (p.finite j z.1) e.1) ∧
        pool (firstLabels c A n) (Fits c (firstLabels c A n) (p.finite j z.1) (p.scale j) z.2) < ENNReal.ofReal ε := by
  obtain ⟨C, hC, hth⟩ := thin_rare h hs bound
  refine ae_all_iff.2 fun A => ?_
  by_cases hA : ∀ a ∈ A, a ∈ chartCallers c
  swap
  · exact .of_forall fun s h => absurd h hA
  let Q : ℝ → ℕ → ℕ → Ω × MosaicMarks → Prop := fun ε n j z => (∀ e ∈ firstLabels c A n, P2126.Born (p.finite j z.1) e.1) ∧
        pool (firstLabels c A n) (Fits c (firstLabels c A n) (p.finite j z.1) (p.scale j) z.2) < ENNReal.ofReal ε
  let T : ℝ → ℕ → Set ChartScales := fun ε N => {s | ∀ n ≥ N, Surely p c bound s (Q ε n)}
  have h1 : ∀ ε : ℝ, 0 < ε → scaleLaw p L c bound (⋃ N, T ε N) ≤ 2 * (C * ENNReal.ofReal ε) + ENNReal.ofReal ε := by
    intro ε hε
    have hm : Monotone (T ε) := fun N N' hN s (hs : ∀ n ≥ N, Surely p c bound s (Q ε n)) n hn => hs n (hN.trans hn)
    rw [hm.measure_iUnion]
    refine iSup_le fun N => rare_bound h hc B bound (A := Q ε N) (fun s (hs : ∀ n ≥ N, Surely p c bound s (Q ε n)) => hs N le_rfl) (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)
      (.of_forall fun j => hth j _ ε fun e he => ?_) hε
    have := mem_first.1 he
    exact ⟨hA _ this.1.1, this.2⟩
  have hl : Tendsto (fun ε : ℝ => 2 * (C * ENNReal.ofReal ε) + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have e0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ENNReal.ofReal_zero] at this
    have e1 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := C) e0 (.inr hC.ne)) (.inr (by norm_num))
    simpa using e1.add e0
  have h2 : scaleLaw p L c bound {s | ∀ ε : ℝ, 0 < ε → s ∈ ⋃ N, T ε N} = 0 := by
    refine le_antisymm (ge_of_tendsto hl ?_) zero_le
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (measure_mono fun s (hs : ∀ ε : ℝ, 0 < ε → s ∈ ⋃ N, T ε N) => hs ε hε).trans (h1 ε hε)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with s hs _
  change ¬ ∀ ε : ℝ, 0 < ε → s ∈ ⋃ N, T ε N at hs
  simp only [not_forall, mem_iUnion, not_exists] at hs
  obtain ⟨ε, hε, h3⟩ := hs
  refine ⟨ε, hε, fun N => ?_⟩
  obtain ⟨n, h4⟩ := not_forall.1 (h3 N)
  obtain ⟨h4, h5⟩ := Classical.not_imp.1 h4
  exact ⟨n, h4, h5⟩

end CriticalFK.P2126
#print axioms CriticalFK.P2126.mass_ae
