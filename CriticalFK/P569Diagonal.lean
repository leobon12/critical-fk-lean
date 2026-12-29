import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Find

/-! P569: one deterministic slowly growing index turns qualitative almost sure cutoffs into events of
probability tending to one. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P569

theorem limsup_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ A n) :
    Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0) := by
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => ⋃ m ≥ n, (A m)ᶜ)
    (fun n => (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => (hA m).compl).nullMeasurableSet)
    (fun i j hij => biUnion_subset_biUnion_left fun m (hm : j ≤ m) => hij.trans hm)
    ⟨0, measure_ne_top _ _⟩
  have h2 : μ (⋂ n, ⋃ m ≥ n, (A m)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    intro hev
    obtain ⟨n, hn⟩ := eventually_atTop.1 hev
    obtain ⟨m, hm, hm'⟩ := mem_iUnion₂.1 (mem_iInter.1 hω n)
    exact hm' (hn m hm)
  rw [h2] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
    fun n => measure_mono (subset_iUnion₂_of_subset n le_rfl subset_rfl)

theorem diagonal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A : ℕ → ℕ → Set Ω}
    (hA : ∀ k n, MeasurableSet (A k n)) (h : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∀ᶠ n in atTop, ω ∈ A k n) :
    ∃ κ : ℕ → ℕ, Monotone κ ∧ Tendsto κ atTop atTop ∧ Tendsto (fun n => μ (A (κ n) n)ᶜ) atTop (𝓝 0) := by
  -- the tail events of one level
  let T : ℕ → ℕ → Set Ω := fun k m => ⋂ n ≥ m, A k n
  have hT : ∀ k m, MeasurableSet (T k m) := fun k m =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hA k n
  let B : ℕ → Set Ω := fun k => ⋃ m, T k m
  have hB : ∀ k, MeasurableSet (B k) := fun k => MeasurableSet.iUnion (hT k)
  have hBt : Tendsto (fun k => μ (B k)ᶜ) atTop (𝓝 0) := by
    refine limsup_null hB (h.mono fun ω hω => hω.mono fun k hk => ?_)
    obtain ⟨m, hm⟩ := eventually_atTop.1 hk
    exact mem_iUnion.2 ⟨m, mem_iInter₂.2 fun n hn => hm n hn⟩
  have hTt : ∀ k, Tendsto (fun m => μ (T k m)ᶜ) atTop (𝓝 (μ (B k)ᶜ)) := by
    intro k
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun m => (T k m)ᶜ)
      (fun m => (hT k m).compl.nullMeasurableSet)
      (fun i j hij => compl_subset_compl.2 (biInter_subset_biInter_left fun n (hn : j ≤ n) => hij.trans hn))
      ⟨0, measure_ne_top _ _⟩
    rwa [← compl_iUnion] at h1
  have hex : ∀ k : ℕ, ∃ m, μ (T k m)ᶜ ≤ μ (B k)ᶜ + ((k : ℝ≥0∞) + 1)⁻¹ := fun k => by
    have hlt : μ (B k)ᶜ < μ (B k)ᶜ + ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.inv_ne_zero.2 (by finiteness))
    exact (((hTt k).eventually (gt_mem_nhds hlt)).exists).imp fun _ h => h.le
  choose m hm using hex
  classical
  let κ : ℕ → ℕ := fun n => Nat.findGreatest (fun k => m k ≤ n) n
  have hmono : Monotone κ := fun a b hab => by
    have h1 := Nat.findGreatest_mono_right (fun k => m k ≤ a) hab
    exact h1.trans (Nat.findGreatest_mono_left (fun k (hk : m k ≤ a) => hk.trans hab) b)
  have htop : Tendsto κ atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (max k (m k))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  refine ⟨κ, hmono, htop, ?_⟩
  have hb : ∀ᶠ n in atTop, μ (A (κ n) n)ᶜ ≤ μ (B (κ n))ᶜ + ((κ n : ℝ≥0∞) + 1)⁻¹ := by
    filter_upwards [htop.eventually (eventually_ge_atTop 1)] with n hn
    have h1 : m (κ n) ≤ n := Nat.findGreatest_of_ne_zero (P := fun k => m k ≤ n) rfl (by omega)
    exact (measure_mono (compl_subset_compl.2 (biInter_subset_of_mem h1))).trans (hm _)
  have h0 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hlim := (hBt.add h0).comp htop
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le) hb

#print axioms diagonal
end CriticalFK.P569
