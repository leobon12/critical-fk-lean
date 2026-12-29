import CriticalFK.P488Near
import CriticalFK.P488Laws
import CriticalFK.P191Couple

/-! P488: the kernels for the matched pieces, one for each integer perimeter, from the hypothesis `Coupled T d`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {T : TreeSpace Ω}

lemma kernel_of_coupled (hT : IsDiskTree T) {p : ℕ} {ε : ℝ} {P : FDisk → Ω → Prop}
    (h : P191.CoupledUpTo ε (finiteLaw p) T.law P) :
    ∃ (H : Ω → I → FDisk) (B : Set (Ω × I)), Measurable (Function.uncurry H) ∧
      (T.law.prod volume).map (Function.uncurry H) = finiteLaw p ∧ MeasurableSet B ∧
      (T.law.prod volume) B ≤ ENNReal.ofReal ε ∧ ∀ z, z ∉ B → P (H z.1 z.2) z.1 := by
  have := hT.1
  obtain ⟨Q, hQ, h1, h2, h3⟩ := h
  obtain ⟨f, hf, h4⟩ := P191.noise (Q := Q)
  rw [h2] at h4
  have hm : Measurable fun z : Ω × I => (f z.1 z.2, z.1) := hf.prodMk measurable_fst
  refine ⟨f, (fun z : Ω × I => (f z.1 z.2, z.1)) ⁻¹' toMeasurable Q {z | ¬ P z.1 z.2}, hf, ?_,
    hm (measurableSet_toMeasurable _ _), ?_, fun z hz => ?_⟩
  · rw [← h1, ← h4, Measure.map_map measurable_fst hm]; rfl
  · rw [← Measure.map_apply hm (measurableSet_toMeasurable _ _), h4, measure_toMeasurable]; exact h3
  · by_contra hc
    exact hz (subset_toMeasurable Q {z | ¬ P z.1 z.2} hc)

theorem exists_kernel (hT : IsDiskTree T) {d : ℕ} (hc : Coupled T d) :
    ∃ (H : ℕ → Ω → I → FDisk) (B : ℕ → Set (Ω × I)) (δ : ℕ → ℝ), (∀ p, Measurable (Function.uncurry (H p))) ∧
      (∀ p, (T.law.prod volume).map (Function.uncurry (H p)) = finiteLaw p) ∧ (∀ p, MeasurableSet (B p)) ∧
      Tendsto (fun p => (T.law.prod volume) (B p)) atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ p z, z ∉ B p → Near T d (δ p) (H p z.1 z.2) z.1 := by
  have := hT.1
  let A : ℕ → ℕ → Prop := fun l p => P191.CoupledUpTo (ep l) (finiteLaw p) T.law (Near T d (ep l))
  let L : ℕ → ℕ := fun p => Nat.findGreatest (fun l => A l p) p
  have h1 : ∀ p, ∃ (H : Ω → I → FDisk) (B : Set (Ω × I)), Measurable (Function.uncurry H) ∧
      (T.law.prod volume).map (Function.uncurry H) = finiteLaw p ∧ MeasurableSet B ∧
      (A (L p) p → (T.law.prod volume) B ≤ ENNReal.ofReal (ep (L p))) ∧
      ∀ z, z ∉ B → Near T d (ep (L p)) (H z.1 z.2) z.1 := by
    intro p
    by_cases h : A (L p) p
    · obtain ⟨H, B, h1, h2, h3, h4, h5⟩ := kernel_of_coupled hT h
      exact ⟨H, B, h1, h2, h3, fun _ => h4, h5⟩
    · obtain ⟨f, hf, hl⟩ := exists_sampler (finiteLaw p)
      refine ⟨fun _ u => f u, univ, hf.comp measurable_snd, ?_, .univ, fun h' => absurd h' h, fun z hz => absurd (mem_univ z) hz⟩
      change (T.law.prod volume).map (f ∘ Prod.snd) = _
      rw [← Measure.map_map hf measurable_snd]
      change ((T.law.prod volume).snd).map f = _
      rw [Measure.snd_prod, hl]
  choose H B h2 h3 h4 h5 h6 using h1
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [hc (ep l) (ep_pos l), eventually_ge_atTop l] with p hp hlp
    exact Nat.le_findGreatest hlp hp
  have hA : ∀ᶠ p in atTop, A (L p) p := by
    filter_upwards [hc (ep 0) (ep_pos 0)] with p hp
    exact Nat.findGreatest_spec (P := fun l => A l p) (Nat.zero_le p) hp
  have he : Tendsto (fun p => ep (L p)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hL
  refine ⟨H, B, fun p => ep (L p), h2, h3, h4, ?_, he, h6⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h := fun p => ENNReal.ofReal (ep (L p))) ?_
    (.of_forall fun p => zero_le) (hA.mono fun p hp => h5 p hp)
  simpa using ENNReal.tendsto_ofReal he

end CriticalFK.P488
#print axioms CriticalFK.P488.exists_kernel
