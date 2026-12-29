import CriticalFK.P488Kernel

/-! P711: the resolved relation `S48.FullNear`: monotone in `ε`, stronger than `S48.Near`; the kernels of P488 for it. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P711
open S48 P488

section Mono
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

lemma AreaNear.mono {ε ε' : ℝ} (h : ε ≤ ε') {R : Set ℂ} {D : S08.Filling} {F : Frame D} {y : LoopDisk}
    (H : AreaNear ε R F y) : AreaNear ε' R F y := fun S hS =>
  (measure_mono (sdiff_subset_sdiff_right (Metric.thickening_mono h _))).trans
    ((H S hS).trans (add_le_add (measure_mono (Metric.thickening_mono h _)) (ENNReal.ofReal_le_ofReal h)))

theorem FullNear.mono {ε ε' : ℝ} (h : ε ≤ ε') {d : ℕ} {x : FDisk} {ω : Ω} (hr : Regular T d ω)
    (H : FullNear T d ε x ω) : FullNear T d ε' x ω := by
  obtain ⟨F, h1, h2, h3⟩ := H
  exact ⟨F, SpatialNear.mono h h1, AreaNear.mono h h2, TreeNear.mono h d _ _ _ _ hr h3⟩

lemma SpatialNear.unresolved {ε : ℝ} {D : S08.Filling} {F : Frame D} {y : LoopDisk} (𝒦 : Set (Set ℂ))
    (H : SpatialNear ε ∅ F y) : SpatialNear ε 𝒦 F y := by
  obtain ⟨h1, h2, A, B, e, h3, h4, h5, h6⟩ := H
  exact ⟨h1, fun t => (h2 t).imp id fun h => absurd h InsideOne.empty, A, B, e, h3, h4,
    fun i hi hc => (h5 i hi hc).imp id fun h => absurd h InsideOne.empty,
    fun j hj => (h6 j hj).imp id fun h => absurd h InsideOne.empty⟩

/-- Resolved nearness is nearness. -/
theorem FullNear.near {ε : ℝ} {d : ℕ} {x : FDisk} {ω : Ω} (H : FullNear T d ε x ω) : Near T d ε x ω := by
  obtain ⟨F, h1, -, h3⟩ := H
  exact ⟨F, SpatialNear.unresolved _ h1, h3⟩

/-- The conclusion of `DiskTheorem` for one tree and one depth. -/
def CoupledFull (T : TreeSpace Ω) (d : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in atTop, P191.CoupledUpTo ε (finiteLaw k) T.law (FullNear T d ε)

end Mono

section Kernel
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {T : TreeSpace Ω}

/-- The kernels of P488, with the full relation. -/
theorem exists_kernel_full (hT : IsDiskTree T) {d : ℕ} (hc : CoupledFull T d) :
    ∃ (H : ℕ → Ω → I → FDisk) (B : ℕ → Set (Ω × I)) (δ : ℕ → ℝ), (∀ p, Measurable (Function.uncurry (H p))) ∧
      (∀ p, (T.law.prod volume).map (Function.uncurry (H p)) = finiteLaw p) ∧ (∀ p, MeasurableSet (B p)) ∧
      Tendsto (fun p => (T.law.prod volume) (B p)) atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ p z, z ∉ B p → FullNear T d (δ p) (H p z.1 z.2) z.1 := by
  have := hT.1
  let A : ℕ → ℕ → Prop := fun l p => P191.CoupledUpTo (ep l) (finiteLaw p) T.law (FullNear T d (ep l))
  let L : ℕ → ℕ := fun p => Nat.findGreatest (fun l => A l p) p
  have h1 : ∀ p, ∃ (H : Ω → I → FDisk) (B : Set (Ω × I)), Measurable (Function.uncurry H) ∧
      (T.law.prod volume).map (Function.uncurry H) = finiteLaw p ∧ MeasurableSet B ∧
      (A (L p) p → (T.law.prod volume) B ≤ ENNReal.ofReal (ep (L p))) ∧
      ∀ z, z ∉ B → FullNear T d (ep (L p)) (H z.1 z.2) z.1 := by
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

end Kernel

end CriticalFK.P711
#print axioms CriticalFK.P711.exists_kernel_full
