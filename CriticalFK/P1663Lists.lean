import CriticalFK.P1663Modes
import CriticalFK.P348Seeds

/-! P1663: independent lists of slots, flat on a set. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P1193

/-- One entry of a list: it has the same mass at all slots `0 < s < k` of `E` and none at the others. (Slot 0 is the source; it is
never a target, so its mass is free.) -/
def Flat (k : ℕ) (E : Set ℕ) (κ : Measure ℕ) : Prop :=
  IsProbabilityMeasure κ ∧ ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ ∀ s < k, 0 < s → κ {s} = if s ∈ E then θ else 0

instance slots_prob (κ : Measure ℕ) [IsProbabilityMeasure κ] : IsProbabilityMeasure (slotsLaw κ) := by unfold slotsLaw; infer_instance

theorem slots_map (κ : Measure ℕ) [IsProbabilityMeasure κ] (f : ℕ → ℕ) :
    (slotsLaw κ).map (fun τ j => f (τ j)) = slotsLaw (κ.map f) := by
  have hf : Measurable f := measurable_of_countable f
  have : IsProbabilityMeasure (κ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hg : Measurable fun (τ : ℕ → ℕ) j => f (τ j) := measurable_pi_iff.2 fun j => hf.comp (measurable_pi_apply j)
  rw [Measure.map_apply hg (.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun (τ : ℕ → ℕ) j => f (τ j)) ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi fun i => f ⁻¹' t i := by ext τ; simp [Set.mem_pi]
  rw [e, slotsLaw, Measure.infinitePi_pi _ fun i _ => hf (ht i)]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply hf (ht i)).symm

/-- A set of positive mass is hit. -/
theorem hit_ae {κ : Measure ℕ} [IsProbabilityMeasure κ] {H : Set ℕ} (h : κ H ≠ 0) : ∀ᵐ τ ∂slotsLaw κ, ∃ j, τ j ∈ H := by
  have h1 : κ Hᶜ < 1 := by
    rw [prob_compl_eq_one_sub .of_discrete]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h
  have h2 (n : ℕ) : slotsLaw κ {τ | ¬ ∃ j, τ j ∈ H} ≤ κ Hᶜ ^ n := by
    have h3 := Measure.infinitePi_pi (fun _ : ℕ => κ) (s := Finset.range n) (t := fun _ => Hᶜ) fun _ _ => .of_discrete
    rw [Finset.prod_const, Finset.card_range] at h3
    rw [← h3]
    refine measure_mono fun τ hτ i _ => ?_
    simp only [mem_ofPred_eq, not_exists] at hτ
    exact hτ i
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1) h2) zero_le

/-- No entry is at a slot which is not in `E`. -/
theorem flat_ae {k : ℕ} {E : Set ℕ} {κ : Measure ℕ} (h : Flat k E κ) : ∀ᵐ τ ∂slotsLaw κ, ∀ j, τ j < k → 0 < τ j → τ j ∈ E := by
  obtain ⟨hp, θ, -, h1⟩ := h
  have h2 : ∀ᵐ s ∂κ, s < k → 0 < s → s ∈ E := by
    rw [ae_iff_of_countable]
    intro s hs hk h0
    by_contra hE
    rw [h1 s hk h0, ite_eq_right hE] at hs
    exact hs rfl
  refine ae_all_iff.2 fun j => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => κ) j).quasiMeasurePreserving.ae h2

/-- The list of a detached disk is flat on the slots which it keeps. -/
theorem flat_pass {k : ℕ} {E : Set ℕ} {κ : Measure ℕ} (h : Flat k E κ) {q : Word} (hq : q.1.perimeter = k) (e : ℕ) :
    Flat (P909.sizeAt q e) (kept q e (E ∩ Iio k)) (κ.map (pass k q e)) := by
  obtain ⟨hp, θ, h0, h1⟩ := h
  have hf : Measurable (pass k q e) := measurable_of_countable _
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, θ, h0, fun s' hs' _ => ?_⟩
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  -- a slot of the detached disk comes from one slot of the root
  have key : ∀ s, pass k q e s = s' ↔ s < k ∧ childSpot q e s = some s' := by
    intro s
    unfold pass
    by_cases hs : s < k
    · rw [min_eq_left hs.le]
      rcases Option.eq_none_or_eq_some (childSpot q e s) with h2 | ⟨r, h2⟩
      · simp [h2]; omega
      · simp [h2, hs]
    · rw [min_eq_right (by omega), childSpot_none (spot_dead (.inr hq.le))]
      simp [hs]; omega
  have hpos : ∀ s r, childSpot q e s = some r → 0 < s := fun s r h => by
    by_contra h2
    rw [childSpot_none (spot_dead (.inl (by omega)))] at h; cases h
  by_cases hE : s' ∈ kept q e (E ∩ Iio k)
  · obtain ⟨s, ⟨hsE, hsk⟩, hs⟩ := hE
    have hh : s' ∈ kept q e (E ∩ Iio k) := ⟨s, ⟨hsE, hsk⟩, hs⟩
    have e1 : pass k q e ⁻¹' {s'} = {s} := by
      ext r
      simp only [mem_preimage, mem_singleton_iff, key]
      exact ⟨fun h => childSpot_inj h.2 hs, fun h => h ▸ ⟨hsk, hs⟩⟩
    rw [e1, h1 s hsk (hpos _ _ hs), ite_eq_left hsE, ite_eq_left hh]
  · rw [ite_eq_right hE]
    refine le_antisymm ((measure_mono (t := {s | s < k ∧ 0 < s ∧ s ∉ E}) fun r hr => ?_).trans (le_of_eq ?_)) zero_le
    · have hr' := (key r).1 hr
      exact ⟨hr'.1, hpos _ _ hr'.2, fun h => hE ⟨r, ⟨h, hr'.1⟩, hr'.2⟩⟩
    · refine (measure_null_iff_singleton (to_countable _)).2 fun s hs => ?_
      rw [h1 s hs.1 hs.2.1, ite_eq_right hs.2.2]

theorem slots_cons (κ : Measure ℕ) [IsProbabilityMeasure κ] {F : (ℕ → ℕ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ, F σ ∂slotsLaw κ = ∑' t, κ {t} * ∫⁻ τ, F (put [t] τ) ∂slotsLaw κ := by
  have h := P348.infinitePi_head_tail κ
  have hm : Measurable fun ω : ℕ → ℕ => (ω 0, fun n => ω (n + 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun n => measurable_pi_apply _)
  have hc : Measurable fun p : ℕ × (ℕ → ℕ) => put [p.1] p.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    cases j with
    | zero => simpa [put] using measurable_fst
    | succ j =>
      have h : Measurable fun p : ℕ × (ℕ → ℕ) => p.2 j := (measurable_pi_apply j).comp measurable_snd
      simpa [put] using h
  have e : ∀ ω : ℕ → ℕ, put [ω 0] (fun n => ω (n + 1)) = ω := fun ω => by funext j; cases j <;> simp [put]
  calc _ = ∫⁻ ω, F (put [ω 0] (fun n => ω (n + 1))) ∂slotsLaw κ := by simp only [e]
    _ = ∫⁻ p, F (put [p.1] p.2) ∂κ.prod (slotsLaw κ) := by
        change _ = ∫⁻ p, F (put [p.1] p.2) ∂κ.prod (Measure.infinitePi fun _ : ℕ => κ)
        rw [← h]
        exact (lintegral_map (f := fun p : ℕ × (ℕ → ℕ) => F (put [p.1] p.2)) (hF.comp hc) hm).symm
    _ = ∫⁻ t, ∫⁻ τ, F (put [t] τ) ∂slotsLaw κ ∂κ := lintegral_prod _ (hF.comp hc).aemeasurable
    _ = _ := by rw [lintegral_countable']; simp_rw [mul_comm]

theorem put_put (p p' : List ℕ) (τ : ℕ → ℕ) : put p (put p' τ) = put (p ++ p') τ := by
  funext j
  by_cases h : j < p.length
  · have h' : j < (p ++ p').length := by simp; omega
    rw [put_lt h, put_lt h', List.getElem_append_left h]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [put_add]
    simp only [put, List.length_append]
    rw [List.getElem?_append_right (by omega), show p.length + i - p.length = i by omega, show p.length + i - (p.length + p'.length) = i - p'.length by omega]

end CriticalFK.P1663
