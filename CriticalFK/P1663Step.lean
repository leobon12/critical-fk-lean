import CriticalFK.P1663One
import CriticalFK.P1663Lists
import CriticalFK.P488Words

/-! P1663: one step of an entry with an independent list, and the mean over the first target. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P1193 S48

/-- Probability that an entry with the list `p` followed by an independent one is not sound. -/
def loss (ρ : ℝ) (k : ℕ) (κ : Measure ℕ) (a : S12.Address) (p : List ℕ) : ℝ≥0∞ :=
  ∫⁻ τ, lossAt ρ k (slotMode k (put p τ)) a ∂slotsLaw κ

theorem put_measurable (p : List ℕ) : Measurable (put p) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j < p.length
  · simp only [put_lt h]; exact measurable_const
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    simp only [put_add]; exact measurable_pi_apply i

theorem lossAt_measurable (ρ : ℝ) (k n : ℕ) (a : S12.Address) : Measurable fun σ => lossAt ρ k (slotMode n σ) a :=
  measurable_measure_prodMk_left (bad_measurable ρ k n a)

theorem loss_le_one (ρ k κ a p) [IsProbabilityMeasure κ] : loss ρ k κ a p ≤ 1 :=
  (lintegral_mono fun _ => lossAt_le_one _ _ _ _).trans (by simp)

/-- What is known of the shorter address: every fresh entry and every entry with a wide flat list is good. -/
def Small (n : ℕ) (ρ₁ ρ₂ : ℝ) (k : ℕ) (a : S12.Address) (c : ℝ≥0∞) : Prop :=
  (∀ m : EntryMode, m.1 = true → lossAt ρ₂ k m a ≤ c) ∧
  ∀ E κ p, E.Nonempty → Broad ρ₁ k n E → Flat k E κ → (∀ s ∈ p, Dead k s) → loss ρ₂ k κ a p ≤ c

/-- Below a fine disk. -/
theorem below_le {n : ℕ} {ρ₁ ρ₂ : ℝ} {k : ℕ} (hk : 0 < k) {E : Set ℕ} {κ : Measure ℕ} (hκ : Flat k E κ) {p : List ℕ}
    {a : S12.Address} {c : ℝ≥0∞} {q : Word} (hq : q.1.perimeter = k) (hp : ∀ s ∈ p, Dead k s ∨ s = q.1.left + 1) (e : ℕ)
    (hb : Broad ρ₁ (P909.sizeAt q e) n (kept q e (E ∩ Iio k))) (hc : Small n ρ₁ ρ₂ (P909.sizeAt q e) a c) :
    ∫⁻ τ, lossAt ρ₂ (P909.sizeAt q e) (childMode k (slotMode k (put p τ)) q e) a ∂slotsLaw κ ≤ c := by
  have := hκ.1
  -- no label of the prefix is in the detached disk
  have hdead : ∀ s ∈ p, childSpot q e (min s k) = none := fun s hs => by
    refine childSpot_none ?_
    rcases hp s hs with h | rfl
    · refine spot_dead ?_
      rw [hq]; unfold Dead at *; omega
    · rw [min_eq_left (by rw [← hq]; unfold S08.SideLengths.perimeter; omega)]
      exact spot_target _
  have hput : ∀ τ : ℕ → ℕ, (∃ j, (childSpot q e (min (put p τ j) k)).isSome) ↔ ∃ j, (childSpot q e (min (τ j) k)).isSome := by
    refine fun τ => ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ⟨p.length + j, by rwa [put_add]⟩⟩
    by_cases h : j < p.length
    · rw [put_lt h, hdead _ (List.getElem_mem h)] at hj; cases hj
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      exact ⟨i, by rwa [put_add] at hj⟩
  have hin : ∀ τ : ℕ → ℕ, (∀ j, τ j < k → 0 < τ j → τ j ∈ E) → ∀ j s', childSpot q e (min (τ j) k) = some s' → τ j ∈ E ∩ Iio k ∧ childSpot q e (τ j) = some s' := by
    intro τ hτ j s' hs
    by_cases h : τ j < k
    · rw [min_eq_left h.le] at hs
      refine ⟨⟨hτ j h ?_, h⟩, hs⟩
      by_contra h2
      rw [childSpot_none (spot_dead (.inl (by omega)))] at hs; cases hs
    · rw [min_eq_right (by omega), childSpot_none (spot_dead (.inr hq.le))] at hs; cases hs
  rcases (kept q e (E ∩ Iio k)).eq_empty_or_nonempty with hw | hw
  · refine (lintegral_mono_ae (g := fun _ => c) ?_).trans (by simp)
    filter_upwards [flat_ae hκ] with τ hτ
    rw [childMode_eq hk, ite_eq_right]
    · exact hc.1 _ rfl
    · rw [hput]
      rintro ⟨j, hj⟩
      obtain ⟨s', hs⟩ := Option.isSome_iff_exists.1 hj
      obtain ⟨h1, h2⟩ := hin τ hτ j s' hs
      exact (eq_empty_iff_forall_notMem.1 hw s') ⟨_, h1, h2⟩
  · have hflat := flat_pass hκ hq e
    -- some label is in the detached disk
    have hhit : ∀ᵐ τ ∂slotsLaw κ, ∃ j, (childSpot q e (min (τ j) k)).isSome := by
      obtain ⟨s'', s, ⟨hs, hsk⟩, hs'⟩ := hw
      obtain ⟨-, θ, h0, h1⟩ := hκ
      have h2 : κ {s} ≠ 0 := by
        rw [h1 s hsk ?_, ite_eq_left hs]
        · exact h0
        · by_contra h2
          rw [childSpot_none (spot_dead (.inl (by omega)))] at hs'; cases hs'
      filter_upwards [hit_ae h2] with τ ⟨j, hj⟩
      obtain rfl : τ j = s := hj
      have hsk' : τ j < k := hsk
      exact ⟨j, by rw [min_eq_left hsk'.le, hs']; rfl⟩
    calc _ = ∫⁻ τ, lossAt ρ₂ (P909.sizeAt q e) (slotMode (P909.sizeAt q e) (put (p.map (pass k q e)) fun j => pass k q e (τ j))) a ∂slotsLaw κ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hhit] with τ hτ
          rw [childMode_eq hk, ite_eq_left ((hput τ).2 hτ), put_map]
      _ = loss ρ₂ (P909.sizeAt q e) (κ.map (pass k q e)) a (p.map (pass k q e)) := by
          have hm : Measurable fun τ : ℕ → ℕ => lossAt ρ₂ (P909.sizeAt q e) (slotMode (P909.sizeAt q e) (put (p.map (pass k q e)) τ)) a :=
            (lossAt_measurable _ _ _ _).comp (put_measurable _)
          rw [loss, ← slots_map, lintegral_map hm]
          exact measurable_pi_iff.2 fun j => (measurable_of_countable (pass k q e)).comp (measurable_pi_apply j)
      _ ≤ c := by
          refine hc.2 _ _ _ hw hb hflat fun s hs => ?_
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
          exact .inr (pass_dead hq (hp r hr)).ge

theorem split_eq {k t : ℕ} (ht : 0 < t) (htk : t < k) {p : List ℕ} (hp : ∀ s ∈ p, Dead k s) (τ : ℕ → ℕ) :
    splitAt k (slotMode k (put (p ++ [t]) τ)) = ⟨t - 1, k - t - 1⟩ := by unfold splitAt; rw [aim_put ht htk hp]

/-- **One step**, when the first target is given. -/
theorem step_le {n : ℕ} (hB : FiniteBranch) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h1' : ρ₁ ≤ 1) (h2 : 0 < ρ₂) {k : ℕ} {E F : Set ℕ} {κ : Measure ℕ}
    (hκ : Flat k E κ) {i : ℕ} {a : S12.Address} {c : ℝ≥0∞} (hc : ∀ k' : ℕ, ρ₁ * k ≤ k' → Small n ρ₁ ρ₂ k' a c) {p : List ℕ}
    (hp : ∀ s ∈ p, Dead k s) {t : ℕ} (ht : 0 < t) (htk : t < k)
    (hF : ∀ q : Word, q.1.left + 1 = t → ∀ e, kept q e (E ∩ Iio k) = kept q e F) :
    loss (ρ₁ * ρ₂) k κ (i :: a) (p ++ [t]) ≤
      S08.peelingSequenceLaw ⟨t - 1, k - t - 1⟩ {s | ¬ FineN n ρ₁ k F i (⟨t - 1, k - t - 1⟩, stopWord s)} + c := by
  have := hκ.1
  set b : S08.SideLengths := ⟨t - 1, k - t - 1⟩ with hb
  have hbk : b.perimeter = k := by simp only [hb, S08.SideLengths.perimeter]; omega
  have hbt : b.left + 1 = t := by simp only [hb]; omega
  let ν : Measure Word := (S08.peelingSequenceLaw b).map fun s => (b, stopWord s)
  have hsm : Measurable fun s : S08.PeelingSequence => (b, stopWord s) := measurable_const.prodMk P480.stopWord_measurable
  have hbl := P480.stopWord_measurable
  have hν : ∀ᵐ q ∂ν, q.1 = b := by
    rw [ae_map_iff hsm.aemeasurable .of_discrete]; exact .of_forall fun _ => rfl
  have hroot : ∀ τ, rootLaw k (slotMode k (put (p ++ [t]) τ)) = ν := fun τ => by
    unfold rootLaw; rw [split_eq ht htk hp]
  have hν1 : ν univ ≤ 1 := by
    rw [Measure.map_apply hsm .univ, preimage_univ]
    have : IsProbabilityMeasure (S08.peelingSequenceLaw b) := (P488.sequences.2.2.1 b).1
    exact prob_le_one
  let G : (ℕ → ℕ) → Word → ℝ≥0∞ := fun τ q => lossBelow n ρ₁ ρ₂ k F i a (slotMode k (put (p ++ [t]) τ)) q
  have hG (q : Word) : Measurable fun τ => G τ q := by
    simp only [G, lossBelow]
    split_ifs
    · simp only [childMode_eq (by omega : 0 < k)]
      have hset : MeasurableSet {τ : ℕ → ℕ | ∃ j, (childSpot q (P909.pick q i) (min (put (p ++ [t]) τ j) k)).isSome} :=
        mex fun j => ((measurable_pi_apply j).comp (put_measurable (p ++ [t])))
          (MeasurableSet.of_discrete (s := {s | (childSpot q (P909.pick q i) (min s k)).isSome}))
      have e : (fun τ => lossAt ρ₂ (P909.sizeAt q (P909.pick q i)) (if ∃ j, (childSpot q (P909.pick q i) (min (put (p ++ [t]) τ j) k)).isSome then
          slotMode (P909.sizeAt q (P909.pick q i)) (fun j => pass k q (P909.pick q i) (put (p ++ [t]) τ j)) else
          (true, signOf q (P909.pick q i), freshMode.2.2)) a) =
        fun τ => if ∃ j, (childSpot q (P909.pick q i) (min (put (p ++ [t]) τ j) k)).isSome then
          lossAt ρ₂ (P909.sizeAt q (P909.pick q i)) (slotMode (P909.sizeAt q (P909.pick q i)) (fun j => pass k q (P909.pick q i) (put (p ++ [t]) τ j))) a else
          lossAt ρ₂ (P909.sizeAt q (P909.pick q i)) (true, signOf q (P909.pick q i), freshMode.2.2) a := by
        funext τ; split_ifs <;> rfl
      rw [e]
      refine Measurable.ite hset ?_ measurable_const
      exact (lossAt_measurable _ _ _ _).comp (measurable_pi_iff.2 fun j =>
        (measurable_of_countable (pass k q (P909.pick q i))).comp ((measurable_pi_apply j).comp (put_measurable (p ++ [t]))))
    · exact measurable_const
  have hmean : ∀ q : Word, q.1 = b → ∫⁻ τ, G τ q ∂slotsLaw κ ≤ {q | ¬ FineN n ρ₁ k F i q}.indicator 1 q + c := by
    intro q hq
    simp only [G, lossBelow]
    by_cases hf : FineN n ρ₁ k F i q
    · simp only [hf, ite_true]
      refine le_add_left (below_le (by omega) hκ (by rw [hq, hbk]) ?_ _ ?_ (hc _ hf.2.2.2.1))
      · intro s hs
        rcases List.mem_append.1 hs with h | h
        · exact .inl (hp s h)
        · exact .inr (by rw [hq, hbt]; exact List.mem_singleton.1 h)
      · rw [hF q (by rw [hq, hbt])]; exact hf.2.2.2.2.2
    · simp only [hf, ite_false]
      rw [indicator_of_mem (by exact hf)]
      simp
  calc loss (ρ₁ * ρ₂) k κ (i :: a) (p ++ [t]) ≤ ∫⁻ τ, ∫⁻ q, G τ q ∂ν ∂slotsLaw κ := by
        refine lintegral_mono fun τ => ?_
        rw [← hroot τ]
        exact one_step n hB h1 h1' h2 (by omega) rfl (by rw [aim_put ht htk hp]; exact ht) (by rw [split_eq ht htk hp]; exact hbk) F i a
    _ = ∫⁻ τ, ∑' q, G τ q * ν {q} ∂slotsLaw κ := by simp_rw [lintegral_countable']
    _ = ∑' q, (∫⁻ τ, G τ q ∂slotsLaw κ) * ν {q} := by
        rw [lintegral_tsum fun q => ((hG q).mul_const _).aemeasurable]
        exact tsum_congr fun q => lintegral_mul_const _ (hG q)
    _ = ∫⁻ q, ∫⁻ τ, G τ q ∂slotsLaw κ ∂ν := (lintegral_countable' _).symm
    _ ≤ ∫⁻ q, ({q | ¬ FineN n ρ₁ k F i q}.indicator 1 q + c) ∂ν := lintegral_mono_ae (hν.mono hmean)
    _ = ν {q | ¬ FineN n ρ₁ k F i q} + c * ν univ := by
        rw [lintegral_add_left (measurable_of_countable _), lintegral_indicator_one .of_discrete, lintegral_const]
    _ ≤ _ := by
        rw [Measure.map_apply hsm .of_discrete]
        exact add_le_add le_rfl (mul_le_of_le_one_right zero_le hν1)

end CriticalFK.P1663
