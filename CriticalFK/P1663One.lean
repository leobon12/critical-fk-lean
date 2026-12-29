import CriticalFK.P1663Sound
import CriticalFK.P910Branch
import CriticalFK.P480Stop

/-! P1663: one step of an entry with a fixed list, as an inequality of probabilities (from `P1193.FiniteBranch`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P1193 S48

instance : Countable Word := by
  have := P163.countable_step
  have := P163.countable_lengths
  infer_instance

instance fan_prob (k : ℕ) : IsProbabilityMeasure (fanLaw k) := P910.fan_prob k

/-- Probability that an entry with the mode `m` is not sound. -/
def lossAt (ρ : ℝ) (k : ℕ) (m : EntryMode) (a : S12.Address) : ℝ≥0∞ :=
  fanLaw k {x | ¬ Sound ρ k (paths (P564.entryTree 2 x.1 x.2 m)) a}

/-- The same below the detached disk of rank `i`; 1 if this disk is not fine. -/
def lossBelow (n : ℕ) (ρ₁ ρ₂ : ℝ) (k : ℕ) (E : Set ℕ) (i : ℕ) (a : S12.Address) (m : EntryMode) (q : Word) : ℝ≥0∞ :=
  if FineN n ρ₁ k E i q then lossAt ρ₂ (P909.sizeAt q (P909.pick q i)) (childMode k m q (P909.pick q i)) a else 1

theorem lossAt_le_one (ρ k m a) : lossAt ρ k m a ≤ 1 := prob_le_one

theorem kernel_measurable : Measurable fun q : Word =>
    (Measure.infinitePi fun i => P564.freshDisk (some (P909.sizeAt q i))).map (Prod.mk q) := measurable_of_countable _

theorem split_ae {k : ℕ} {m : EntryMode} {Q : Measure (S48.FanInput × Word × (ℕ → S48.FanInput))}
    (h : Q.map Prod.snd = (rootLaw k m).bind (fun q =>
        (Measure.infinitePi fun i => P564.freshDisk (some (P909.sizeAt q i))).map (Prod.mk q))) :
    ∀ᵐ v ∂Q, v.2.1.1 = splitAt k m := by
  have hs : MeasurableSet {v : Word × (ℕ → S48.FanInput) | ¬ v.1.1 = splitAt k m} :=
    measurable_fst (MeasurableSet.of_discrete (s := {q : Word | ¬ q.1 = splitAt k m}))
  have h4 : ∀ᵐ q ∂rootLaw k m, q.1 = splitAt k m := by
    unfold rootLaw
    rw [ae_map_iff (measurable_const.prodMk P480.stopWord_measurable).aemeasurable .of_discrete]
    exact .of_forall fun _ => rfl
  have h3 : ∀ᵐ v ∂Q.map Prod.snd, v.1.1 = splitAt k m := by
    rw [ae_iff, h, Measure.bind_apply hs kernel_measurable.aemeasurable, lintegral_eq_zero_iff' (measurable_of_countable _).aemeasurable]
    filter_upwards [h4] with q hq
    rw [Measure.map_apply measurable_prodMk_left hs]
    simp [hq]
  exact ae_of_ae_map measurable_snd.aemeasurable h3

theorem one_step (n : ℕ) (hB : FiniteBranch) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h1' : ρ₁ ≤ 1) (h2 : 0 < ρ₂) {k : ℕ} (hk : 2 ≤ k) {m : EntryMode}
    (hm : m.1 = false) (ha : 0 < aim k m) (hq : (splitAt k m).perimeter = k) (E : Set ℕ) (i : ℕ) (a : S12.Address) :
    lossAt (ρ₁ * ρ₂) k m (i :: a) ≤ ∫⁻ q, lossBelow n ρ₁ ρ₂ k E i a m q ∂rootLaw k m := by
  obtain ⟨Q, hQ, q1, q2, q3⟩ := hB k hk m hm ha
  let H : Set (Word × (ℕ → S48.FanInput)) := {v | ¬ FineN n ρ₁ k E i v.1 ∨
    ¬ Sound ρ₂ (P909.sizeAt v.1 (P909.pick v.1 i)) (paths (P564.entryTree 2 (v.2 (P909.pick v.1 i)).1 (v.2 (P909.pick v.1 i)).2
      (childMode k m v.1 (P909.pick v.1 i)))) a}
  have hsec (q : Word) : MeasurableSet {y : ℕ → S48.FanInput | (q, y) ∈ H} := by
    refine MeasurableSet.union (s₁ := {_y | ¬ FineN n ρ₁ k E i q}) (.const _) ?_
    have hp : Measurable fun y : ℕ → S48.FanInput => y (P909.pick q i) := measurable_pi_apply _
    exact hp (bad_measurable' ρ₂ (P909.sizeAt q (P909.pick q i)) (childMode k m q (P909.pick q i)) a)
  have hH : MeasurableSet H := by
    have e : H = ⋃ q : Word, {q} ×ˢ {y | (q, y) ∈ H} := by ext ⟨q, y⟩; simp
    rw [e]
    exact .iUnion fun q => (measurableSet_singleton q).prod (hsec q)
  have hsplit := split_ae q2
  calc lossAt (ρ₁ * ρ₂) k m (i :: a) = Q {v | ¬ Sound (ρ₁ * ρ₂) k (paths (P564.entryTree 2 v.1.1 v.1.2 m)) (i :: a)} := by
        have : fanLaw k = Q.map Prod.fst := q1.symm
        rw [lossAt, this, Measure.map_apply measurable_fst (bad_measurable' _ _ _ _)]; rfl
    _ ≤ Q (Prod.snd ⁻¹' H) := by
        refine measure_mono_ae ?_
        filter_upwards [q3, hsplit] with v hv hs hbad
        by_contra hn
        have hn' : ¬ (¬ FineN n ρ₁ k E i v.2.1 ∨ _) := hn
        rw [not_or, not_not, not_not] at hn'
        exact hbad (sound_step h1 h1' h2 (by rw [hs, hq]) (splits_root hv) (splits_child hv hn'.1.2.1 ((Nat.le_add_right _ 2).trans_lt hn'.1.2.2.1)) hn'.1 hn'.2)
    _ = ∫⁻ q, (Measure.infinitePi fun i => P564.freshDisk (some (P909.sizeAt q i))) {y | (q, y) ∈ H} ∂rootLaw k m := by
        rw [← Measure.map_apply measurable_snd hH, q2, Measure.bind_apply hH kernel_measurable.aemeasurable]
        exact lintegral_congr fun q => Measure.map_apply measurable_prodMk_left hH
    _ ≤ _ := by
        refine lintegral_mono fun q => ?_
        have : ∀ i, IsProbabilityMeasure (P564.freshDisk (some (P909.sizeAt q i))) := fun i => P564.freshDisk_probability _
        unfold lossBelow
        split_ifs with hf
        · refine (measure_mono (t := Function.eval (P909.pick q i) ⁻¹' {z : S48.FanInput | ¬ Sound ρ₂ (P909.sizeAt q (P909.pick q i))
            (paths (P564.entryTree 2 z.1 z.2 (childMode k m q (P909.pick q i)))) a}) fun y hy => ?_).trans (le_of_eq ?_)
          · exact hy.resolve_left (not_not.2 hf)
          · exact (measurePreserving_eval_infinitePi (fun i => P564.freshDisk (some (P909.sizeAt q i))) (P909.pick q i)).measure_preimage
              (bad_measurable' _ _ _ _).nullMeasurableSet
        · exact prob_le_one

/-- The root itself. -/
theorem one_root (hB : FiniteBranch) {ρ : ℝ} (h1 : ρ ≤ 1) {k : ℕ} (hk : 2 ≤ k) {m : EntryMode}
    (hm : m.1 = false) (ha : 0 < aim k m) (hq : (splitAt k m).perimeter = k) (hs : ∀ s, ρ * k ≤ (splitAt k m).get s + 1) :
    lossAt ρ k m [] = 0 := by
  obtain ⟨Q, hQ, q1, q2, q3⟩ := hB k hk m hm ha
  have : fanLaw k = Q.map Prod.fst := q1.symm
  rw [lossAt, this, Measure.map_apply measurable_fst (bad_measurable' _ _ _ _)]
  have hsplit := split_ae q2
  refine measure_mono_null (fun v hv => hv) ((ae_iff (p := fun v : S48.FanInput × Word × (ℕ → S48.FanInput) => Sound ρ k (paths (P564.entryTree 2 v.1.1 v.1.2 m)) [])).1 ?_)
  filter_upwards [q3, hsplit] with v hv h3
  exact sound_nil h1 (by rw [h3, hq]) (splits_root hv) (by rw [h3]; exact hs)

end CriticalFK.P1663
