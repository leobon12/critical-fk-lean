import CriticalFK.P1594Fan
import CriticalFK.P1715
import CriticalFK.P1664Rules

/-! P1594: a set of words which is rare for the peeling is rare for the caller at every address of the
freely mixed pair. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1594
open I01 S03 S48 P659 P1664 P1715

theorem kid_side {x : PalmSample} (ht : x.2.2.2 = false) (s : Bool) (fs : ℕ → List Rule) (f : Rule) {D}
    (hD : palmFound x s fs (fun _ => .kid f) = some D) : 0 < (codeDisk (readCode x) s).1 := by
  obtain ⟨e, -, he⟩ := chosen_cut P660.ring_law x ht
  rw [palmFound_cut he s] at hD
  refine kid_pos (P656.fresh_valid (ringDisk e x.2.2 s) ?_ true) hD
  refine e.symm.injective.comp ?_
  cases s
  · exact Sum.inl_injective.comp Sum.inl_injective
  · exact Sum.inl_injective.comp Sum.inr_injective

/-- **One side of the pair.** -/
theorem pair_word {δ : ℝ≥0∞} {B : Set (List F14.Step)} (h : ∀ b, S08.peelingSequenceLaw b {s | stopWord s ∈ B} ≤ δ)
    {P : ℝ} (hP : 0 < P) (s : Bool) (fs : ℕ → List Rule) :
    pairLaw P {x | ∃ D, palmFound x s fs (fun _ => .kid (ind B)) = some D} ≤ δ := by
  set G : Set (P191.CutCode × (Bool → Seeds)) := ⋃ C, codeHit s fs (fun _ => .kid (ind B)) C with hG
  have hGm : MeasurableSet G := .iUnion fun C => codeHit_measurable s fs _ C
  have h1 : pairLaw P {x | ∃ D, palmFound x s fs (fun _ => .kid (ind B)) = some D} ≤
      (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) G := by
    rw [← code_tapes_law P660.ring_law hP, Measure.map_apply (readCode_measurable.prodMk (tapes_measurable _)) hGm]
    have hbit : ∀ᵐ x ∂pairLaw P, x.2.2.2 = false := ae_iff.2 (bit_null P)
    refine measure_mono_ae ?_
    filter_upwards [hbit, dense_pair hP, dense_tapes hP s] with x ht hx hy
    rintro ⟨D, hD⟩
    have hp := kid_side ht s fs _ hD
    refine mem_iUnion.2 ⟨D.filling, hp, ?_⟩
    have h := (P1715.keys_good P660.ring_law x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2 s hp hx hy fs _ D.filling
      ⟨D, hD, rfl⟩
    change ((codeDisk (readCode x) s, tapes P660.ring_law x s) : FanInput) ∈
      fanHit none (fs (palmBlue x)) (.kid (ind B)) D.filling at h
    rw [blue_eq P660.ring_law ht] at h
    exact h
  have h2 : ∀ p : ℕ × ℕ, P660.cellLaw p G ≤ δ := by
    intro p
    have hs : ∀ z : P191.CutCode × (Bool → Seeds), z.1.1 = p → (codeDisk z.1 s).1 = sideOf s p := by
      rintro z rfl; cases s <;> rfl
    by_cases hp : 0 < sideOf s p
    · refine le_trans ?_ (fan_word h (fs p.1) (sideOf s p) hp none fun _ h => by cases h)
      have hm : Measurable fun z : P191.CutCode × (Bool → Seeds) => ((codeDisk z.1 s, z.2 s) : FanInput) :=
        ((measurable_of_countable fun c : P191.CutCode => codeDisk c s).comp measurable_fst).prodMk
          ((measurable_pi_apply s).comp measurable_snd)
      rw [← cell_side s p, Measure.map_apply hm (any_measurable _ _ _)]
      refine measure_mono_ae ?_
      filter_upwards [cell_index p] with z hz h
      obtain ⟨C, h⟩ := mem_iUnion.1 h
      have h2 := h.2
      rw [hz] at h2
      exact mem_iUnion.2 ⟨C, h2⟩
    · refine le_of_eq_of_le (measure_mono_null (t := {z | ¬ z.1.1 = p}) (fun z h hz => hp ?_)
        (ae_iff.1 (cell_index p))) zero_le
      obtain ⟨C, h⟩ := mem_iUnion.1 h
      rw [← hs z hz]
      exact h.1
  refine h1.trans ?_
  have hν := P660.index_prob hP
  rw [P660.mixed_eq, Measure.bind_apply hGm (Measurable.of_discrete).aemeasurable]
  exact (lintegral_mono h2).trans (by simp)

/-- **Every address.** -/
theorem address_word {δ : ℝ≥0∞} {B : Set (List F14.Step)} (h0 : [] ∉ B)
    (h : ∀ b, S08.peelingSequenceLaw b {s | stopWord s ∈ B} ≤ δ) {P : ℝ} (hP : 0 < P) (a : S12.Address) :
    pairLaw P {x | word x a ∈ B} ≤ δ := by
  refine le_trans (measure_mono fun x hx => ?_) (pair_word h hP (P1664.sideOf a) (rulesOf a))
  have hx : word x a ∈ B := hx
  cases hc : mosaicCaller x a with
  | none =>
    have : word x a = [] := by simp [word, mosaicTrace, hc]
    exact absurd (this ▸ hx) h0
  | some c =>
    have e : word x a = callerSteps x.2.1 c := by simp [word, mosaicTrace, hc, callerSteps]
    rw [e] at hx
    change ∃ D, _
    rw [palmFound_eq hc]
    have hi : ind B (callerSteps x.2.1 c) = some 0 := ite_eq_left hx
    change ∃ D, ((ind B (callerSteps x.2.1 c)).bind fun i => ((callerTrace x.2.1 c)[i]?).map (·.child)) = some D
    rw [hi]
    cases ht : callerTrace x.2.1 c with
    | nil => exact absurd (show callerSteps x.2.1 c = [] by simp [callerSteps, ht]) fun h => h0 (h ▸ hx)
    | cons e l => simp

end CriticalFK.P1594
