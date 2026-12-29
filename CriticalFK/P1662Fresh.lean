import CriticalFK.P1662Chain
import CriticalFK.P955Swap
import CriticalFK.P804Outline
import CriticalFK.P1662Lists

/-! P1662: the tape of a piece is fresh given the steps, up to the factor 2 for the coin at which the route halts. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P659 F14 P959 P842

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

/-- **Halting costs at most a factor 2** of the chain. -/
theorem chain_halt {l : List (PeelEvent (ST1.representative y.1))} {z z' : PeelState (ST1.representative y.1)}
    (hz : Located z.disk) (hv : z.Valid) {u₀ : Seeds} (h₀ : Chain y u₀ z l z') (hn : nextPeel (y,u₀) z' = none) :
    seedsLaw {u | Chain y u z l z'} ≤ 2 * seedsLaw {u | Chain y u z l z' ∧ nextPeel (y,u) z' = none} := by
  obtain ⟨hz',hv',-⟩ := chain_located h₀ hz hv
  obtain ⟨E,r,hr⟩ := valid_rooted (x := (y,u₀)) hv'
  obtain ⟨d,hd⟩ := active_dart hr
  have hiff (u : Seeds) : nextPeel (y,u) z' = none ↔ P480.HaltS (sd (loopSign u (ringKey z' d))) z'.frame.lengths E := by
    constructor
    · exact halt_side hv' hz'.toPlaced hr hd
    · intro h
      by_contra hn
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hn
      obtain ⟨F,rF,_,hA,hl,hf⟩ := event_step hz' hr hd (nextPeel_some ha)
      have hh := h a.step _ F hA hf
      rw [hl] at hh
      cases hh
  set b := loopSign u₀ (ringKey z' d) with hb
  have h0 := (hiff u₀).1 hn
  rw [← hb] at h0
  by_cases h1 : P480.HaltS (sd !b) z'.frame.lengths E
  · have hall (u : Seeds) : nextPeel (y,u) z' = none := by
      rw [hiff]
      rcases Bool.eq_or_eq_not (loopSign u (ringKey z' d)) b with h | h <;> rw [h]
      · exact h0
      · exact h1
    simp only [hall,and_true]
    exact le_mul_of_one_le_left (zero_le) (by norm_num)
  · -- the other coin reveals a ring inside of the last disk
    let v : Seeds := seedsOf fun _ => !b
    have hv1 : nextPeel (y,v) z' ≠ none := by
      rw [Ne,hiff,loopSign_seedsOf]
      exact h1
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hv1
    have he := nextPeel_some ha
    obtain ⟨F,rF,_,hA,hl,hf⟩ := event_step hz' hr hd he
    have hring : ∃ c t, z'.disk.dart c = .inl t ∧ physicalLoopKey (ST1.representative y.1) t = ringKey z' d := by
      rcases a with ⟨step,inst,C,Z⟩
      cases step with
      | bridge s j =>
        have := h0 _ _ F hA trivial
        rw [hl] at this
        cases this
      | face s runs =>
        cases inst with
        | bridge => exact absurd he.2.2.2.2 id
        | face s' degree xs co =>
          obtain ⟨_,_,⟨hk,hsum,hper,e,hm,_,_,_,_,i,t,ht,_⟩,_⟩ := he.2.2.2.2
          have hh := ring_key hz' hv' hd hk hsum hper hm i ((runWord s runs)[i])
          rw [ht] at hh
          exact ⟨_,t,ht,hh⟩
    obtain ⟨c,t,hct,ht⟩ := hring
    let g : Seeds → ℕ → Bool := fun u i => loopSign u i
    have hg : Measurable g := measurable_pi_iff.2 fun i => P659.loopSign_measurable i
    have hsig {u u' : Seeds} (h : ∀ i, i ≠ ringKey z' d → loopSign u i = loopSign u' i) (hu : Chain y u z l z') :
        Chain y u' z l z' := by
      refine chain_congr hu hz (E := z'.disk) (.inl (.inr rfl)) fun t' ht' => h _ fun hh => ?_
      obtain ⟨c',hc'⟩ := P955.loop_closed hz' ⟨c,hct⟩ (ht.trans hh.symm)
      exact ht' c' hc'
    let T : Set (ℕ → Bool) := {σ | Chain y (seedsOf σ) z l z'}
    have hT : MeasurableSet T := by
      have hm : Measurable seedsOf := measurable_pi_iff.2 fun q => by
        unfold seedsOf
        have h1 : Measurable (fun b : Bool => if b then (0:ℝ) else 1) := measurable_of_countable _
        exact h1.comp (measurable_pi_apply q.2.2)
      exact hm (chain_measurable l z z')
    have hback (u : Seeds) : Chain y u z l z' ↔ g u ∈ T :=
      ⟨hsig fun i _ => (loopSign_seedsOf (g u) i).symm,hsig fun i _ => loopSign_seedsOf (g u) i⟩
    have e1 : {u | Chain y u z l z'} = g ⁻¹' T := ext hback
    have e2 : {u | Chain y u z l z' ∧ nextPeel (y,u) z' = none} = g ⁻¹' {σ | σ (ringKey z' d) = b ∧ σ ∈ T} := by
      ext u
      simp only [mem_ofPred_eq,mem_preimage]
      rw [hback,hiff,and_comm]
      refine and_congr_left fun _ => ⟨fun h => ?_,fun h => ?_⟩
      · rcases Bool.eq_or_eq_not (loopSign u (ringKey z' d)) b with h' | h'
        · exact h'
        · rw [h'] at h; exact absurd h h1
      · rw [show loopSign u (ringKey z' d) = b from h]; exact h0
    have hB : MeasurableSet {σ : ℕ → Bool | σ (ringKey z' d) = b ∧ σ ∈ T} := by
      have h1 : MeasurableSet ((fun σ : ℕ → Bool => σ (ringKey z' d)) ⁻¹' {b}) :=
        (measurable_pi_apply (ringKey z' d)) (MeasurableSet.singleton b)
      exact h1.inter hT
    rw [e1,e2,← Measure.map_apply hg hT,← Measure.map_apply hg hB,signs_law,
      sign_half hT _ (fun σ τ h hσ => hsig (fun i hi => by rw [loopSign_seedsOf,loopSign_seedsOf,h i hi]) hσ) b,
      ← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

/-- The key map of one piece, in the child number 0. -/
def oneKey {E : EmbeddedDisk (ST1.representative y.1)} (A : SideData E) (a : P955.Slots) : Option SeedKey :=
  if a.1 = 0 then localKeys A.loopsMap A.births a.2 else none

/-- The tape of a piece: copied coordinates, and auxiliary ones elsewhere. -/
def tapeOf {E : EmbeddedDisk (ST1.representative y.1)} (A : SideData E) (p : Seeds × Tapes) : Seeds :=
  P955.mix (oneKey A) p 0

theorem tapeOf_copied {E : EmbeddedDisk (ST1.representative y.1)} (A : SideData E) (p : Seeds × Tapes) {q r}
    (h : localKeys A.loopsMap A.births q = some r) : tapeOf A p q = p.1 r := by
  simp only [tapeOf,P955.mix,oneKey,ite_true,h]

theorem tapeOf_measurable {E : EmbeddedDisk (ST1.representative y.1)} (A : SideData E) : Measurable (tapeOf A) :=
  (measurable_pi_apply 0).comp (P955.mix_measurable _)

/-- **Freshness.** -/
theorem chain_fresh {l : List (PeelEvent (ST1.representative y.1))} {z z' : PeelState (ST1.representative y.1)}
    (hz : Located z.disk) (hv : z.Valid) {u₀ : Seeds} (h₀ : Chain y u₀ z l z') (hn : nextPeel (y,u₀) z' = none)
    {E : EmbeddedDisk (ST1.representative y.1)} (hE : Piece l z' E) (A : SideData E) {V : Set Seeds} (hV : MeasurableSet V) :
    (seedsLaw.prod tapesLaw) {p | Chain y p.1 z l z' ∧ tapeOf A p ∈ V} ≤
      2 * seedsLaw {u | Chain y u z l z' ∧ nextPeel (y,u) z' = none} * seedsLaw V := by
  have hm : MeasurableSet {τ : Tapes | τ 0 ∈ V} := measurable_pi_apply 0 hV
  have hinj : ∀ a b r, oneKey A a = some r → oneKey A b = some r → a = b := by
    rintro ⟨i,q⟩ ⟨j,q'⟩ r ha hb
    unfold oneKey at ha hb
    split_ifs at ha hb with hi hj
    have hi : i = 0 := hi
    have hj : j = 0 := hj
    have hq : q = q' := localKeys_injective (fun _ _ _ => A.loops_injective) (fun _ _ _ => A.births_injective) ha hb
    rw [hi,hj,hq]
  have hstab : ∀ u u' : Seeds, (∀ r, (∀ a, oneKey A a ≠ some r) → u r = u' r) → Chain y u z l z' → Chain y u' z l z' := by
    intro u u' h hu
    refine chain_congr hu hz (.inl hE) fun t ht => ?_
    have hh := h (0,[],physicalLoopKey (ST1.representative y.1) t) fun a ha => by
      unfold oneKey at ha
      split_ifs at ha
      rcases localKeys_cases ha with ⟨i,j,_,hv,hi⟩ | ⟨c,b,b',j,hc,_,hv,_⟩
      · have hj : physicalLoopKey (ST1.representative y.1) t = j := congrArg (fun q : SeedKey => q.2.2) hv
        change translatedLoop E A.cap i = some j at hi
        unfold translatedLoop at hi
        split at hi
        · rename_i hex
          have he := Option.some.inj hi
          obtain ⟨_,_,hd⟩ := hex.choose_spec.choose_spec.choose_spec
          obtain ⟨b,hb⟩ := P955.loop_closed A.located ⟨_,hd⟩ (he.trans hj.symm)
          exact ht b hb
        · cases hi
      · have he := congrArg Prod.fst hv
        rcases hc with rfl | rfl <;> norm_num at he
    simp only [physicalDirection,loopSign]
    simp only [hh]
  have h1 := P955.swap_law hinj (chain_measurable l z z') hm
    fun u u' h => ⟨hstab u u' h,hstab u' u fun r hr => (h r hr).symm⟩
  have h2 : tapesLaw {τ : Tapes | τ 0 ∈ V} = seedsLaw V := by
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => seedsLaw) 0
    rw [← h,Measure.map_apply (measurable_pi_apply 0) hV]
    rfl
  rw [h2] at h1
  refine (le_of_eq h1).trans ?_
  gcongr
  exact chain_halt hz hv h₀ hn

end CriticalFK.P1662
