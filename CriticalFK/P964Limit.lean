import CriticalFK.P661Data
import CriticalFK.P661Marks
import CriticalFK.P661Chain
import CriticalFK.P1272
import CriticalFK.P652Rim

/-! P964: what the labels of a node of the limit fan show about sources and targets. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P964
open S48 P661

/-- Source coordinate of a node, source number, labels and orders. -/
abbrev Tail := ℝ × ℝ × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)

def tl (s : ℝ) (v : S12.PrimaryNode) : Tail := (v.2.2.2.1, s, v.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2)

/-- No label is at the source; a label outside has a second one outside; different entries have different labels at a birth. -/
structure Keyed (τ : Tail) : Prop where
  seed : τ.2.1 ∈ Ioo (0 : ℝ) 1
  real : ∀ k, ∃ r, τ.2.2.1 k = .inr r
  active : ∀ k, τ.2.2.1 k ≠ .inr τ.1
  one : ∀ k, τ.2.2.1 k = .inr 1 → ∃ i, i ≠ k ∧ τ.2.2.2 (Nat.pair i k) = .inr 0 ∧ τ.2.2.2 (Nat.pair k i) = .inr 0
  inj : τ.1 ≠ 0 → ∀ i k, τ.2.2.1 i = τ.2.2.1 k → i = k
  some : ∃ k, τ.2.2.1 k ≠ .inr 1

theorem keyed_measurable : MeasurableSet {τ | Keyed τ} := by
  have ml : ∀ k, Measurable fun τ : Tail => τ.2.2.1 k := fun k => (measurable_pi_apply k).comp measurable_snd.snd.fst
  have mo : ∀ k, Measurable fun τ : Tail => τ.2.2.2 k := fun k => (measurable_pi_apply k).comp measurable_snd.snd.snd
  -- a real copy of a label
  let g : Unit ⊕ ℝ → ℝ := Sum.elim (fun _ => 0) id
  have mg : Measurable g := measurable_const.sumElim measurable_id
  have mr : MeasurableSet (range (Sum.inr : ℝ → Unit ⊕ ℝ)) := measurableSet_range_inr
  have me : ∀ {A B : Tail → Unit ⊕ ℝ}, Measurable A → Measurable B → MeasurableSet {τ | A τ = B τ} := by
    intro A B hA hB
    have e : {τ | A τ = B τ} = ((A ⁻¹' range Sum.inr ∩ B ⁻¹' range Sum.inr) ∩ {τ | g (A τ) = g (B τ)}) ∪
        ((A ⁻¹' range Sum.inr)ᶜ ∩ (B ⁻¹' range Sum.inr)ᶜ) := by
      ext τ
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      rcases A τ with ⟨⟩ | r <;> rcases B τ with ⟨⟩ | s <;> simp [g]
    rw [e]
    exact (((hA mr).inter (hB mr)).inter (measurableSet_eq_fun (mg.comp hA) (mg.comp hB))).union ((hA mr).compl.inter (hB mr).compl)
  have m0 : MeasurableSet ({.inr 0} : Set (Unit ⊕ ℕ)) := by
    rw [← image_singleton]; exact measurableSet_inr_image.2 (measurableSet_singleton 0)
  have e : {τ | Keyed τ} = {τ : Tail | τ.2.1 ∈ Ioo (0 : ℝ) 1} ∩ (⋂ k, (fun τ : Tail => τ.2.2.1 k) ⁻¹' range Sum.inr) ∩
      (⋂ k, {τ : Tail | τ.2.2.1 k = .inr τ.1}ᶜ) ∩ (⋂ k, ({τ : Tail | τ.2.2.1 k = .inr 1}ᶜ ∪ ⋃ i : {i // i ≠ k},
        ((fun τ : Tail => τ.2.2.2 (Nat.pair i k)) ⁻¹' {.inr 0} ∩ (fun τ : Tail => τ.2.2.2 (Nat.pair k i)) ⁻¹' {.inr 0}))) ∩
      ({τ : Tail | τ.1 = 0} ∪ ⋂ q : {q : ℕ × ℕ // q.1 ≠ q.2}, {τ : Tail | τ.2.2.1 q.1.1 = τ.2.2.1 q.1.2}ᶜ) ∩
      ⋃ k, {τ : Tail | τ.2.2.1 k = .inr 1}ᶜ := by
    ext τ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff, mem_union, mem_preimage, mem_singleton_iff,
      Subtype.exists, Subtype.forall, Prod.forall, mem_range]
    constructor
    · intro h
      refine ⟨⟨⟨⟨⟨h.seed, fun k => (h.real k).imp fun r hr => hr.symm⟩, h.active⟩, fun k => ?_⟩, ?_⟩, h.some⟩
      · by_cases h1 : τ.2.2.1 k = .inr 1
        · obtain ⟨i, h2, h3⟩ := h.one k h1; exact .inr ⟨i, h2, h3⟩
        · exact .inl h1
      · by_cases h1 : τ.1 = 0
        · exact .inl h1
        · exact .inr fun i k h2 h3 => h2 (h.inj h1 i k h3)
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨h1, fun k => (h2 k).imp fun r hr => hr.symm, h3, fun k hk => ?_, fun h0 i k hik => ?_, h6⟩
      · obtain ⟨i, h7, h8⟩ := (h4 k).resolve_left (not_not.2 hk); exact ⟨i, h7, h8⟩
      · by_contra hn; exact h5.resolve_left h0 i k hn hik
  rw [e]
  refine ((((?_ : MeasurableSet _).inter (.iInter fun k => ml k mr)).inter (.iInter fun k => ?_)).inter (.iInter fun k => ?_)).inter ?_ |>.inter
    (.iUnion fun k => (me (ml k) measurable_const).compl)
  · exact measurable_snd.fst measurableSet_Ioo
  · exact (me (ml k) (measurable_inr.comp measurable_fst)).compl
  · exact (me (ml k) measurable_const).compl.union (.iUnion fun i => (mo _ m0).inter (mo _ m0))
  · exact (measurableSet_eq_fun measurable_fst measurable_const).union (.iInter fun q => (me (ml _) (ml _)).compl)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- The rim at an address: a birth, or a window which misses a part of the old rim. -/
theorem rim_state (h0 : Φ.start = none) (hg : ∀ a, P660.GoodStep T (Φ.node z a)) (hn : Nice Φ z) (a : List ℕ) :
    0 < (Φ.rim z a).rate ∧ (Φ.rim z a = Rim.whole a ∨ ((Φ.rim z a).birth ≠ a ∧
      (∀ u ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi, (Φ.rim z a).own u ∈ Ioo (0 : ℝ) 1) ∧
      ∃ u ∈ Ioo (0 : ℝ) 1, u ∉ Ioo (Φ.rim z a).lo (Φ.rim z a).hi)) := by
  induction a using List.reverseRecOn with
  | nil =>
    have e : Φ.rim z [] = Rim.whole [] := by simp [FanSpace.rim, rimFrom, h0, startRim]
    rw [e]; exact ⟨one_pos, .inl rfl⟩
  | append_singleton a i ih =>
    obtain ⟨u, ⟨j, -, hu, -⟩, h2⟩ := hn.2 a
    have hw := P652.window_rim Φ (by simp [h0]) z a
    have hv : P660.PathGood (Φ.path z a) := (hg a).2.1
    have hj : (S07.jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) i)).isSome := (hg a).2.2 i
    rw [P660.rim_snoc]
    rcases P660.child_step (b := a ++ [i]) ih.1 hv hj h2 with h | ⟨j, -, h3, -, -, h4, -, h5, h6⟩
    · rw [h]; exact ⟨one_pos, .inl rfl⟩
    · refine ⟨h4, .inr ⟨fun h7 => ?_, h6, u, ⟨hw.1.trans_lt hu.1, hu.2.trans_le hw.2.2⟩, h5⟩⟩
      have h8 := P1272.birth_len Φ z a a.length le_rfl
      rw [List.take_length, ← h3, h7] at h8
      simp at h8

/-- **The labels of a node of the fan.** -/
theorem fan_keyed (h0 : Φ.start = none) (hG : GoodSide Φ z) (hg : ∀ a, P660.GoodStep T (Φ.node z a)) (hn : Nice Φ z)
    (n : ℕ) (r : ℝ) (d : Bool) (a : List ℕ) : Keyed (tl (Φ.marks z a 0) (nodeLim Φ n r d z a)) := by
  obtain ⟨hm, hr⟩ := rim_state h0 hg hn a
  have hσ := hG.marks.1 a 0
  have hw := P652.window_rim Φ (by simp [h0]) z a
  have he : ∀ k, P661.entryAt Φ z a k ∈ Ioo (0 : ℝ) 1 := fun k => hG.marks.1 _ _
  rcases hr with hr | ⟨hb, hown, u, hu, hu'⟩
  · have hf : Φ.Fresh z a := ⟨by rw [hr]; rfl, fun _ => h0⟩
    have hs : ∀ k, slotOf Φ z a k = some (Int.fract (P661.entryAt Φ z a k + Φ.marks z a 0)) := fun k => by
      unfold slotOf
      rw [ite_eq_left (by rw [hr]; exact he k)]
      unfold P661.placeAt; rw [ite_eq_left hf]
    have h1 : ∀ k, (tl (Φ.marks z a 0) (nodeLim Φ n r d z a)).2.2.1 k = .inr (Int.fract (P661.entryAt Φ z a k + Φ.marks z a 0)) := fun k => by
      change (.inr ((slotOf Φ z a k).getD 1) : Unit ⊕ ℝ) = _
      rw [hs]; rfl
    have h2 : (tl (Φ.marks z a 0) (nodeLim Φ n r d z a)).1 = Φ.marks z a 0 := ite_eq_left hf
    have h3 : ∀ k, (tl (Φ.marks z a 0) (nodeLim Φ n r d z a)).2.2.1 k ≠ .inr 1 := fun k hk => by
      rw [h1] at hk
      exact (Int.fract_lt_one _).ne (Sum.inr.inj hk)
    refine ⟨hσ, fun k => ⟨_, h1 k⟩, fun k hk => ?_, fun k hk => absurd hk (h3 k), fun _ i k hik => ?_, 0, h3 0⟩
    · rw [h1, h2] at hk
      have h4 := Sum.inr.inj hk
      rw [Int.fract_eq_iff] at h4
      obtain ⟨-, -, m, hm⟩ := h4
      rw [add_sub_cancel_right] at hm
      have h5 := he k
      rw [hm] at h5
      have h6 : 0 < m := by exact_mod_cast h5.1
      have h7 : m < 1 := by exact_mod_cast h5.2
      omega
    · rw [h1, h1] at hik
      refine place_injective h0 hG.marks (z := z) (a := a) ?_
      unfold P661.placeAt; rw [ite_eq_left hf, ite_eq_left hf]; exact Sum.inr.inj hik
  · have hf : ¬ Φ.Fresh z a := fun h => hb h.1
    have h2 : (tl (Φ.marks z a 0) (nodeLim Φ n r d z a)).1 = 0 := ite_eq_right hf
    have hin : ∀ k, P661.entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi → slotOf Φ z a k = some ((Φ.rim z a).own (P661.entryAt Φ z a k)) :=
      fun k hk => by unfold slotOf P661.placeAt; rw [ite_eq_left hk, ite_eq_right hf]
    have hout : ∀ k, P661.entryAt Φ z a k ∉ Ioo (Φ.rim z a).lo (Φ.rim z a).hi → slotOf Φ z a k = none := fun k hk => by
      unfold slotOf; rw [ite_eq_right hk]
    have hlab : ∀ k, (tl (Φ.marks z a 0) (nodeLim Φ n r d z a)).2.2.1 k = .inr ((slotOf Φ z a k).getD 1) := fun k => rfl
    have hone : ∀ k, (tl (Φ.marks z a 0) (nodeLim Φ n r d z a)).2.2.1 k = .inr 1 → slotOf Φ z a k = none := fun k hk => by
      by_cases h3 : P661.entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi
      · rw [hlab, hin k h3] at hk
        exact absurd (Sum.inr.inj hk) (hown _ h3).2.ne
      · exact hout k h3
    -- two entries outside
    obtain ⟨s, t, hs, hst, ht, hst'⟩ : ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ ∀ v ∈ Ioo s t, v ∉ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by
      rcases not_and_or.1 hu' with h | h
      · exact ⟨0, u, le_rfl, hu.1, hu.2.le, fun v hv hv' => h (hv'.1.trans hv.2)⟩
      · exact ⟨u, 1, hu.1.le, hu.2, le_rfl, fun v hv hv' => h (hv.1.trans hv'.2)⟩
    obtain ⟨i, hi⟩ := hG.dense (Φ.rim z a).birth s ((s + t) / 2) hs (by linarith) (by linarith)
    obtain ⟨i', hi'⟩ := hG.dense (Φ.rim z a).birth ((s + t) / 2) t (by linarith) (by linarith) ht
    have hii : i ≠ i' := fun h => by rw [h] at hi; exact lt_asymm hi.2 hi'.1
    have ni : slotOf Φ z a i = none := hout i (hst' _ ⟨hi.1, hi.2.trans (by linarith)⟩)
    have ni' : slotOf Φ z a i' = none := hout i' (hst' _ ⟨(show s < (s + t) / 2 by linarith).trans hi'.1, hi'.2⟩)
    have hord : ∀ j k, slotOf Φ z a j = none → slotOf Φ z a k = none →
        (tl (Φ.marks z a 0) (nodeLim Φ n r d z a)).2.2.2 (Nat.pair j k) = .inr 0 := fun j k hj hk => by
      change (.inr (orderOf (slotOf Φ z a (Nat.pair j k).unpair.1) (slotOf Φ z a (Nat.pair j k).unpair.2)) : Unit ⊕ ℕ) = _
      rw [Nat.unpair_pair, hj, hk]; rfl
    obtain ⟨m, hm'⟩ := hG.dense (Φ.rim z a).birth _ _ hw.1 hw.2.1 hw.2.2
    refine ⟨hσ, fun k => ⟨_, hlab k⟩, fun k hk => ?_, fun k hk => ?_, fun h => absurd h2 h, m, fun hk => ?_⟩
    · rw [h2, hlab] at hk
      by_cases h3 : P661.entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi
      · rw [hin k h3] at hk; exact (hown _ h3).1.ne' (Sum.inr.inj hk)
      · rw [hout k h3] at hk; exact one_ne_zero (Sum.inr.inj hk)
    · have hk' := hone k hk
      by_cases h3 : i = k
      · exact ⟨i', fun h => hii (h3.trans h.symm), hord _ _ ni' hk', hord _ _ hk' ni'⟩
      · exact ⟨i, h3, hord _ _ ni hk', hord _ _ hk' ni⟩
    · have := hone m hk
      rw [hin m hm'] at this; cases this

end CriticalFK.P964
#print axioms CriticalFK.P964.fan_keyed
#print axioms CriticalFK.P964.keyed_measurable
