import CriticalFK.P286Chain
import CriticalFK.P286Core

/-! P286, 8: a pair of chains is read from its parts below the rational levels. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk15 MoT.S15A4
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {X : Type} {f : X → ℝ≥0∞} {r : RawChain X}

theorem keep_pick (s : ℝ≥0∞) : rawKeep f s r = pick' (fun n => rawEnd f r n ≤ s) r := funext fun n => by
  unfold rawKeep pick'; split_ifs <;> rfl

theorem init_keep (h : Fine f r) (s : ℝ≥0∞) : Initial (fun n => rawEnd f r n ≤ s) r := fun i j hi hj h1 h2 => by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h3 | h3
  · exact h2 (((pre_add f hj h3).trans le_self_add).trans h1)
  · exact h2 (h.labels j i hj hi h3 ▸ h1)

theorem at_keep (h : Fine f r) (s q : ℝ≥0∞) (n : ℕ) : At f q (rawKeep f s r) n ↔ At f q r n ∧ rawEnd f r n ≤ s := by
  have hI := init_keep h s
  have e0 : rawKeep f s r = pick' (fun n => rawEnd f r n ≤ s) r := keep_pick s
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a, b⟩ := keep_some.1 h1
    rw [e0, pre_in hI a b] at h2
    rw [e0, pre_in hI a b, entry_pick, ite_eq_left b] at h3
    exact ⟨⟨a, h2, h3⟩, b⟩
  · rintro ⟨⟨a, h2, h3⟩, b⟩
    refine ⟨keep_some.2 ⟨a, b⟩, ?_, ?_⟩
    · rw [e0, pre_in hI a b]; exact h2
    · rw [e0, pre_in hI a b, entry_pick, ite_eq_left b]; exact h3

theorem relab_keep (h : Fine f r) {s : ℝ≥0∞} {n : ℕ} (hn : (r n).isSome) (hs : rawEnd f r n ≤ s) : relab f (rawKeep f s r) n = relab f r n := by
  have e0 : rawKeep f s r = pick' (fun n => rawEnd f r n ≤ s) r := keep_pick s
  unfold relab
  rw [keep_eq hs, e0, pre_in (init_keep h s) hn hs]

/-- What is seen at the level `q` in the part below `s` is what is seen in the chain. -/
theorem pick_keep (h : Fine f r) {s q : ℝ≥0∞} (hne : pick f q (rawKeep f s r) ≠ none) : pick f q (rawKeep f s r) = pick f q r := by
  by_cases H : ∃! n, At f q (rawKeep f s r) n
  · obtain ⟨n, hn, hu⟩ := H
    obtain ⟨a, b⟩ := (at_keep h s q n).1 hn
    rw [pick_eq hn hu, pick_eq a fun m hm => h.at_unique hm a, relab_keep h a.1 b]
  · exact absurd (pick_none H) hne

theorem pick_keep_some (h : Fine f r) {s q : ℝ≥0∞} {n : ℕ} (hn : At f q r n) (hs : rawEnd f r n ≤ s) : pick f q (rawKeep f s r) ≠ none := by
  have h1 := (at_keep h s q n).2 ⟨hn, hs⟩
  rw [pick_eq h1 fun m hm => h.at_unique ((at_keep h s q m).1 hm).1 hn, relab_keep h hn.1 hs, relab_eq f hn.1]
  simp

/-- The chains which are read from their parts: every object ends strictly before the total size `L`. -/
def Open (f : X → ℝ≥0∞) (L : ℝ≥0∞) (C : Chain X) : Prop := ∃ r, C = Chain.mk r ∧ Fine f r ∧ ∀ n, (r n).isSome → rawEnd f r n < L

variable [MeasurableSpace X] [Inhabited X] {D : Type} [MeasurableSpace D]

/-- The numbers of the positive rational levels. -/
def lev (i : ℕ) : {q : ℚ // 0 < q} := (exists_surjective_nat {q : ℚ // 0 < q}).choose i
theorem lev_surj : Function.Surjective lev := (exists_surjective_nat {q : ℚ // 0 < q}).choose_spec

/-- The object at `level j`, read from the first part which contains it. -/
def seen (f : X → ℝ≥0∞) (ℓ : D → ℝ≥0∞) (k : ℝ → D → D) (c : D → Chain X) (j : ℕ) (x : D) : Option (ℝ × X) :=
  if H : ∃ i, ENNReal.ofReal (lev i).1 < ℓ x ∧ Sk15.Chain.pick f (level j) (c (k (lev i).1 x)) ≠ none then
    Sk15.Chain.pick f (level j) (c (k (lev (Nat.find H)).1 x)) else none

theorem meas_seen (hf : Measurable f) (ℓ : D → ℝ≥0∞) (k : ℝ → D → D) {c : D → Chain X} (hc : Measurable c) (j : ℕ) :
    Measurable[info ℓ k] (seen f ℓ k c j) := by
  intro B hB
  have mp : Measurable fun x : D => Sk15.Chain.pick f (level j) (c x) := (meas_chainPick hf _).comp hc
  have ev : ∀ (i : ℕ) (C : Set (Option (ℝ × X))), MeasurableSet C →
      MeasurableSet[info ℓ k] {x | ENNReal.ofReal (lev i).1 < ℓ x ∧ Sk15.Chain.pick f (level j) (c (k (lev i).1 x)) ∈ C} := fun i C hC =>
    MeasurableSpace.measurableSet_generateFrom ⟨(lev i).1, (lev i).2, {x | Sk15.Chain.pick f (level j) (c x) ∈ C}, mp hC, rfl⟩
  have hnn : MeasurableSet ({none}ᶜ : Set (Option (ℝ × X))) := (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).compl
  let W : ℕ → Set D := fun i => {x | ENNReal.ofReal (lev i).1 < ℓ x ∧ Sk15.Chain.pick f (level j) (c (k (lev i).1 x)) ∈ ({none}ᶜ : Set (Option (ℝ × X)))}
  have mW : ∀ i, MeasurableSet[info ℓ k] (W i) := fun i => ev i _ hnn
  have e : seen f ℓ k c j ⁻¹' B = (⋃ i, ((W i ∩ ⋂ i' ∈ Iio i, (W i')ᶜ) ∩
      {x | ENNReal.ofReal (lev i).1 < ℓ x ∧ Sk15.Chain.pick f (level j) (c (k (lev i).1 x)) ∈ B})) ∪ ((⋂ i, (W i)ᶜ) ∩ {_x | none ∈ B}) := by
    ext x
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, mem_Iio]
    by_cases H : ∃ i, ENNReal.ofReal (lev i).1 < ℓ x ∧ Sk15.Chain.pick f (level j) (c (k (lev i).1 x)) ≠ none
    · have hs : seen f ℓ k c j x = Sk15.Chain.pick f (level j) (c (k (lev (Nat.find H)).1 x)) := dite_eq_left H
      rw [hs]
      constructor
      · exact fun hb => Or.inl ⟨Nat.find H, ⟨Nat.find_spec H, fun i' hi' => Nat.find_min H hi'⟩, (Nat.find_spec H).1, hb⟩
      · rintro (⟨i, ⟨h1, h2⟩, h3, h4⟩ | ⟨h1, -⟩)
        · have : Nat.find H = i := (Nat.find_eq_iff H).2 ⟨h1, fun n hn => h2 n hn⟩
          rw [this]; exact h4
        · exact absurd H (fun ⟨i, hi⟩ => h1 i hi)
    · have hs : seen f ℓ k c j x = none := dite_eq_right H
      rw [hs]
      constructor
      · exact fun hb => Or.inr ⟨fun i hi => H ⟨i, hi⟩, hb⟩
      · rintro (⟨i, ⟨h1, -⟩, -⟩ | ⟨-, h1⟩)
        · exact absurd ⟨i, h1⟩ H
        · exact h1
  rw [e]
  refine @MeasurableSet.union _ (info ℓ k) _ _ (@MeasurableSet.iUnion _ _ (info ℓ k) _ _ fun i => @MeasurableSet.inter _ (info ℓ k) _ _
    (@MeasurableSet.inter _ (info ℓ k) _ _ (mW i) (@MeasurableSet.biInter _ _ (info ℓ k) _ _ (Set.to_countable _) fun i' _ => (mW i').compl))
      (ev i B hB)) (@MeasurableSet.inter _ (info ℓ k) _ _ (@MeasurableSet.iInter _ _ (info ℓ k) _ _ fun i => (mW i).compl)
        (@MeasurableSet.const _ (info ℓ k) _))

omit [MeasurableSpace X] [Inhabited X] [MeasurableSpace D] in
/-- On a good chain this is the chain. -/
theorem seen_eq {ℓ : D → ℝ≥0∞} {k : ℝ → D → D} {c : D → Chain X} {x : D} (hx : Open f (ℓ x) (c x))
    (hk : ∀ q : ℝ, c (k q x) = Chain.keep f (ENNReal.ofReal q) (c x)) : Chain.mk (canon fun j => seen f ℓ k c j x) = c x := by
  obtain ⟨r, hr, hF, hL⟩ := hx
  rw [hr, ← hF.canon_eq]
  congr 2
  funext j
  have hp : ∀ i, Sk15.Chain.pick f (level j) (c (k (lev i).1 x)) = pick f (level j) (rawKeep f (ENNReal.ofReal (lev i).1) r) := fun i => by
    rw [hk, hr]; rfl
  unfold seen
  split_ifs with H
  · have h1 := (Nat.find_spec H).2
    rw [hp] at h1 ⊢
    exact pick_keep hF h1
  · symm
    by_contra hc
    have hn : ∃! n, At f (level j) r n := by by_contra h2; exact hc (pick_none h2)
    obtain ⟨n, hn, -⟩ := hn
    obtain ⟨q, h0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (hL n hn.1)
    have h0' : 0 < q := by
      have : (0 : ℝ≥0∞) < (Real.toNNReal q : ℝ≥0∞) := lt_of_le_of_lt zero_le h1
      have h3 : 0 < Real.toNNReal (q : ℝ) := by exact_mod_cast this
      exact_mod_cast Real.toNNReal_pos.1 h3
    obtain ⟨i, hi⟩ := lev_surj ⟨q, h0'⟩
    have hiq : ((lev i).1 : ℝ) = q := by rw [hi]
    refine H ⟨i, by rw [hiq]; exact h2, ?_⟩
    rw [hp]
    exact pick_keep_some hF hn (by rw [hiq]; exact h1.le)

end CriticalFK.P286
