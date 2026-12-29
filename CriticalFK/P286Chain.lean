import MoT.S15A4B
import MoT.S13VK

/-! P286, 3: two readings of an ordered chain of objects with sizes `f`: `Chain.keep f s` keeps the objects which end before the level `s`;
`Chain.strad f a T` is `a (T - start)` for the object whose interval contains `T`. How they see an initial part of the chain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk15 MoT.S15A4
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {X : Type} {f : X → ℝ≥0∞} {r : RawChain X}

/-- The end of the object `n`. -/
def rawEnd (f : X → ℝ≥0∞) (r : RawChain X) (n : ℕ) : ℝ≥0∞ := rawPre f r n + entry f r n
def rawKeep (f : X → ℝ≥0∞) (s : ℝ≥0∞) (r : RawChain X) : RawChain X := fun n => if rawEnd f r n ≤ s then r n else none
def rawStrad (f : X → ℝ≥0∞) (a : ℝ≥0∞ → ℝ≥0∞) (T : ℝ≥0∞) (r : RawChain X) : ℝ≥0∞ :=
  ∑' n, if (r n).isSome ∧ rawPre f r n < T ∧ T < rawEnd f r n then a (T - rawPre f r n) else 0
def rawTot (f : X → ℝ≥0∞) (r : RawChain X) : ℝ≥0∞ := ∑' n, entry f r n

theorem keep_some {s : ℝ≥0∞} {n : ℕ} : (rawKeep f s r n).isSome ↔ (r n).isSome ∧ rawEnd f r n ≤ s := by
  unfold rawKeep; split_ifs with h <;> simp [h]
theorem keep_eq {s : ℝ≥0∞} {n : ℕ} (h : rawEnd f r n ≤ s) : rawKeep f s r n = r n := ite_eq_left h

/-- A part of a chain which is chosen by a property of the classes is again well defined. -/
theorem sub_same {r r' s s' : RawChain X} (e : {n // (r n).isSome} ≃ {n // (s n).isSome})
    (h1 : ∀ n : {n // (r n).isSome}, ((r n).get n.2).2 = ((s (e n)).get (e n).2).2)
    (h2 : ∀ n m : {n // (r n).isSome}, ((r n).get n.2).1 < ((r m).get m.2).1 ↔ ((s (e n)).get (e n).2).1 < ((s (e m)).get (e m).2).1)
    (p q : ℕ → Prop) (hr : ∀ n, r' n = if p n then r n else none) (hs : ∀ n, s' n = if q n then s n else none)
    (hpq : ∀ n : {n // (r n).isSome}, p n.1 ↔ q (e n).1) : SameChain r' s' := by
  have cr : ∀ {n}, (r' n).isSome ↔ (r n).isSome ∧ p n := fun {n} => by rw [hr]; split_ifs with h <;> simp [h]
  have cs : ∀ {n}, (s' n).isSome ↔ (s n).isSome ∧ q n := fun {n} => by rw [hs]; split_ifs with h <;> simp [h]
  let g : {n // (r' n).isSome} ≃ {n // (s' n).isSome} :=
    { toFun := fun n => ⟨(e ⟨n.1, (cr.1 n.2).1⟩).1, cs.2 ⟨(e ⟨n.1, _⟩).2, (hpq ⟨n.1, _⟩).1 (cr.1 n.2).2⟩⟩
      invFun := fun n => ⟨(e.symm ⟨n.1, (cs.1 n.2).1⟩).1, cr.2 ⟨(e.symm ⟨n.1, _⟩).2, by
        rw [hpq]; simpa using (cs.1 n.2).2⟩⟩
      left_inv := fun n => by simp
      right_inv := fun n => by simp }
  have gr : ∀ n : {n // (r' n).isSome}, (r' n.1).get n.2 = (r n.1).get (cr.1 n.2).1 := fun n => by
    have : r' n.1 = r n.1 := by rw [hr, ite_eq_left (cr.1 n.2).2]
    simp only [this]
  have gs : ∀ n : {n // (s' n).isSome}, (s' n.1).get n.2 = (s n.1).get (cs.1 n.2).1 := fun n => by
    have : s' n.1 = s n.1 := by rw [hs, ite_eq_left (cs.1 n.2).2]
    simp only [this]
  refine ⟨g, fun n => ?_, fun n m => ?_⟩
  · rw [gr, gs]; exact h1 ⟨n.1, _⟩
  · rw [gr, gr, gs, gs]; exact h2 ⟨n.1, _⟩ ⟨m.1, _⟩

theorem rawEnd_same {s : RawChain X} (e : {n // (r n).isSome} ≃ {n // (s n).isSome})
    (h1 : ∀ n : {n // (r n).isSome}, ((r n).get n.2).2 = ((s (e n)).get (e n).2).2)
    (h2 : ∀ n m : {n // (r n).isSome}, ((r n).get n.2).1 < ((r m).get m.2).1 ↔ ((s (e n)).get (e n).2).1 < ((s (e m)).get (e m).2).1)
    (n : {n // (r n).isSome}) : rawEnd f r n.1 = rawEnd f s (e n).1 := by
  unfold rawEnd; rw [rawPre_same f e h1 h2, entry_same f e h1]

theorem keep_same {r s : RawChain X} (t : ℝ≥0∞) (h : SameChain r s) : SameChain (rawKeep f t r) (rawKeep f t s) := by
  obtain ⟨e, h1, h2⟩ := h
  exact sub_same e h1 h2 (fun n => rawEnd f r n ≤ t) (fun n => rawEnd f s n ≤ t) (fun n => by unfold rawKeep; split_ifs <;> rfl)
    (fun n => by unfold rawKeep; split_ifs <;> rfl) fun n => by rw [rawEnd_same e h1 h2]

/-- The objects which end before the level `s`. -/
def Chain.keep (f : X → ℝ≥0∞) (s : ℝ≥0∞) : Chain X → Chain X := Quotient.map (rawKeep f s) fun _ _ h => keep_same s h
theorem Chain.keep_mk (f : X → ℝ≥0∞) (s : ℝ≥0∞) (r : RawChain X) : Chain.keep f s (Chain.mk r) = Chain.mk (rawKeep f s r) := rfl

theorem strad_sub (a : ℝ≥0∞ → ℝ≥0∞) (T : ℝ≥0∞) (r : RawChain X) : rawStrad f a T r = ∑' n : {n // (r n).isSome},
    if rawPre f r n.1 < T ∧ T < rawEnd f r n.1 then a (T - rawPre f r n.1) else 0 := by
  unfold rawStrad
  rw [← tsum_subtype_eq_of_support_subset (s := {j | (r j).isSome})]
  · refine tsum_congr fun j => ?_
    have hj : (r j.1).isSome := j.2
    simp [hj]
  · intro j hj
    by_contra h
    exact hj (ite_eq_right fun h' => h h'.1)

/-- `a (T - start)` for the object whose interval contains `T`. -/
def Chain.strad (f : X → ℝ≥0∞) (a : ℝ≥0∞ → ℝ≥0∞) (T : ℝ≥0∞) : Chain X → ℝ≥0∞ := Quotient.lift (rawStrad f a T) (by
  rintro r s ⟨e, h1, h2⟩
  rw [strad_sub, strad_sub, ← e.tsum_eq]
  exact tsum_congr fun n => by rw [rawEnd_same e h1 h2, rawPre_same f e h1 h2])
theorem Chain.strad_mk (f : X → ℝ≥0∞) (a : ℝ≥0∞ → ℝ≥0∞) (T : ℝ≥0∞) (r : RawChain X) : Chain.strad f a T (Chain.mk r) = rawStrad f a T r := rfl
theorem sumOf_mk (f : X → ℝ≥0∞) (r : RawChain X) : S13V.sumOf f (Chain.mk r) = rawTot f r := rfl

/-! ## Measurability -/

section Meas
variable [MeasurableSpace X]

theorem meas_end (hf : Measurable f) (n : ℕ) : Measurable fun r : RawChain X => rawEnd f r n := (meas_pre hf n).add (meas_entry hf n)
theorem meas_rawKeep (hf : Measurable f) (s : ℝ≥0∞) : Measurable (rawKeep f s : RawChain X → RawChain X) :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le (meas_end hf n) measurable_const) (measurable_pi_apply n) measurable_const
theorem meas_keep (hf : Measurable f) (s : ℝ≥0∞) : Measurable (Chain.keep f s) :=
  measurable_from_quotient.2 (Chain.measurable_mk.comp (meas_rawKeep hf s))
theorem meas_rawTot (hf : Measurable f) : Measurable (rawTot f : RawChain X → ℝ≥0∞) := Measurable.tsum fun n => meas_entry hf n

/-- Jointly in the level and the list. -/
theorem meas_rawStrad (hf : Measurable f) {a : ℝ≥0∞ → ℝ≥0∞} (ha : Measurable a) :
    Measurable fun q : ℝ≥0∞ × RawChain X => rawStrad f a q.1 q.2 := by
  refine Measurable.tsum fun n => ?_
  have h1 : Measurable fun q : ℝ≥0∞ × RawChain X => rawPre f q.2 n := (meas_pre hf n).comp measurable_snd
  have h2 : Measurable fun q : ℝ≥0∞ × RawChain X => rawEnd f q.2 n := (meas_end hf n).comp measurable_snd
  exact Measurable.ite (((meas_isSome n).preimage measurable_snd).inter ((measurableSet_lt h1 measurable_fst).inter (measurableSet_lt measurable_fst h2)))
    (ha.comp (measurable_fst.sub h1)) measurable_const

theorem meas_strad (hf : Measurable f) {a : ℝ≥0∞ → ℝ≥0∞} (ha : Measurable a) (T : ℝ≥0∞) : Measurable (Chain.strad f a T) := by
  refine measurable_from_quotient.2 ?_
  exact (meas_rawStrad hf ha).comp (measurable_const.prodMk measurable_id)
end Meas

/-! ## An initial part -/

/-- The entries in `p`. -/
def pick' (p : ℕ → Prop) (r : RawChain X) : RawChain X := fun n => if p n then r n else none
theorem pick'_some {p : ℕ → Prop} {n : ℕ} : (pick' p r n).isSome ↔ (r n).isSome ∧ p n := by
  unfold pick'; split_ifs with h <;> simp [h]
theorem pick'_eq {p : ℕ → Prop} {n : ℕ} (h : p n) : pick' p r n = r n := ite_eq_left h

/-- `p` is an initial part of the chain. -/
def Initial (p : ℕ → Prop) (r : RawChain X) : Prop := ∀ i j, (r i).isSome → (r j).isSome → p i → ¬ p j → lab r i < lab r j

theorem entry_pick {p : ℕ → Prop} {n : ℕ} : entry f (pick' p r) n = if p n then entry f r n else 0 := by
  by_cases h : p n
  · rw [ite_eq_left h]; simp only [entry, pick'_eq h]
  · rw [ite_eq_right h]; simp [entry, pick', h]

theorem tot_split (p : ℕ → Prop) (r : RawChain X) : rawTot f r = rawTot f (pick' p r) + rawTot f (pick' (fun n => ¬ p n) r) := by
  unfold rawTot
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [entry_pick, entry_pick]
  by_cases h : p n <;> simp [h]

theorem term_pick {p : ℕ → Prop} {n j : ℕ} (hn : p n) :
    (if (pick' p r j).isSome ∧ lab (pick' p r) j < lab (pick' p r) n then entry f (pick' p r) j else 0) =
      if p j ∧ (r j).isSome ∧ lab r j < lab r n then entry f r j else 0 := by
  have e : lab (pick' p r) n = lab r n := by simp only [lab, pick'_eq hn]
  by_cases hj : p j
  · have e' : lab (pick' p r) j = lab r j := by simp only [lab, pick'_eq hj]
    rw [e, e', pick'_eq hj, entry_pick, ite_eq_left hj]; simp only [hj, true_and]
  · rw [ite_eq_right fun h => hj (pick'_some.1 h.1).2, ite_eq_right fun h => hj h.1]

theorem pre_in {p : ℕ → Prop} (h : Initial p r) {n : ℕ} (hn : (r n).isSome) (hp : p n) : rawPre f (pick' p r) n = rawPre f r n := by
  refine tsum_congr fun j => (term_pick hp).trans ?_
  by_cases hj : (r j).isSome ∧ lab r j < lab r n
  · have : p j := by by_contra hc; exact (h n j hn hj.1 hp hc).not_gt hj.2
    rw [ite_eq_left hj, ite_eq_left ⟨this, hj⟩]
  · rw [ite_eq_right hj, ite_eq_right fun h' => hj h'.2]

theorem pre_out {p : ℕ → Prop} (h : Initial p r) {n : ℕ} (hn : (r n).isSome) (hp : ¬ p n) :
    rawPre f r n = rawTot f (pick' p r) + rawPre f (pick' (fun n => ¬ p n) r) n := by
  unfold rawPre rawTot
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  rw [term_pick (p := fun n => ¬ p n) hp, entry_pick]
  by_cases hj : p j
  · rw [ite_eq_left hj, ite_eq_right (c := ¬ p j ∧ (r j).isSome ∧ lab r j < lab r n) (fun h' => h'.1 hj), add_zero]
    by_cases hs : (r j).isSome
    · exact ite_eq_left ⟨hs, h j n hs hn hj hp⟩
    · rw [ite_eq_right fun h' => hs h'.1]; simp [entry, Option.not_isSome_iff_eq_none.1 hs]
  · simp only [hj, ite_false, zero_add, not_false_eq_true, true_and]

/-- The sizes are positive. -/
def Pos (f : X → ℝ≥0∞) (r : RawChain X) : Prop := ∀ n, (r n).isSome → 0 < entry f r n

/-- **The initial part of total size `y` is what is kept at the level `y`**, and lower levels are read from it. -/
theorem keep_initial {p : ℕ → Prop} (h : Initial p r) (hpos : Pos f r) {s : ℝ≥0∞} (hy : rawTot f (pick' p r) ≠ ⊤)
    (hs : s ≤ rawTot f (pick' p r)) : rawKeep f s r = rawKeep f s (pick' p r) := by
  funext n
  by_cases hn : (r n).isSome
  · by_cases hp : p n
    · have e : rawEnd f (pick' p r) n = rawEnd f r n := by unfold rawEnd; rw [pre_in h hn hp, entry_pick, ite_eq_left hp]
      unfold rawKeep; rw [e, pick'_eq hp]
    · have h1 : ¬ rawEnd f r n ≤ s := not_le.2 (hs.trans_lt (by
        unfold rawEnd; rw [pre_out h hn hp, add_assoc]
        exact ENNReal.lt_add_right hy (((hpos n hn).trans_le le_add_self).ne')))
      unfold rawKeep; rw [ite_eq_right h1]; simp [pick', hp]
  · have e : r n = none := Option.not_isSome_iff_eq_none.1 hn
    have e' : pick' p r n = none := by unfold pick'; split_ifs; exacts [e, rfl]
    unfold rawKeep; rw [e, e']; split_ifs <;> rfl

theorem end_le_tot (r : RawChain X) {n : ℕ} : rawEnd f r n ≤ rawTot f r := by
  unfold rawEnd rawPre rawTot
  have e : entry f r n = ∑' j, if j = n then entry f r n else 0 := (tsum_ite_eq n fun _ => entry f r n).symm
  rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : j = n
  · subst hj; simp
  · rw [ite_eq_right hj, add_zero]; split_ifs <;> simp

theorem keep_all (r : RawChain X) {s : ℝ≥0∞} (h : rawTot f r ≤ s) : rawKeep f s r = r :=
  funext fun _ => keep_eq ((end_le_tot r).trans h)

/-- **A level above the initial part** is read from the rest. -/
theorem strad_initial {p : ℕ → Prop} (h : Initial p r) {a : ℝ≥0∞ → ℝ≥0∞} {T : ℝ≥0∞} (hy : rawTot f (pick' p r) ≠ ⊤) :
    rawStrad f a (rawTot f (pick' p r) + T) r = rawStrad f a T (pick' (fun n => ¬ p n) r) := by
  refine tsum_congr fun n => ?_
  by_cases hn : (r n).isSome
  · by_cases hp : p n
    · have h1 : rawEnd f r n ≤ rawTot f (pick' p r) := by
        have e : rawEnd f (pick' p r) n = rawEnd f r n := by unfold rawEnd; rw [pre_in h hn hp, entry_pick, ite_eq_left hp]
        rw [← e]; exact end_le_tot _
      rw [ite_eq_right fun h' => (h'.2.2.trans_le h1).not_ge le_self_add, ite_eq_right fun h' => (pick'_some (p := fun n => ¬ p n) |>.1 h'.1).2 hp]
    · have e1 := pre_out (f := f) h hn hp
      have e2 : rawEnd f r n = rawTot f (pick' p r) + rawEnd f (pick' (fun n => ¬ p n) r) n := by
        unfold rawEnd; rw [e1, entry_pick (p := fun n => ¬ p n), ite_eq_left hp, add_assoc]
      have h3 : (pick' (fun n => ¬ p n) r n).isSome ↔ (r n).isSome := pick'_some.trans (and_iff_left hp)
      simp only [e2, e1, ENNReal.add_lt_add_iff_left hy, ENNReal.add_sub_add_eq_sub_left hy, h3]
  · rw [ite_eq_right fun h' => hn h'.1, ite_eq_right fun h' => hn (pick'_some.1 h'.1).1]

end CriticalFK.P286
