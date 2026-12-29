import CriticalFK.P1228Model
import CriticalFK.P800Plan
import CriticalFK.P959
import CriticalFK.P960Main
import CriticalFK.P961

/-! P1228: the rich record is a function of split, word and all root numbers; therefore the fillings of the
children are independent given the rich record. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1228
open I01 S48 P657 P842 P656 P956 P909 P800

/-- Eligible slots of the old rim. -/
def Within (w : Window) (a : ℕ) : Prop := ∀ p, w = some p → p.1 ≤ a ∧ a < p.2

/-- Entry of the board from the coarse tag `c`, the word, the slot and the number. -/
def recode (w : Window) (l : List F14.Step) (c a : ℕ) (x : ℝ) : ℕ × ℝ :=
  if c ≠ 0 ∧ (∃ s j, l[c - 1]? = some (F14.Step.bridge s j)) ∧ Within w a then (c, 0) else (0, x)

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window)

theorem within_iff (u : Seeds) {a : ℕ} (ha : a < D.1) :
    lab J w u a ∈ elig J w ↔ Within w a := by
  have hl := rim_length J w u
  cases w with
  | none =>
    refine iff_of_true ?_ (fun p h => by cases h)
    have : lab J none u a ∈ (startCaller J u none).originalRim := by
      simp only [lab, List.getElem?_eq_getElem (hl.symm ▸ ha : a < _), Option.getD_some]
      exact List.getElem_mem _
    exact List.mem_rotate.1 this
  | some p =>
    have hnd := boundary_nodup J.interior (interior_injective J)
    have hlen : a < J.interior.boundary.length := by rw [boundary_length]; exact ha
    have hlab : lab J (some p) u a = J.interior.boundary[a] := by
      change J.interior.boundary[a]?.getD 0 = _
      rw [List.getElem?_eq_getElem hlen]; rfl
    rw [hlab]
    change _ ∈ (J.interior.boundary.take p.2).drop p.1 ↔ _
    constructor
    · intro h q hq
      cases hq
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
      simp only [List.length_drop, List.length_take] at hi
      rw [List.getElem_drop, List.getElem_take] at he
      have := (hnd.getElem_inj_iff).1 he
      omega
    · intro h
      obtain ⟨h1, h2⟩ := h p rfl
      refine List.mem_iff_getElem.2 ⟨a - p.1, ?_, ?_⟩
      · simp only [List.length_drop, List.length_take]; omega
      · rw [List.getElem_drop, List.getElem_take]
        congr 1; omega

theorem targetAt_lab (hD : 0 < D.1) (u : Seeds) (j : ℕ) :
    (startCaller J u w).targetAt (seeded J u) j =
      some (lab J w u (slot D.1 (targetSeed u J.interior.key j))) := by
  have h := targetAt_ov J w u hD (targetSeed u J.interior.key) j
  have h1 := targetAt_congr J w (u := ov J.interior.key u (targetSeed u J.interior.key)) (v := u)
    (ov_source _ _ _) (ov_target _ _ _) j
  rw [start_ov] at h1
  exact h1.symm.trans h

/-- The board from the coarse tags. -/
theorem board_recode {tr : List (Ev J)} {u : Seeds} {o : Option ℕ} (h : Sep J w u tr o) (t : ℕ)
    (a : ℕ) (ha : t ∈ elig J w ↔ Within w a) (x : ℝ) :
    boardT J w tr (some t) x = recode w (tr.map (·.step)) (coarse J tr (some t)) a x := by
  have hk : ∀ ev : Ev J, t ∈ kept J w ev ↔
      (∃ s j, ev.step = F14.Step.bridge s j) ∧ t ∈ elig J w ∧ t ∈ ev.child.boundary := by
    intro ev
    unfold kept
    split <;> rename_i hs <;> simp [hs]
  by_cases hc : ∃ (i : ℕ) (ev : Ev J), tr[i]? = some ev ∧ t ∈ kept J w ev
  · obtain ⟨i, ev, he, ht⟩ := hc
    obtain ⟨hb, h1, h2⟩ := (hk ev).1 ht
    have hco := coarse_mem h he h2
    have h3 : {i | ∃ i' ev t', i = i' + 1 ∧ tr[i']? = some ev ∧ some t = some t' ∧
        t' ∈ kept J w ev} = {i + 1} := by
      ext k
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨i', ev', t', rfl, hi', hh, ht'⟩
        cases hh
        by_contra hne
        exact h.2 i i' ev ev' (by omega) he hi' _ h2 (kept_mem J w ht').2
      · rintro rfl; exact ⟨i, ev, _, rfl, he, rfl, ht⟩
    have h4 : boardT J w tr (some t) x = (i + 1, 0) := by
      unfold boardT
      rw [h3, csInf_singleton]
      simp
    rw [h4, hco, recode, ite_eq_left]
    refine ⟨by omega, ?_, ha.1 h1⟩
    simpa [he] using hb
  · have h3 : {i | ∃ i' ev t', i = i' + 1 ∧ tr[i']? = some ev ∧ some t = some t' ∧
        t' ∈ kept J w ev} = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨i', ev, t', rfl, he, hh, ht⟩
      cases hh
      exact hc ⟨i', ev, he, ht⟩
    have h4 : boardT J w tr (some t) x = (0, x) := by
      unfold boardT
      rw [h3, Nat.sInf_empty]
      simp
    rw [h4, recode, ite_eq_right]
    rintro ⟨h0, ⟨s, j, hs⟩, hw⟩
    obtain ⟨i, hi⟩ : ∃ i, coarse J tr (some t) = i + 1 := ⟨coarse J tr (some t) - 1, by omega⟩
    obtain ⟨ev, he, ht⟩ := mem_coarse hi
    rw [hi] at hs
    simp only [Nat.add_sub_cancel, List.getElem?_map, he, Option.map_some, Option.some.injEq] at hs
    exact hc ⟨i, ev, he, (hk ev).2 ⟨⟨s, j, hs⟩, ha.2 hw, ht⟩⟩

theorem trace_sep' (hD : 0 < D.1) (u : Seeds) :
    Sep J w u (trace J w u) ((startCaller J u w).target (seeded J u)) :=
  caller_sep (x := seeded J u) (startCaller J u w) (start_valid J w hD u)

/-- From the record and the root numbers to the rich record. -/
def toRich (k : ℕ) (q : Record) (z : Numbers) : Rich :=
  ((q.1, q.2.1), z.1, fun j => recode w q.2.1 (q.2.2.2 j) (slot k (z.2 j)) (z.2 j))

theorem rich_toRich (x : FanInput) (hx : 0 < x.1.1) :
    rich w x = toRich w x.1.1 (rootRecord w x) (rootNumbers x) := by
  obtain ⟨D, u⟩ := x
  obtain ⟨J, hJ, -⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D hx).1
  have h1 : rich w (D,u) = (richT J w u (trace J w u)).1 := congrArg Prod.fst (rich_eq J w hJ u)
  have h2 : rootRecord w (D,u) = (recT J w u (trace J w u)).1 := congrArg Prod.fst (rec_eq J w hJ u)
  rw [h1, h2, rootNumbers_eq hJ]
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  simp only [richT, recT, toRich, targetAt_lab J w hx]
  exact board_recode J w (trace_sep' J w hx u) _ _ (within_iff J w u (slot_lt hx _)) _

theorem recode_measurable : Measurable fun q : (List F14.Step × ℕ × ℕ) × ℝ =>
    recode w q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  refine measurable_from_prod_countable_right fun q => ?_
  unfold recode
  by_cases h : q.2.1 ≠ 0 ∧ (∃ s j, q.1[q.2.1 - 1]? = some (F14.Step.bridge s j)) ∧ Within w q.2.2
  · simp only [ite_eq_left h]; exact measurable_const
  · simp only [ite_eq_right h]; exact measurable_const.prodMk measurable_id

theorem toRich_measurable (k : ℕ) : Measurable fun p : Record × Numbers => toRich w k p.1 p.2 := by
  have hq : Measurable fun p : Record × Numbers => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  refine (((measurable_fst.comp measurable_fst).prodMk hq)).prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.2 fun j => ?_))
  have hx : Measurable fun p : Record × Numbers => p.2.2 j :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hc : Measurable fun p : Record × Numbers => p.1.2.2.2 j :=
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_fst)))
  exact Measurable.comp (g := fun q : (List F14.Step × ℕ × ℕ) × ℝ =>
      recode w q.1.1 q.1.2.1 q.1.2.2 q.2)
    (f := fun p : Record × Numbers => ((p.1.2.1, p.1.2.2.2 j, slot k (p.2.2 j)), p.2.2 j))
    (recode_measurable w) ((hq.prodMk (hc.prodMk ((slot_measurable k).comp hx))).prodMk hx)

/-- Given the rich record the fillings of the children are independent critical disks. -/
theorem fill_law {k : ℕ} (hk : 2 ≤ k) (hw : ValidWindow k w) :
    (fanLaw k).map (richFill w) = ((fanLaw k).map (rich w)).bind (markedKernel Prod.fst) := by
  obtain ⟨f, hf, hword, he⟩ := P961.Gap3_of k hk w hw
  have hl := P960.Gap2_of P959.Gap1_of k hk w hw
  let F : Observation → Rich := fun q => toRich w k (f q) q.2
  have hF : Measurable F := (toRich_measurable w k).comp (hf.prodMk measurable_snd)
  have hR : ∀ᵐ x ∂fanLaw k, rich w x = F (observation w x) := by
    filter_upwards [he, fanLaw_per k] with x h1 h2
    rw [rich_toRich w x (by omega), h1, h2]
    rfl
  have hleft : richFill w =ᵐ[fanLaw k] fun x => (F (observation w x), fillings w x) :=
    hR.mono fun x hx => congrArg (fun q => (q, fillings w x)) hx
  rw [Measure.map_congr hleft, Measure.map_congr hR]
  exact transport (fanLaw k) (observation_measurable w) (fillings_measurable w) hF measurable_fst
    measurable_fst hword hl

end CriticalFK.P1228

#print axioms CriticalFK.P1228.fill_law
