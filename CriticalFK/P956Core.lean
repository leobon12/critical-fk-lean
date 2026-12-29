import CriticalFK.P956Place
import CriticalFK.P956Lists

/-! P956: the inherited lists are independent uniform lists given the target and the record. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956
open I01 S48 P657 P842 P656

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window) (u : Seeds)

/-- What the geometry gives for the trace of a target `o`. -/
def Sep (tr : List (Ev J)) (o : Option ℕ) : Prop :=
  (∀ (i : ℕ) ev, tr[i]? = some ev → ∀ v ∈ ev.child.boundary,
    v ≠ (startCaller J u w).active ∧ o ≠ some v) ∧
  ∀ (i j : ℕ) ev ev', i ≠ j → tr[i]? = some ev → tr[j]? = some ev' →
    ∀ v ∈ ev.child.boundary, v ∉ ev'.child.boundary

theorem sep_of_target (hD : 0 < D.1) {τ : ℕ → ℝ} {o : Option ℕ}
    (h : (startCaller J u w).target (seeded J (ov J.interior.key u τ)) = o) :
    Sep J w u (trO J w u o) o := by
  have h1 := caller_sep (x := seeded J (ov J.interior.key u τ)) (startCaller J u w)
    (by rw [← start_ov J w u τ]; exact start_valid J w hD _)
  have h2 := trace_ov J w u τ h
  unfold trace at h2
  rw [start_ov] at h2
  rw [h, h2] at h1
  exact h1

variable {J w u} {tr : List (Ev J)} {o : Option ℕ}

theorem coarse_mem (h : Sep J w u tr o) {i : ℕ} {ev : Ev J} (hi : tr[i]? = some ev) {t : ℕ}
    (ht : t ∈ ev.child.boundary) : coarse J tr (some t) = i + 1 := by
  have : {i | ∃ i' ev t', i = i' + 1 ∧ tr[i']? = some ev ∧ some t = some t' ∧
      t' ∈ ev.child.boundary} = {i + 1} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨i', ev', t', rfl, hi', hh, ht'⟩
      cases hh
      by_contra hne
      exact h.2 i i' ev ev' (by omega) hi hi' t ht ht'
    · rintro rfl; exact ⟨i, ev, t, rfl, hi, rfl, ht⟩
  unfold coarse
  rw [this, csInf_singleton]

theorem mem_coarse {i t : ℕ} (h : coarse J tr (some t) = i + 1) :
    ∃ ev, tr[i]? = some ev ∧ t ∈ ev.child.boundary := by
  have hne : {i | ∃ i' ev t', i = i' + 1 ∧ tr[i']? = some ev ∧ some t = some t' ∧
      t' ∈ ev.child.boundary}.Nonempty := by
    by_contra he
    unfold coarse at h
    rw [not_nonempty_iff_eq_empty.1 he, Nat.sInf_empty] at h
    omega
  obtain ⟨i', ev, t', hi, hev, hh, ht⟩ := Nat.sInf_mem hne
  unfold coarse at h
  rw [h] at hi
  cases hh
  exact ⟨ev, by rwa [show i = i' by omega], ht⟩

variable (J w u tr o)

def Qs (n i : ℕ) : Set (Fin (n+1)) := {a | ∃ ev, tr[i]? = some ev ∧ lab J w u a ∈ kept J w ev}
def Is : Set ℕ := {i | plans J w tr i ≠ none}
def num (i a : ℕ) : ℕ := match tr[i]? with
  | none => 0
  | some ev => place J ev (lab J w u a)
def gT (n : ℕ) (a : Fin (n+1)) : ℕ × Bool × Bool :=
  (coarse J tr (some (lab J w u a)), decide (Hit J w u a), decide (o = some (lab J w u a)))

variable {J w u tr o}

theorem is_spec {i : ℕ} (h : i ∈ Is J w tr) :
    ∃ ev P, tr[i]? = some ev ∧ plans J w tr i = some P ∧ planOf J w ev = some P := by
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨ev, he, hp⟩ := Option.bind_eq_some_iff.1 hP
  exact ⟨ev, P, he, hP, hp⟩

theorem class_iff (h : Sep J w u tr o) {n i : ℕ} (hi : i ∈ Is J w tr) (a : Fin (n+1))
    (ha : a ∈ Qs J w u tr n i) (b : Fin (n+1)) :
    b ∈ Qs J w u tr n i ↔ gT J w u tr o n b = gT J w u tr o n a := by
  obtain ⟨ev, P, he, -, hP⟩ := is_spec hi
  have hk := (plan_spec J w hP).2.1
  have hg : ∀ c ∈ Qs J w u tr n i, gT J w u tr o n c = (i + 1, true, false) := by
    rintro c ⟨ev', he', hc⟩
    cases he.symm.trans he'
    obtain ⟨h1, h2⟩ := kept_mem J w hc
    obtain ⟨h3, h4⟩ := h.1 i ev he _ h2
    have h5 : Hit J w u c := ⟨h1, h3⟩
    simp only [gT, coarse_mem h he h2, h5, h4, decide_true, decide_false]
  constructor
  · intro hb; rw [hg b hb, hg a ha]
  · intro hb
    rw [hg a ha] at hb
    simp only [gT, Prod.mk.injEq, decide_eq_true_eq] at hb
    obtain ⟨ev', he', hm⟩ := mem_coarse hb.1
    cases he.symm.trans he'
    exact ⟨ev, he, (kept_iff J w hk _).2 ⟨hb.2.1.1, hm⟩⟩

theorem class_nonempty {n i : ℕ} (hn : D.1 = n + 1) (hi : i ∈ Is J w tr) :
    (Qs J w u tr n i).Nonempty := by
  obtain ⟨ev, P, he, -, hP⟩ := is_spec hi
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (plan_spec J w hP).2.1
  obtain ⟨a, ha, hl⟩ := lab_surj J w u (kept_mem J w ht).1
  exact ⟨⟨a, by omega⟩, ev, he, by simpa only [hl] using ht⟩

theorem class_disjoint (h : Sep J w u tr o) {n i j : ℕ} (hij : i ≠ j) :
    Disjoint (Qs J w u tr n i) (Qs J w u tr n j) := by
  refine Set.disjoint_left.2 ?_
  rintro a ⟨ev, he, ha⟩ ⟨ev', he', ha'⟩
  exact h.2 i j ev ev' hij he he' _ (kept_mem J w ha).2 (kept_mem J w ha').2

theorem lab_inj {a b : ℕ} (ha : a < D.1) (hb : b < D.1)
    (h : lab J w u a = lab J w u b) : a = b := by
  have hl := rim_length J w u
  have hnd : (startCaller J u w).originalRim.Nodup := by
    have := boundary_nodup J.interior (interior_injective J)
    cases w with
    | none => exact List.nodup_rotate.2 this
    | some p => exact this
  simp only [lab, List.getElem?_eq_getElem (hl.symm ▸ ha : a < _),
    List.getElem?_eq_getElem (hl.symm ▸ hb : b < _), Option.getD_some] at h
  exact (hnd.getElem_inj_iff).1 h

/-- The law of the renumbered classes is the law asked for by the plans. -/
theorem pushed_law {n : ℕ} (hn : D.1 = n + 1) (c : ℕ → Fin (n+1)) :
    (Measure.infinitePi fun i => if i ∈ Is J w tr then
        Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (slotLaw n) (Qs J w u tr n i))
        else Measure.dirac c).map
      (fun y i m => if i ∈ Is J w tr then num J w u tr i (y i m) else 0) =
    Measure.infinitePi fun i => planLaw (plans J w tr i) := by
  have := slotLaw_prob n
  have hq : ∀ i ∈ Is J w tr, slotLaw n (Qs J w u tr n i) ≠ 0 := by
    intro i hi h0
    obtain ⟨a, ha⟩ := class_nonempty (u := u) hn hi
    have := measure_mono_null (singleton_subset_iff.2 ha) h0
    rw [slotLaw_singleton] at this
    simp at this
  have hpr : ∀ i, IsProbabilityMeasure (if i ∈ Is J w tr then
        Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (slotLaw n) (Qs J w u tr n i))
        else Measure.dirac c) := by
    intro i
    by_cases hi : i ∈ Is J w tr
    · have := ProbabilityTheory.cond_isProbabilityMeasure (hq i hi)
      rw [ite_eq_left hi]; infer_instance
    · rw [ite_eq_right hi]; infer_instance
  have hnum : ∀ i, Measurable fun a : Fin (n+1) => num J w u tr i a := fun i => .of_discrete
  have hf : ∀ i, Measurable fun (z : ℕ → Fin (n+1)) (m : ℕ) =>
      if i ∈ Is J w tr then num J w u tr i (z m) else 0 := fun i => by
    refine measurable_pi_iff.2 fun m => ?_
    by_cases hi : i ∈ Is J w tr
    · simp only [ite_eq_left hi]
      exact (hnum i).comp (measurable_pi_apply m)
    · simp only [ite_eq_right hi]; exact measurable_const
  rw [Measure.infinitePi_map_pi _ hf]
  congr 1
  funext i
  by_cases hi : i ∈ Is J w tr
  · have := ProbabilityTheory.cond_isProbabilityMeasure (hq i hi)
    obtain ⟨ev, P, he, hp, hP⟩ := is_spec hi
    obtain ⟨hs, -, -, hE, -⟩ := plan_spec J w hP
    simp only [ite_eq_left hi]
    rw [Measure.infinitePi_map_pi _ (fun _ => hnum i), hp]
    simp only [planLaw]
    congr 1
    funext _
    refine cond_map n _ (class_nonempty hn hi) _ ?_ _ ?_
    · rintro a ⟨ev', he', ha⟩ b ⟨ev'', he'', hb⟩ hab
      cases he.symm.trans he'
      cases he.symm.trans he''
      simp only [num, he] at hab
      have := place_inj J hs (kept_mem J w ha).2 (kept_mem J w hb).2 hab
      exact Fin.ext (lab_inj (by omega) (by omega) this)
    · intro e
      rw [hE, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨a, ha, hl⟩ := lab_surj J w u (kept_mem J w ht).1
        exact ⟨⟨a, by omega⟩, ⟨ev, he, by simpa only [hl] using ht⟩, by simp only [num, he, hl]⟩
      · rintro ⟨a, ⟨ev', he', ha⟩, rfl⟩
        cases he.symm.trans he'
        exact ⟨_, ha, by simp only [num, he]⟩
  · have hp : plans J w tr i = none := by simpa [Is] using hi
    simp only [ite_eq_right hi, hp, planLaw]
    rw [Measure.map_const, measure_univ, one_smul]
    rfl

theorem streams_ov {n : ℕ} (hn : D.1 = n + 1) (τ : ℕ → ℝ) (c : ℕ → Fin (n+1)) :
    streams J w (ov J.interior.key u τ) tr =
      fun i m => if i ∈ Is J w tr then num J w u tr i
        ((if i ∈ Is J w tr then fun m =>
          (⟨slot (n+1) (τ (Nat.nth (fun j => (⟨slot (n+1) (τ j), slot_lt n.succ_pos _⟩ : Fin (n+1)) ∈
            Qs J w u tr n i) m)), slot_lt n.succ_pos _⟩ : Fin (n+1)) else c) m) else 0 := by
  funext i m
  by_cases hi : i ∈ Is J w tr
  · obtain ⟨ev, P, he, hp, hP⟩ := is_spec hi
    have hq : ∀ a : Fin (n+1), a ∈ Qs J w u tr n i ↔ lab J w u a ∈ kept J w ev := by
      intro a
      constructor
      · rintro ⟨ev', he', ha⟩; cases he.symm.trans he'; exact ha
      · exact fun ha => ⟨ev, he, ha⟩
    simp only [ite_eq_left hi, hq, streams, he, streamOf, hP, start_ov, num,
      targetAt_ov J w u (by omega : 0 < D.1), hn]
    simp
  · have hp : plans J w tr i = none := by simpa [Is] using hi
    simp only [ite_eq_right hi, streams]
    cases he : tr[i]? with
    | none => rfl
    | some ev =>
      have : planOf J w ev = none := by simpa [plans, he] using hp
      simp [streamOf, this]

end CriticalFK.P956

#print axioms CriticalFK.P956.pushed_law
#print axioms CriticalFK.P956.streams_ov
#print axioms CriticalFK.P956.class_iff
