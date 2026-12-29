import CriticalFK.I01DefsFan
import CriticalFK.S03StatementsRings

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P505
open I01

theorem ringInOriginal_of_cut {n : ℕ+} {m : S03.MarkedLoop n} {k l : ℕ}
    {w : S03.RingWord k l} {D : S03.Disk k} {E : S03.Disk l}
    (h : S03.IsRingCut m w D E) : ∃ e, RingInOriginal m w D E e := by
  obtain ⟨_, _, T, e, hf, hn, hc, _, _, r, rf, rn, rc, i, hi, hr⟩ := h
  refine ⟨e.symm.trans r, ?_, ?_, ?_, i, hi, hr⟩
  · intro a
    change r (e.symm (S03.tutteFlip _ a)) = _
    have he := congrArg e.symm (hf (e.symm a))
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at he
    rw [← he, rf]
    rfl
  · intro a
    change r (e.symm (S03.tutteNext _ a)) = _
    have he := congrArg e.symm (hn (e.symm a))
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at he
    rw [← he, rn]
    rfl
  · intro a
    change (∃ t, a = Sum.inl t) ↔ S03.ringCrossed D E (r (e.symm a))
    rw [← rc]
    simpa only [e.apply_symm_apply] using (hc (e.symm a)).symm

theorem embeddedCut_exists (hr : S03.U3_ring) {n : ℕ+} (m : S03.MarkedLoop n)
    (hb : m.start.2 = false) : ∃ pair, embeddedCut m = some pair := by
  obtain ⟨q, hq, _⟩ := hr.1 n m hb
  have hex : ∃ q : S03.RingWord
      (S03.bluePerimeter (ST1.representative m.map) m.loop)
      (S03.redPerimeter (ST1.representative m.map) m.loop) ×
      (S03.Disk (S03.bluePerimeter (ST1.representative m.map) m.loop) ×
        S03.Disk (S03.redPerimeter (ST1.representative m.map) m.loop)),
      S03.IsRingCut m q.1 q.2.1 q.2.2 := ⟨q, hq⟩
  have he := ringInOriginal_of_cut hex.choose_spec
  simp only [embeddedCut, S03.selectedCut, dif_pos hex, bind, Option.bind,
    dif_pos he]
  exact ⟨_, rfl⟩

theorem embeddedCut_injective {n : ℕ+} (m : S03.MarkedLoop n) {pair}
    (h : embeddedCut m = some pair) :
    Function.Injective pair.1.dart ∧ Function.Injective pair.2.dart := by
  unfold embeddedCut at h
  dsimp only at h
  cases he : S03.selectedCut m
      (S03.bluePerimeter (ST1.representative m.map) m.loop)
      (S03.redPerimeter (ST1.representative m.map) m.loop) <;> rw [he] at h
  · simp only [bind, Option.bind] at h; contradiction
  · simp only [bind, Option.bind] at h
    split at h
    · cases Option.some.inj h
      exact ⟨(Equiv.injective _).comp (Sum.inl_injective.comp Sum.inl_injective),
        (Equiv.injective _).comp (Sum.inl_injective.comp Sum.inr_injective)⟩
    · contradiction

theorem embeddedBridge_injective {n : ℕ+} {M : ST1.Decorated n}
    {z : PeelState M} {D E : EmbeddedDisk M} (hz : Function.Injective z.disk.dart)
    (h : EmbeddedBridge z D E) : Function.Injective D.dart ∧ Function.Injective E.dart := by
  obtain ⟨e, _, hD, hE, _⟩ := h
  constructor
  · intro a b hab
    rw [hD, hD] at hab
    exact Sum.inl.inj (Sum.inl.inj (e.injective (hz hab)))
  · intro a b hab
    rw [hE, hE] at hab
    exact Sum.inr.inj (Sum.inl.inj (e.injective (hz hab)))

theorem embeddedFace_injective {k : ℕ} {x : FiniteSample k} {z s runs D E}
    (hz : Function.Injective z.disk.dart) (h : EmbeddedFace x z s runs D E) :
    Function.Injective D.dart ∧ Function.Injective E.dart := by
  obtain ⟨_, _, _, e, _, hD, hE, _⟩ := h
  constructor
  · intro a b hab
    rw [hD, hD] at hab
    exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (e.injective (hz hab))))
  · intro a b hab
    rw [hE, hE] at hab
    exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (e.injective (hz hab))))

theorem isPeelEvent_injective {k : ℕ} {x : FiniteSample k} {z a}
    (h : IsPeelEvent x z a) :
    Function.Injective a.child.dart ∧ Function.Injective a.after.disk.dart := by
  refine ⟨?_, h.2.1.1⟩
  obtain ⟨hz, _, _, _, h⟩ := h
  cases hs : a.step <;> cases hi : a.instruction <;> simp only [hs, hi] at h
  · obtain ⟨_, _, _, h, _⟩ := h
    split at h
    · exact (embeddedBridge_injective hz.1 h).1
    · exact (embeddedBridge_injective hz.1 h).2
  · exact (embeddedFace_injective hz.1 h.2.2.1).1

theorem nextPeel_certificate {k : ℕ} {x : FiniteSample k} {z a}
    (h : nextPeel x z = some a) : IsPeelEvent x z a := by
  unfold nextPeel at h
  split at h
  · cases Option.some.inj h
    exact ‹∃ a, IsPeelEvent x z a›.choose_spec
  · contradiction

/-- Every emitted event keeps its complete occurrence-level certificate. -/
theorem peelTrace_certificate {k : ℕ} (x : FiniteSample k) (fuel : ℕ) (z)
    {a} (h : a ∈ peelTrace x fuel z) : ∃ before, IsPeelEvent x before a := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at h
  | succ fuel ih =>
    simp only [peelTrace] at h
    split at h
    · simp at h
    · rename_i b hb
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨z, nextPeel_certificate hb⟩
      · exact ih _ h

theorem callerTrace_certificate {k : ℕ} (x : FiniteSample k) (c) {a}
    (h : a ∈ callerTrace x c) : ∃ before, IsPeelEvent x before a := by
  unfold callerTrace at h
  split at h
  · simp at h
  · exact peelTrace_certificate x _ _ h

theorem callerTrace_injective {k : ℕ} (x : FiniteSample k) (c) {a}
    (h : a ∈ callerTrace x c) :
    Function.Injective a.child.dart ∧ Function.Injective a.after.disk.dart := by
  obtain ⟨z, hz⟩ := callerTrace_certificate x c h
  exact isPeelEvent_injective hz

theorem detachedCaller_disk {k : ℕ} (x : FiniteSample k) (c a) :
    (detachedCaller x c a).disk = a.child := by
  unfold detachedCaller
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem terminalCaller_injective {k : ℕ} (x : FiniteSample k) (c)
    (hc : Function.Injective c.disk.dart) {d} (h : terminalCaller x c = some d) :
    Function.Injective d.disk.dart := by
  unfold terminalCaller at h
  cases ht : c.target x <;> simp only [ht, bind, Option.bind] at h
  · contradiction
  · cases hl : (callerTrace x c).getLast? <;>
      simp only [hl, Option.map_none, Option.getD_none, Option.map_some,
        Option.getD_some] at h
    · split at h
      · contradiction
      · cases Option.some.inj h; exact hc
    · rename_i a
      split at h
      · contradiction
      · cases Option.some.inj h
        exact (callerTrace_injective x c (List.mem_of_getLast? hl)).2

theorem callerChildren_injective {k : ℕ} (x : FiniteSample k) (c)
    (hc : Function.Injective c.disk.dart) {d} (h : d ∈ callerChildren x c) :
    Function.Injective d.disk.dart := by
  have hm := (List.mergeSort_perm _ _).mem_iff.mp h
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    rw [detachedCaller_disk]
    exact (callerTrace_injective x c ha).1
  · exact terminalCaller_injective x c hc (by simpa using h)

theorem descendCaller_injective {k : ℕ} (x : FiniteSample k) (c)
    (hc : Function.Injective c.disk.dart) (a) {d} (h : descendCaller x c a = some d) :
    Function.Injective d.disk.dart := by
  induction a generalizing c with
  | nil => cases Option.some.inj h; exact hc
  | cons i a ih =>
    simp only [descendCaller] at h
    cases he : (callerChildren x c)[i]? <;> simp only [he, Option.bind_none,
      Option.bind_some] at h
    · contradiction
    · exact ih _ (callerChildren_injective x c hc (List.mem_of_getElem? he)) h

theorem finiteCaller_injective (x : PalmSample) (a) {c}
    (h : finiteCaller x a = some c) : Function.Injective c.disk.dart := by
  unfold finiteCaller at h
  cases he : embeddedCut (markedLoop x) <;> simp only [he, Option.bind_none,
    Option.bind_some] at h
  · contradiction
  · have hi := embeddedCut_injective _ he
    cases a with
    | nil => cases Option.some.inj h; exact hi.1
    | cons i a =>
      cases i with
      | zero => exact descendCaller_injective x.2.1 _ hi.2 _ h
      | succ i => exact descendCaller_injective x.2.1 _ hi.1 _ h

theorem descendCaller_prefix {k : ℕ} (x : FiniteSample k) (c) (a) (j)
    (h : ∃ d, descendCaller x c (a ++ [j]) = some d) :
    ∃ d, descendCaller x c a = some d := by
  induction a generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons i a ih =>
    obtain ⟨d, hd⟩ := h
    simp only [List.cons_append, descendCaller] at hd ⊢
    cases he : (callerChildren x c)[i]? <;> simp only [he, Option.bind_none,
      Option.bind_some] at hd ⊢
    · contradiction
    · exact ih _ ⟨d, hd⟩

theorem finiteCaller_prefix (x : PalmSample) (a) (j)
    (h : ∃ c, finiteCaller x (a ++ [j]) = some c) :
    ∃ c, finiteCaller x a = some c := by
  unfold finiteCaller at h ⊢
  cases he : embeddedCut (markedLoop x) <;> simp only [he, Option.bind_none,
    Option.bind_some] at h ⊢
  · simpa using h
  · cases a with
    | nil => exact ⟨_, rfl⟩
    | cons i a =>
      cases i with
      | zero => exact descendCaller_prefix x.2.1 _ a j h
      | succ i => exact descendCaller_prefix x.2.1 _ (i :: a) j h

theorem finitePrimary_present (x : PalmSample) (P unit : ℝ) (a) :
    (∃ v, finitePrimary x P unit a = .inr v) ↔ ∃ c, finiteCaller x a = some c := by
  unfold finitePrimary
  cases finiteCaller x a <;> simp

theorem finitePrimary_prefix (x : PalmSample) (P unit : ℝ) :
    S12.PrefixClosed (finitePrimary x P unit) := by
  intro a j h
  exact (finitePrimary_present x P unit a).mpr
    (finiteCaller_prefix x a j ((finitePrimary_present x P unit _).mp h))

end CriticalFK.P505
