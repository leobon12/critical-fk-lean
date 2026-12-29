import CriticalFK.P1302Plan
import CriticalFK.P1404Stable

/-! P1596: the callers which a chart uses, their steps, and which of them the requests need. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1596
open I01 P1302 P1404 P873 P872 P865

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

abbrev reqs (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests

theorem mem_ancestors {a b : S12.Address} : a ∈ ancestors b ↔ a <+: b ∧ (a ≠ [] ∨ b.head? ≠ some 0) := by
  simp [ancestors, List.mem_filter, List.mem_inits]

theorem mem_callers {a : S12.Address} : a ∈ callers c ↔ ∃ r ∈ reqs c, a ∈ ancestors r.address := by
  simp [callers, List.mem_dedup, List.mem_flatMap]

theorem prefix_take {a b : S12.Address} (h : a <+: b) : b.take a.length = a := by
  obtain ⟨l, rfl⟩ := h; simp

theorem caller_req {a : S12.Address} (h : a ∈ callers c) :
    ∃ (i : ℕ) (r : MosaicRequest), (reqs c)[i]? = some r ∧ r.address.take a.length = a := by
  obtain ⟨r, hr, ha⟩ := mem_callers.1 h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  exact ⟨i, r, hi, prefix_take (mem_ancestors.1 ha).1⟩

theorem child_ne (n : S12.Address) (s : ℕ) : child n s ≠ [] ∧ child n s ≠ [0] := by
  unfold child
  split_ifs with h
  · simp
  · exact ⟨by simp, fun he => h (by
      have := congrArg List.length he
      simp at this
      exact this)⟩

theorem child_drop (n : S12.Address) (s : ℕ) : (child n s).dropLast = n := by
  unfold child; split_ifs with h <;> simp [h]

theorem child_of {b : S12.Address} (h : b ≠ []) (h' : b ≠ [0]) : ∃ s, b = child b.dropLast s := by
  rcases P1311.address_cases b with rfl | rfl | ⟨l, s, rfl⟩
  · exact absurd rfl h
  · exact absurd rfl h'
  · exact ⟨s, by rw [child_drop]⟩

theorem child_step (x : PalmSample) (n : S12.Address) (s : ℕ) : childStep x (child n s) =
    (Encodable.decode (α := Bool × ℚ × ℕ) s).bind fun q =>
      if q.2.1 ≤ 0 then none else (mosaicJumpIndices x n (palmBlue x) q.2.1 q.1)[q.2.2]? := by
  unfold childStep
  rw [child_drop]
  unfold child
  by_cases h : n = []
  · subst h; simp
  · simp [h]

theorem child_mem {n : S12.Address} {s : ℕ} (h : child n s ∈ callers c) : n ∈ callers c := by
  obtain ⟨r, hr, ha⟩ := mem_callers.1 h
  obtain ⟨h1, -⟩ := mem_ancestors.1 ha
  refine mem_callers.2 ⟨r, hr, mem_ancestors.2 ?_⟩
  unfold child at h1
  split_ifs at h1 with hn
  · subst hn
    refine ⟨List.nil_prefix, .inr ?_⟩
    obtain ⟨l, hl⟩ := h1
    rw [← hl]; simp
  · exact ⟨(List.prefix_append _ _).trans h1, .inl hn⟩

theorem drop_mem {b : S12.Address} (hb : b ∈ callers c) (h : b ≠ []) (h' : b ≠ [0]) : b.dropLast ∈ callers c := by
  obtain ⟨s, hs⟩ := child_of h h'
  exact child_mem (hs ▸ hb)

theorem child_exists {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ c l e, mosaicCaller x n = some c ∧ childStep x (child n s) = some l ∧ (mosaicTrace x n)[l]? = some e ∧
      d = detachedCaller x.2.1 c e := by
  obtain ⟨c, f, κ, r, l, e, h1, h2, h3, h4, h5, h6⟩ := child_read h
  refine ⟨c, l, e, h1, ?_, h5, h6⟩
  rw [child_step, h2]
  simp [h3, h4]

theorem caller_some (A : Alive x P (reqs c) m) {a : S12.Address} (h : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := by
  obtain ⟨i, r, hi, ha⟩ := caller_req h
  by_cases hc : IsCentral r
  · obtain ⟨s, v, rfl⟩ := hc
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (A.valid i _ hi).2.1
    have hz : mosaicState x [] 0 = some z := hz
    obtain ⟨d, hd⟩ := P1118.caller_of_state hz
    have : a = [] := by rw [← ha]; exact List.take_nil
    exact ⟨d, this ▸ hd⟩
  · obtain ⟨d, hd⟩ := caller_of (A.valid i r hi) hc
    rcases take_under r.address a.length with h0 | h0
    · rw [← ha, h0]
      obtain ⟨D, hD⟩ := caller_root hd
      exact ⟨_, hD x.2.1.2⟩
    · rw [ha] at h0
      obtain ⟨d', hd', -⟩ := under_some h0 hd
      exact ⟨d', hd'⟩

theorem under_plain (A : Alive x P (reqs c) m) {a : S12.Address} (h : a ∈ callers c) (h0 : a ≠ []) :
    ∃ (i : ℕ) (r : MosaicRequest), (reqs c)[i]? = some r ∧ Plain r ∧ Under a r.address := by
  obtain ⟨i, r, hi, ha⟩ := caller_req h
  have hc : ¬ IsCentral r := by
    rintro ⟨s, v, rfl⟩
    exact h0 (by rw [← ha]; exact List.take_nil)
  have hu : Under a r.address := by
    rcases take_under r.address a.length with h1 | h1
    · exact absurd (ha.symm.trans h1) h0
    · rwa [ha] at h1
  by_cases hf : P874.IsFresh r
  · obtain ⟨b, rfl⟩ := hf
    obtain ⟨l, j, r', hN⟩ := fresh_needs A hi
    exact ⟨j, r', hN.1, hN.2.1, hu.trans hN.occurs.1⟩
  · exact ⟨i, r, hi, ⟨hc, fun a h => hf ⟨a, h⟩⟩, hu⟩

theorem entered_need (A : Alive x P (reqs c) m) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ l i r, childStep x b = some l ∧ Needs x P (reqs c) m b.dropLast l i r := by
  obtain ⟨s, hs⟩ := child_of h1 h2
  obtain ⟨i, r, hi, hr, hu⟩ := under_plain A hb h1
  obtain ⟨d, hd⟩ := caller_some A hb
  rw [hs] at hd hu
  obtain ⟨c0, l, e, -, h4, h5, h6⟩ := child_exists hd
  exact ⟨l, i, r, by rw [hs]; exact h4, needs_child hi hr hu hd h5 (by rw [h6, P505.detachedCaller_disk])⟩

theorem mem_entered {a : S12.Address} {i : ℕ} : i ∈ entered c x a ↔
    ∃ b ∈ callers c, (b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = a) ∧ childStep x b = some i := by
  simp only [entered, List.mem_filterMap]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  by_cases h : b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = a
  · rw [ite_eq_left h]; exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
  · rw [ite_eq_right h]; exact ⟨fun e => (Option.noConfusion rfl (heq_of_eq e)), fun e => absurd e.1 h⟩

theorem foldr_mem (l : List ℕ) (h : 0 < l.foldr max 0) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons] at h ⊢
    rcases le_total (l.foldr max 0) a with h1 | h1
    · rw [max_eq_left h1]; exact List.mem_cons_self
    · rw [max_eq_right h1] at h ⊢; exact List.mem_cons_of_mem _ (ih h)

/-- The last seen step of a caller is needed. -/
theorem stop_need (A : Alive x P (reqs c) m) {a : S12.Address} (h : 0 < stopStep c x P m a) :
    ∃ i r, Needs x P (reqs c) m a (stopStep c x P m a - 1) i r := by
  have hm : stopStep c x P m a ∈ _ := foldr_mem _ h
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨p, hp, hl⟩ := List.mem_map.1 hm
    obtain ⟨hp, ha⟩ := List.mem_filter.1 hp
    have ha : p.request.address = a := by simpa using ha
    obtain ⟨i, hi, he⟩ := piece_read hp
    have hl' : (readMosaicPiece x P (reqs c) m i p.request).last = stopStep c x P m a := by rw [← he]; exact hl
    refine ⟨i, p.request, hi, ⟨?_, ?_⟩, .inl ⟨ha, by omega⟩⟩
    · rintro ⟨s, v, h1⟩
      rw [h1] at hl'
      have : (readMosaicPiece x P (reqs c) m i (.central s v)).last = 0 := rfl
      omega
    · intro b h1
      rw [h1] at hl'
      have : (readMosaicPiece x P (reqs c) m i (.fresh b)).last = 0 := rfl
      omega
  · obtain ⟨i, hi, hl⟩ := List.mem_map.1 hm
    obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h4⟩ := mem_entered.1 hi
    obtain ⟨l, i', r, h5, hN⟩ := entered_need A hb h1 h2
    obtain rfl := Option.some.inj (h4.symm.trans h5)
    refine ⟨i', r, ?_⟩
    rw [← hl, Nat.add_sub_cancel]; exact hN

theorem entered_lt {a : S12.Address} {i : ℕ} (h : i ∈ entered c x a) : i < stopStep c x P m a := by
  have := le_foldr_max (l := ((finiteMosaicPieces x P c.key.requests m).filter fun p : MosaicPiece x =>
      p.request.address = a).map (fun p : MosaicPiece x => p.last) ++ (entered c x a).map (· + 1))
    (List.mem_append_right _ (List.mem_map.2 ⟨i, h, rfl⟩))
  exact this

end CriticalFK.P1596
