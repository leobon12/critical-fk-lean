import CriticalFK.P1681Rings
import CriticalFK.P1483

/-! P1681: a mark never cuts a line of bridge children twice, once from outside and once from inside: the outer numbers of a ring are seen at its
caller and at bridge children of it, the inner numbers at the face child. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1681
open I01 S08 P965 P1153 P1374 P1513

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- The child number `s` of the primary caller `A` is cut off by a face step (`f = true`) or by a bridge. -/
def Kid (p : PrimaryData Ω) (ω : Ω) (A : S12.Address) (s : ℕ) (f : Bool) : Prop :=
  ∀ᶠ j in atTop, ∃ c, ∃ l : ℕ, ∃ e, finiteCaller (p.finite j ω) A = some c ∧ (callerTrace (p.finite j ω).2.1 c)[l]? = some e ∧
    finiteCaller (p.finite j ω) (P873.child A s) = some (detachedCaller (p.finite j ω).2.1 c e) ∧ isFace e.step = f

theorem kid_kind (g : Ready p ω m) {A : S12.Address} {s : ℕ} (h1 : Kid p ω A s true) (h2 : Kid p ω A s false) : False := by
  obtain ⟨j, ⟨c, l, e, q1, q2, q3, q4⟩, ⟨c', l', e', r1, r2, r3, r4⟩, d, d1, d2⟩ := (h1.and (h2.and (g.conv.caller (P873.child A s)))).exists
  cases q1.symm.trans r1
  have h3 := Option.some.inj (q3.symm.trans r3)
  cases d1.symm.trans q3
  rw [P505.detachedCaller_disk] at d2
  obtain rfl := P1153.step_unique q2 r2 d2 h3
  cases q2.symm.trans r2
  rw [q4] at r4; cases r4

theorem names (g : Ready p ω m) {n A A' : S12.Address} (h1 : P873.Follows p ω n A) (h2 : P873.Follows p ω n A') : A = A' := by
  obtain ⟨j, q1, q2, q3, c, q4, -⟩ := (h1.and (h2.and ((P1483.names_ev g.conv.caller A').and (g.conv.caller A')))).exists
  exact q3 A c q4 (q1.symm.trans (q2.trans q4))

/-- A caller born at a jump is a child, of the kind of the step. -/
theorem born_kid (g : Ready p ω m) {n n' : S12.Address} {i : ℕ} {f : Bool}
    (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e ∧ isFace e.step = f) :
    ∃ A s, P873.Follows p ω n A ∧ P873.Follows p ω n' (P873.child A s) ∧ Kid p ω A s f := by
  obtain ⟨A, v, -, hf⟩ := follow g.base n (hb.mono fun j ⟨z, e, ⟨_, c, hc, _⟩, _⟩ => ⟨c, hc⟩)
  obtain ⟨A', v', -, hf'⟩ := follow g.base n' (hb.mono fun j ⟨z, e, ⟨_, c, _, hc⟩, _⟩ => ⟨_, hc⟩)
  have key : ∀ᶠ j in atTop, ∃ s, P873.child A s = A' ∧ ∃ c, ∃ l : ℕ, ∃ e, finiteCaller (p.finite j ω) A = some c ∧ (callerTrace (p.finite j ω).2.1 c)[l]? = some e ∧
      finiteCaller (p.finite j ω) A' = some (detachedCaller (p.finite j ω).2.1 c e) ∧ isFace e.step = f := by
    filter_upwards [hb, hf, hf', P1483.names_ev g.conv.caller A'] with j ⟨z, e, ⟨⟨_, h1⟩, c, h2, h3⟩, h4⟩ h5 h6 h7
    rw [P1374.trace_same h5] at h1
    rw [h5] at h2
    rw [h6] at h3
    obtain ⟨s, hs⟩ := P1483.kid_name h2 h1
    have ht : requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, h2]
    exact ⟨s, h7 _ _ h3 hs, c, _, e, h2, ht ▸ h1, h3, h4⟩
  obtain ⟨j, s, hs, -⟩ := key.exists
  subst hs
  exact ⟨A, s, hf, hf', key.mono fun j ⟨_, _, h⟩ => h⟩

/-- The ring of request number `i` is seen at the caller `n`, from outside (`b = false`) or from inside. -/
def Reach (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (b : Bool) (i : ℕ) (n : S12.Address) : Prop :=
  ∃ A, P873.Follows p ω n A ∧
    ((∃ t u, (mosaicRequests h)[i]? = some (.central t u) ∧ (A.head? = some 0 ↔ b = true)) ∨
      ∃ a ε t u B, (mosaicRequests h)[i]? = some (.chunk a ε t u) ∧ P873.Follows p ω a B ∧
        ((b = false ∧ A = B) ∨ ∃ s, P873.child B s <+: A ∧ Kid p ω B s b))

theorem child_head (A : S12.Address) (s : ℕ) : (P873.child A s).head? = some 0 ↔ A.head? = some 0 := by
  unfold P873.child
  rcases A with _ | ⟨a, A⟩ <;> simp

theorem child_prefix (A : S12.Address) (s : ℕ) : A <+: P873.child A s := by
  obtain ⟨i, h, -⟩ := P873.child_eq_append A s
  rw [h]; exact List.prefix_append _ _

/-- Down a bridge. -/
theorem Reach.up (g : Ready p ω m) {b : Bool} {i i' : ℕ} {n n' : S12.Address} (H : Reach p ω h b i n)
    (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i' z e ∧ isFace e.step = false) : Reach p ω h b i n' := by
  obtain ⟨A, hA, H⟩ := H
  obtain ⟨A', s, h1, h2, h3⟩ := born_kid g hb
  obtain rfl := names g hA h1
  refine ⟨_, h2, ?_⟩
  rcases H with ⟨t, u, hr, h4⟩ | ⟨a, ε, t, u, B, hr, h4, h5⟩
  · exact .inl ⟨t, u, hr, (child_head A s).trans h4⟩
  · refine .inr ⟨a, ε, t, u, B, hr, h4, .inr ?_⟩
    rcases h5 with ⟨rfl, rfl⟩ | ⟨s', h5, h6⟩
    · exact ⟨s, List.prefix_rfl, h3⟩
    · exact ⟨s', h5.trans (child_prefix _ _), h6⟩

theorem Reach.inside (g : Ready p ω m) {i : ℕ} {n n' : S12.Address} {ε t u} (hr : (mosaicRequests h)[i]? = some (.chunk n ε t u))
    (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e ∧ isFace e.step = true) : Reach p ω h true i n' := by
  obtain ⟨A, s, h1, h2, h3⟩ := born_kid g hb
  exact ⟨_, h2, .inr ⟨n, ε, t, u, A, hr, h1, .inr ⟨s, List.prefix_rfl, h3⟩⟩⟩

theorem Reach.outside {i : ℕ} (g : Ready p ω m) {n : S12.Address} {ε t u} (hr : (mosaicRequests h)[i]? = some (.chunk n ε t u)) (hn : P1645.Here p ω n) :
    Reach p ω h false i n := by
  obtain ⟨A, v, -, hf⟩ := follow g.base n hn
  exact ⟨A, hf, .inr ⟨n, ε, t, u, A, hr, hf, .inl ⟨rfl, rfl⟩⟩⟩

theorem Reach.root {i : ℕ} {t u} (hr : (mosaicRequests h)[i]? = some (.central t u)) : Reach p ω h false i [] ∧ Reach p ω h true i [0] :=
  ⟨⟨[], (P873.follows_root p ω).1, .inl ⟨t, u, hr, by simp⟩⟩, ⟨[0], (P873.follows_root p ω).2, .inl ⟨t, u, hr, by simp⟩⟩⟩

theorem prefix_child {B A : S12.Address} {s s' : ℕ} (h1 : P873.child B s <+: A) (h2 : P873.child B s' <+: A) : s = s' := by
  have h3 : P873.child B s = P873.child B s' := by
    refine (List.prefix_of_prefix_length_le h1 h2 (by rw [P873.child_length, P873.child_length])).eq_of_length (by rw [P873.child_length, P873.child_length])
  unfold P873.child at h3
  split_ifs at h3 <;> simpa using h3

/-- **Outer and inner numbers of one ring are not seen at one caller.** -/
theorem Reach.not_both (g : Ready p ω m) {i i' : ℕ} {n : S12.Address} {r r'} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h)[i']? = some r')
    {c c' : ℕ} (hax : markAxis c r = markAxis c' r') (H : Reach p ω h false i n) (H' : Reach p ω h true i' n) : False := by
  obtain ⟨A, hA, H⟩ := H
  obtain ⟨A', hA', H'⟩ := H'
  obtain rfl := names g hA hA'
  rcases H with ⟨t, u, h1, h2⟩ | ⟨a, ε, t, u, B, h1, h2, h3⟩ <;> cases hr.symm.trans h1 <;>
    rcases H' with ⟨t', u', h1', h2'⟩ | ⟨a', ε', t', u', B', h1', h2', h3'⟩ <;> cases hr'.symm.trans h1'
  · exact absurd (h2.1 (h2'.2 rfl)) (by simp)
  · simp [markAxis] at hax
  · simp [markAxis] at hax
  · obtain ⟨rfl, -, -⟩ : a = a' ∧ ε = ε' ∧ c = c' := by simpa [markAxis] using hax
    obtain rfl := names g h2 h2'
    obtain ⟨s', h4, h5⟩ := h3'.resolve_left fun h => by cases h.1
    rcases h3 with ⟨-, rfl⟩ | ⟨s, h6, h7⟩
    · have := h4.length_le
      rw [P873.child_length] at this; omega
    · obtain rfl := prefix_child h6 h4
      exact kid_kind g h5 h7

end CriticalFK.P1681
#print axioms CriticalFK.P1681.Reach.not_both
