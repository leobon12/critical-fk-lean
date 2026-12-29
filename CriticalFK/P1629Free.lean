import CriticalFK.P865Full

/-! P1629: one piece of an admissible schedule which is a ring slice or a bridge cannot serve two disjoint
disks of callers. So more disjoint disks than requests, each with a triangle, force a sweep or a terminal at
the centre of one of these triangles. No limit, no law. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1629
open I01 S03 P873 P872 P865

variable {x : PalmSample}

/-- `P865.child_step` with the whole caller. -/
theorem child_step {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (c : _) (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), mosaicCaller x n = some c ∧
      (mosaicTrace x n)[l]? = some e ∧ d = detachedCaller x.2.1 c e := by
  rw [mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, q, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨c, j, e, hc, by rw [mosaicTrace, hc]; exact he, rfl⟩

theorem nameDarts_congr {u u' : S12.Address} (h : mosaicCaller x u = mosaicCaller x u') :
    nameDarts x u = nameDarts x u' := by simp [nameDarts, h]

/-- Two callers below the same caller: `b` lies in `n`, or `n` lies in a disk detached from `b`, or they are apart.
Names need not be unique here. -/
theorem compare {u n : S12.Address} (hn : Under u n) : ∀ {u' b : S12.Address},
    mosaicCaller x u = mosaicCaller x u' → Under u' b → ∀ {c c'}, mosaicCaller x n = some c →
    mosaicCaller x b = some c' → nameDarts x b ⊆ nameDarts x n ∨
      (∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), (mosaicTrace x b)[l]? = some e ∧
        nameDarts x n ⊆ range e.child.dart) ∨ Disjoint (nameDarts x n) (nameDarts x b) := by
  induction hn using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro u' b h hb c c' hc hc'
    left
    rw [nameDarts_congr h]
    exact (under_some hb hc').choose_spec.2
  | @head u w hw hn ih =>
    obtain ⟨s, rfl⟩ := hw
    intro u' b h hb c c' hc hc'
    obtain ⟨d, hd, hsub⟩ := under_some hn hc
    obtain ⟨c0, l, e, h0, he, hde⟩ := child_step hd
    have htr : mosaicTrace x u = mosaicTrace x u' := by simp [mosaicTrace, h]
    have hnd : nameDarts x (child u s) = range e.child.dart := by
      rw [nameDarts_eq hd, hde, P505.detachedCaller_disk]
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨w, ⟨s', rfl⟩, hb'⟩
    · exact Or.inr (Or.inl ⟨l, e, by rw [← htr]; exact he, hsub.trans hnd.le⟩)
    · obtain ⟨d', hd', hsub'⟩ := under_some hb' hc'
      obtain ⟨c1, l', e', h1, he', hde'⟩ := child_step hd'
      obtain rfl := Option.some.inj ((h0.symm.trans h).trans h1)
      rw [← htr] at he'
      by_cases hl : l = l'
      · subst hl
        obtain rfl := Option.some.inj (he.symm.trans he')
        exact ih (by rw [hd, hd', hde, hde']) hb' hc hc'
      · have hnd' : nameDarts x (child u' s') = range e'.child.dart := by
          rw [nameDarts_eq hd', hde', P505.detachedCaller_disk]
        refine Or.inr (Or.inr ((at_disj h0 hl).mono (hsub.trans ?_) (hsub'.trans ?_)))
        · rw [hnd]; exact child_at h0 he
        · rw [hnd']; exact child_at h0 he'

/-- If a step of `b` exposes a triangle of the disk `n`, the whole disk `b` lies in `n`. -/
theorem inside {n b : S12.Address} {c c'} (hc : mosaicCaller x n = some c) (hc' : mosaicCaller x b = some c')
    {l : ℕ} {e} (he : (mosaicTrace x b)[l]? = some e) {t}
    (ht : t ∈ At x b l \ range e.child.dart) (hn : t ∈ nameDarts x n) : nameDarts x b ⊆ nameDarts x n := by
  have htb : t ∈ nameDarts x b := st_sub hc' l (at_sub l ht.1)
  have key : ∀ ρ, Under ρ n → Under ρ b → nameDarts x b ⊆ nameDarts x n := by
    intro ρ h1 h2
    rcases compare h1 rfl h2 hc hc' with h | ⟨l', e', he', h⟩ | h
    · exact h
    · exfalso
      have h3 := h hn
      have : l = l' := by
        by_contra hl
        exact disjoint_left.mp (at_disj hc' hl) ht.1 (child_at hc' he' h3)
      subst this
      obtain rfl := Option.some.inj (he.symm.trans he')
      exact ht.2 h3
    · exact (disjoint_left.mp h hn htb).elim
  obtain ⟨pair, hp⟩ := cut_of hc
  have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
    rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
  rcases under_root n with h1 | h1 <;> rcases under_root b with h2 | h2
  · exact key _ h1 h2
  · exact (disjoint_left.mp hroot ((under_some h1 hc).choose_spec.2 hn)
      ((under_some h2 hc').choose_spec.2 htb)).elim
  · exact (disjoint_left.mp hroot ((under_some h2 hc').choose_spec.2 htb)
      ((under_some h1 hc).choose_spec.2 hn)).elim
  · exact key _ h1 h2

variable {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

def isTerminal : MosaicRequest → Bool
  | .terminal _ _ => true
  | _ => false

/-- **More disjoint disks than requests**: a sweep or a terminal contains the centre of one of the triangles. -/
theorem free_piece (A : Adm x P q m) {N : ℕ} (hN : q.length < N) (n : Fin N → S12.Address)
    (hc : ∀ k, ∃ c, mosaicCaller x (n k) = some c) (t : Fin N → ST1.Flag (ST4.size x.1))
    (ht : ∀ k, (.inl (t k) : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x (n k))
    (hd : ∀ k k', k ≠ k' →
      (.inl (t k) : TutteSide (ST1.representative x.2.1.1.1)) ∉ nameDarts x (n k')) :
    ∃ k i r, q[i]? = some r ∧ centreOf x (t k) ∈ (readMosaicPiece x P q m i r).cell ∧
      (r.isSweep = true ∨ isTerminal r = true) := by
  by_contra hno
  choose i r hr hy using fun k => A.cover (centreOf x (t k))
  have hlt : ∀ k, i k < q.length := fun k => (List.getElem?_eq_some_iff.mp (hr k)).1
  obtain ⟨k, k', hk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => (⟨i k, hlt k⟩ : Fin q.length))
    (by simpa using hN)
  have he : i k = i k' := congrArg Fin.val he
  -- the piece of `k` is a designated step of a caller inside of the disk `k`
  have key : ∀ k, ∃ c, mosaicCaller x (r k).address = some c ∧ (.inl (t k) : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x (r k).address ∧
      nameDarts x (r k).address ⊆ nameDarts x (n k) := by
    intro k
    have hv := A.valid _ _ (hr k)
    obtain ⟨c, hck⟩ := hc k
    have hce : ¬ IsCentral (r k) := by
      rintro ⟨u, v, h⟩
      obtain ⟨pair, hp⟩ := cut_of hck
      have h1 := hy k
      rw [h] at h1
      exact (P874.central_split x hp).2.2.2 _ _ (t k) h1 (in_roots hp hck (ht k))
    obtain ⟨d, hd⟩ := caller_of hv hce
    rcases centre_cases hv hce (hy k) with ⟨⟨u, v, h⟩, -⟩ | ⟨⟨u, h⟩, -⟩ | ⟨-, e, h1, h2⟩
    · exact (hno ⟨k, _, _, hr k, hy k, Or.inl (by rw [h]; rfl)⟩).elim
    · exact (hno ⟨k, _, _, hr k, hy k, Or.inr (by rw [h]; rfl)⟩).elim
    · exact ⟨d, hd, st_sub hd _ (at_sub _ h2.1), inside hck hd h1 h2 (ht k)⟩
  obtain ⟨-, -, hy1, -⟩ := key k
  obtain ⟨-, -, -, h2⟩ := key k'
  have hrr : r k = r k' := by
    have := hr k; rw [he, hr k'] at this; exact (Option.some.inj this).symm
  rw [hrr] at hy1
  exact hd k k' hk (h2 hy1)

#print axioms free_piece
end CriticalFK.P1629
