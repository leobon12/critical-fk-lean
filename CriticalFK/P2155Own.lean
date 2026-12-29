import CriticalFK.P2119Pair
import CriticalFK.P1926Own
import CriticalFK.P1983Read

/-! P2155: one realized chart x of a code which is `Shut`. A triangle taken off by a step before the terminal belongs to a sweep, to a designated
jump, or lies in an entered disk (`Term.owner`; `P1926.owner` with the terminals for `Lively`). So a step outside of the sweeps is entered or cuts
off a disk without a triangle, and its ring is covered by slices. No clause `NoGap` and no `Closed`: a step may be forgotten, a designated disk
need not be entered. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2155
open I01 S03 P873 P872 P865
open P1302 (callers childStep entered stopStep last_le_stop)
open P1598 (rq pc pc_request pc_mem mem_pc)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Realized, and every caller has a terminal. -/
structure Term (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  adm : Adm x P (rq c) m
  stop : ∀ a ∈ callers c, ∃ t, MosaicRequest.terminal a t ∈ rq c

namespace Term
variable (G : Term c P m x)
include G

theorem term {a : S12.Address} (h : a ∈ callers c) : ∃ (j : ℕ) (t : MosaicTime), (rq c)[j]? = some (MosaicRequest.terminal a t) := by
  obtain ⟨t, ht⟩ := G.stop a h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
  exact ⟨j, t, hj⟩

theorem caller {a : S12.Address} (h : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := by
  obtain ⟨j, t, hj⟩ := G.term h
  exact caller_of (G.adm.valid j _ hj) (by rintro ⟨_, _, h⟩; cases h)

/-- An entered step and the terminal of its child. -/
theorem entered_data {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) :
    ∃ (s : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)) (d ca : FanCaller (ST1.representative x.2.1.1.1)) (j : ℕ) (t : MosaicTime), child a s ∈ callers c ∧ childStep x (child a s) = some l ∧ (mosaicTrace x a)[l]? = some e ∧
      mosaicCaller x (child a s) = some d ∧ d.disk = e.child ∧ mosaicCaller x a = some ca ∧
      (rq c)[j]? = some (MosaicRequest.terminal (child a s) t) := by
  obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩ := P1596.mem_entered.1 hl
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  obtain ⟨d, hd⟩ := G.caller hb
  obtain ⟨j, t, hj⟩ := G.term hb
  rw [hs] at hb h3 hd hj
  obtain ⟨l', e, h4, h5, h6⟩ := P1597.childStep_child hd
  rw [h3] at h4
  cases h4
  obtain ⟨ca, hca⟩ := P1118.caller_of_trace h5
  exact ⟨s, e, d, ca, j, t, hb, h3, h5, hd, h6, hca, hj⟩

/-- The disk of an entered step meets no other piece of the parent. -/
theorem excluded {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {e} (he : (mosaicTrace x a)[l]? = some e) {i r}
    (hi : (rq c)[i]? = some r) (hr : r.address = a) (h : range e.child.dart ⊆ (pc c x P m i r).ownedDarts) : False := by
  obtain ⟨s, e', d, ca, j, t, -, -, h1, h2, h3, -, hj⟩ := G.entered_data hl
  rw [he] at h1
  cases h1
  have hne : j ≠ i := by
    rintro rfl
    rw [hj] at hi
    cases hi
    exact P1597.under_child_ne (.refl) hr
  obtain ⟨d', -, ⟨q, hq⟩, hs⟩ := G.adm.darts hj
  have h4 := hs hq
  rw [nameDarts_eq h2, h3] at h4
  exact disjoint_left.1 (G.adm.apart j _ i _ hj hi hne).1 hq (h h4)

theorem sweep_free {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {j t u} (hj : (rq c)[j]? = some (MosaicRequest.sweep a t u))
    (h1 : (pc c x P m j (.sweep a t u)).first ≤ l) : (pc c x P m j (.sweep a t u)).last ≤ l := by
  by_contra h2
  rw [not_le] at h2
  obtain ⟨s, e, d, ca, -, -, -, -, he, -⟩ := G.entered_data hl
  refine G.excluded hl he hj rfl fun d hd => ⟨e, ?_, hd⟩
  set p := pc c x P m j (.sweep a t u) with hp
  refine List.mem_of_getElem? (i := l - p.first) ?_
  change (((mosaicTrace x a).drop p.first).take (p.last - p.first))[l - p.first]? = _
  rw [List.getElem?_take, List.getElem?_drop, ite_eq_left (by omega), Nat.add_sub_cancel' h1, he]

theorem terminal_free {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {j t} (hj : (rq c)[j]? = some (MosaicRequest.terminal a t)) :
    l < (pc c x P m j (.terminal a t)).first := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨s, e, d, ca, -, -, -, -, he, -, -, hca, -⟩ := G.entered_data hl
  obtain ⟨y, hy, -⟩ := G.adm.alive j a t hj
  have hy' : mosaicState x a (pc c x P m j (.terminal a t)).first = some y := hy
  have ho : (pc c x P m j (.terminal a t)).ownedDarts = range y.disk.dart := by
    unfold MosaicPiece.ownedDarts; rw [pc_request]; simp only [pc, hy]; rfl
  refine G.excluded hl he hj rfl ?_
  rw [ho]
  intro d hd
  obtain ⟨z', hz', h5⟩ := at_sub _ (child_at hca he hd)
  exact (state_anti hca h hy' hz').2 h5

theorem stop_terminal {j a t} (hj : (rq c)[j]? = some (MosaicRequest.terminal a t)) :
    stopStep c x P m a = (pc c x P m j (.terminal a t)).first := by
  refine le_antisymm (P1597.foldr_max_le fun k hk => ?_) ?_
  · rcases List.mem_append.mp hk with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hp, ha⟩ := List.mem_filter.mp hp
      rw [decide_eq_true_eq] at ha
      obtain ⟨i, r, hi, rfl, hr⟩ := mem_pc hp
      rw [hr] at ha
      by_cases hij : i = j
      · subst hij
        rw [hj] at hi
        cases hi
        exact le_rfl
      have hs := G.adm.separate i _ j _ hi hj hij
      unfold MosaicPiece.Separate at hs
      rw [pc_request, pc_request] at hs
      cases r with
      | fresh b => exact Nat.zero_le _
      | central t u => exact Nat.zero_le _
      | terminal b t' => exact absurd ha hs
      | sweep | bridge | face | chunk => exact hs ha
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact G.terminal_free hl hj
  · have h := last_le_stop (c := c) (pc_mem (x := x) (P := P) (m := m) hj)
    rw [pc_request] at h
    exact h

/-- **The owner of a triangle.** -/
theorem owner {a : S12.Address} {l : ℕ} (ha : a ∈ callers c) {t}
    (ht : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ At x a l) :
    (l ∈ entered c x a ∧ ∃ e, (mosaicTrace x a)[l]? = some e ∧ (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ range e.child.dart) ∨ ∃ i r, (rq c)[i]? = some r ∧ r.address = a ∧
      ((r.isSweep = true ∧ (pc c x P m i r).first ≤ l ∧ l < (pc c x P m i r).last) ∨
        ((∃ u, r = .terminal a u) ∧ (pc c x P m i r).first ≤ l) ∨
        (r.isJump = true ∧ (pc c x P m i r).first = l ∧ centreOf x t ∈ (pc c x P m i r).cell ∧ ∃ e, (mosaicTrace x a)[l]? = some e ∧
          (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∉ range e.child.dart)) := by
  have A := G.adm
  obtain ⟨ca, hca⟩ : ∃ ca, mosaicCaller x a = some ca := by
    obtain ⟨z, e, hz, -⟩ := ht
    cases h : mosaicCaller x a with
    | none => simp [mosaicState, h] at hz
    | some ca => exact ⟨ca, rfl⟩
  have hself : ∀ {n : S12.Address} {l l' : ℕ} {d ca} (_ : mosaicCaller x n = some ca),
      d ∈ At x n l → d ∈ At x n l' → l = l' := by
    intro n l l' d ca hn h1 h2
    by_contra h
    exact disjoint_left.mp (at_disj hn h) h1 h2
  have hna := st_sub hca _ (at_sub _ ht)
  obtain ⟨i, r, hi, hcell⟩ := A.cover (centreOf x t)
  have hv := A.valid i r hi
  by_cases hr : IsCentral r
  · exfalso
    obtain ⟨u, v, rfl⟩ := hr
    obtain ⟨pair, hp⟩ := cut_of hca
    exact (P874.central_split x hp).2.2.2 _ _ t hcell (in_roots hp hca hna)
  obtain ⟨cr, hcr⟩ := caller_of hv hr
  have hcase := centre_cases hv hr hcell
  have hin : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r.address := by
    rcases hcase with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
    · exact st_sub hcr _ (at_sub _ h)
    · exact st_sub hcr _ h
    · exact st_sub hcr _ (at_sub _ h)
  have hrm : r ∈ mosaicRequests c.key.requests := List.mem_of_getElem? hi
  by_cases heq : a = r.address
  · subst heq
    refine .inr ⟨i, r, hi, rfl, ?_⟩
    rcases hcase with ⟨⟨u, v, hk⟩, l', h1, h2, h3⟩ | ⟨⟨u, hk⟩, h3⟩ | ⟨hj, e1, h1, h2, h3⟩
    · obtain rfl := hself hca ht h3
      exact .inl ⟨by rw [hk]; rfl, h1, h2⟩
    · refine .inr (.inl ⟨⟨u, hk⟩, ?_⟩)
      by_contra h
      exact disjoint_left.mp (at_st hca (not_le.1 h)) ht h3
    · have hf := hself hca ht h2
      exact .inr (.inr ⟨hj, hf.symm, hcell, e1, by rw [hf]; exact h1, h3⟩)
  rcases P1926.nest_caller A ha hrm hr hca hcr with h | h | h
  · rcases Relation.ReflTransGen.cases_head h with h' | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h' heq
    · obtain ⟨d, hd, hsub⟩ := under_some hw hcr
      obtain ⟨l', e', hl', he', hn⟩ := P1597.mem_entered hrm hw hd
      have h1 := hsub hin
      rw [hn] at h1
      obtain rfl := hself hca ht (child_at hca he' h1)
      exact .inl ⟨hl', e', he', h1⟩
  · exfalso
    rcases Relation.ReflTransGen.cases_head h with h' | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h'.symm heq
    · obtain ⟨d, hd, hsub⟩ := under_some hw hca
      obtain ⟨r1, hr1, hu1⟩ := P1597.mem_callers.1 ha
      obtain ⟨l', e', hl', he', hn⟩ := P1597.mem_entered hr1 (hw.trans hu1) hd
      have h1 := hsub hna
      rw [hn] at h1
      have h2 := child_at hcr he' h1
      rcases hcase with ⟨⟨u, v, hk⟩, l2, h3, h4, h5⟩ | ⟨⟨u, hk⟩, h3⟩ | ⟨-, e1, h3, h4, h5⟩
      · obtain rfl := hself hcr h5 h2
        rw [hk] at h3 h4
        exact absurd (G.sweep_free hl' (hi.trans (congrArg some hk)) h3) (not_le.mpr h4)
      · have hs := G.terminal_free hl' (hi.trans (congrArg some hk))
        rw [← hk] at hs
        exact disjoint_left.mp (at_st hcr hs) h2 h3
      · obtain rfl := hself hcr h4 h2
        obtain rfl := Option.some.inj (h3.symm.trans he')
        exact h5 h1
  · exact (disjoint_left.mp h hna hin).elim

/-- What a step before the terminal is, if it lies in no sweep: entered, or without a triangle. -/
theorem empty_child {a : S12.Address} {l : ℕ} (ha : a ∈ callers c) (hl : l < stopStep c x P m a)
    (hs : ∀ i r, (rq c)[i]? = some r → r.address = a → r.isSweep = true → ¬ ((pc c x P m i r).first ≤ l ∧ l < (pc c x P m i r).last))
    (hn : l ∉ entered c x a) {e} (he : (mosaicTrace x a)[l]? = some e) (t) :
    (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∉ range e.child.dart := by
  intro ht
  obtain ⟨d, hd⟩ := G.caller ha
  rcases G.owner ha (child_at hd he ht) with h | ⟨i, r, hi, hr, h | ⟨⟨u, h⟩, h1⟩ | ⟨-, -, -, e', h1, h2⟩⟩
  · exact hn h.1
  · exact hs i r hi hr h.1 h.2
  · subst h
    rw [G.stop_terminal hi] at hl
    exact absurd h1 (not_le.2 hl)
  · obtain rfl := Option.some.inj (h1.symm.trans he)
    exact h2 ht

/-- The ring of a step before the terminal which lies in no sweep is covered by slices. -/
theorem ring_full {a : S12.Address} {l : ℕ} (ha : a ∈ callers c) (hl : l < stopStep c x P m a)
    (hs : ∀ i r, (rq c)[i]? = some r → r.address = a → r.isSweep = true → ¬ ((pc c x P m i r).first ≤ l ∧ l < (pc c x P m i r).last))
    {e} (he : (mosaicTrace x a)[l]? = some e) {s runs} (hst : e.step = .face s runs) {o : ℕ} (ho : o < runs.length) :
    ∃ i r, (rq c)[i]? = some r ∧ isRing r = true ∧ r.address = a ∧ (pc c x P m i r).first = l ∧
      (pc c x P m i r).outerStart ≤ o ∧ o < (pc c x P m i r).outerStop := by
  obtain ⟨d, hd⟩ := G.caller ha
  obtain ⟨z, hz, hpe, hx, -, -⟩ := step_data hd he
  obtain ⟨t, ht⟩ := ring_letter hpe hx hst ho
  have hct := ht ⟨P874.centre, rfl⟩
  have hown := exposed_at hd he hz (t := t) (by
    unfold exposedOperation
    rw [hst]
    exact Or.inl (slice_outer hst _ _ hct))
  rcases G.owner ha hown.1 with ⟨-, e', h1, h2⟩ | ⟨i, r, hi, hr, h | ⟨⟨u, h⟩, h1⟩ | ⟨hj, hf, hc, -⟩⟩
  · obtain rfl := Option.some.inj (he.symm.trans h1)
    exact (hown.2 h2).elim
  · exact (hs i r hi hr h.1 h.2).elim
  · subst h
    rw [G.stop_terminal hi] at hl
    exact absurd h1 (not_le.2 hl)
  · have hv := G.adm.valid i r hi
    have hR : isRing r = true := by
      rcases P1597.ring_of_jump hj with h | ⟨b, ε, h⟩
      · exact h
      · subst h
        obtain ⟨e2, s2, j2, -, h4, -, h5⟩ := bridge_kind hv
        subst hr
        have h5 : (mosaicTrace x b)[(pc c x P m i (.bridge b ε)).first]? = some e2 := h5
        rw [hf] at h5
        cases he.symm.trans h5
        cases hst.symm.trans h4
    refine ⟨i, r, hi, hR, hr, hf, ?_⟩
    obtain ⟨-, e2, z2, side2, runs2, -, he2, hz2, -, -, hs2, -, -, h⟩ := ring_read hR hv
    rw [hr] at he2 hz2
    erw [hf] at he2 hz2
    cases he.symm.trans he2
    cases hz.symm.trans hz2
    cases hst.symm.trans hs2
    rcases h with h | ⟨h4, h5, -⟩
    · erw [h] at hc
      obtain ⟨o', a1, a2, a3, a4⟩ := slice_letter hx hpe.1.1 hct hc
      exact ⟨le_trans a3 (by omega), lt_of_le_of_lt (by omega) a4⟩
    · exact ⟨h4.le.trans (Nat.zero_le _), ho.trans_eq h5.symm⟩

end Term
end CriticalFK.P2155
