import CriticalFK.P465Born
import CriticalFK.P201Core

/-! P465: **completed loops** (deterministic). The inside of a loop is a component of the complement of the path at all times after the end of its
tour; different loops have disjoint insides and different end times; the end of a tour is a free time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (geometricMarks CompletedPositive)
open S05 (parentTrace targetComponent)

variable {h : HField} {g : S05.Geometry} {d : S05.MarkedD} {x y : ℂ} {a b a' b' T : ℝ≥0} {V V' : Set ℂ}

/-- A connected set off the boundary of `V` which meets `V` is in `V`. -/
theorem sub_of_front {C V : Set ℂ} (hC : IsPreconnected C) (hV : IsOpen V) (hd : ∀ w ∈ C, w ∉ frontier V) (hne : (C ∩ V).Nonempty) : C ⊆ V := by
  intro w hw
  by_contra hn
  obtain ⟨u, hu, hu'⟩ := P211.meets_frontier hC hV hne ⟨w, hw, hn⟩
  exact hd u hu hu'

theorem Lp.off (L : Lp (parentTrace d g) a b V) : V ⊆ IGBlueprint.D \ parentTrace d g '' Icc 0 b := by
  refine fun z hz => ⟨L.inside (subset_closure hz), ?_⟩
  rintro ⟨t, ht, rfl⟩
  rcases lt_or_ge t a with k | k
  · exact L.fresh t k (subset_closure hz)
  · have h1 : parentTrace d g t ∈ frontier V := by rw [L.rim]; exact ⟨t, ⟨k, ht.2⟩, rfl⟩
    rw [L.isOpen.frontier_eq] at h1
    exact h1.2 hz

theorem Lp.disj (hd : P112.Marks d) (hg : P106.Gen g) (L : Lp (parentTrace d g) a b V) : Disjoint V (targetComponent d g b) := by
  rw [disjoint_left]
  intro z hz hz'
  have hT := P112.target_spec hd hg.tame b
  have h1 : targetComponent d g b ⊆ V := by
    refine sub_of_front (P112.comp_conn hT.1) L.isOpen (fun w hw k => ?_) ⟨z, hz', hz⟩
    rw [L.rim] at k
    exact (P212.target_off hd hg.tame b hw).2 (image_mono (Icc_subset_Icc_left zero_le) k)
  have hy : d.2 ∉ closure V := fun k => (mem_ball_zero_iff.1 (L.inside k)).ne hd.2.1
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hy
  obtain ⟨e, he, hed⟩ := P212.target_close hd hg.tame b hρ
  exact hb hed (subset_closure (h1 he))

/-- The path is never inside. -/
theorem Lp.free (hd : P112.Marks d) (hg : P106.Gen g) (L : Lp (parentTrace d g) a b V) (t : ℝ≥0) : parentTrace d g t ∉ V := by
  rcases le_total b t with k | k
  · exact P212.no_return hd hg k L.isOpen (L.disj hd hg)
  · exact fun hm => (L.off hm).2 ⟨t, ⟨zero_le, k⟩, rfl⟩

/-- The inside is a component at every later time. -/
theorem Lp.comp (hd : P112.Marks d) (hg : P106.Gen g) (L : Lp (parentTrace d g) a b V) (hT : b ≤ T) {q : ℂ} (hq : q ∈ V) :
    connectedComponentIn (IGBlueprint.D \ parentTrace d g '' Icc 0 T) q = V := by
  have h1 : V ⊆ IGBlueprint.D \ parentTrace d g '' Icc 0 T := fun z hz =>
    ⟨L.inside (subset_closure hz), by rintro ⟨t, -, rfl⟩; exact L.free hd hg t hz⟩
  refine Subset.antisymm ?_ (L.conn.subset_connectedComponentIn hq h1)
  refine sub_of_front isPreconnected_connectedComponentIn L.isOpen (fun w hw k => ?_) ⟨q, mem_connectedComponentIn (h1 hq), hq⟩
  rw [L.rim] at k
  exact (connectedComponentIn_subset _ _ hw).2 (image_mono (Icc_subset_Icc zero_le hT) k)

/-- A region of the disk with the boundary of the loop is the inside. -/
theorem Lp.eq_of_front (L : Lp (parentTrace d g) a b V) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hUn : U.Nonempty)
    (hUD : U ⊆ IGBlueprint.D) (e : frontier U = frontier V) : U = V := by
  have offU : ∀ {W : Set ℂ}, IsOpen W → ∀ w ∈ W, w ∉ frontier W := fun hW w hw k => by
    rw [hW.frontier_eq] at k; exact k.2 hw
  by_cases hm : (U ∩ V).Nonempty
  · refine Subset.antisymm (sub_of_front hUc L.isOpen (fun w hw => e ▸ offU hU w hw) hm)
      (sub_of_front L.conn hU (fun w hw => e ▸ offU L.isOpen w hw) (by rwa [inter_comm]))
  · exfalso
    have h1 : ∀ w ∈ U, w ∉ closure V := fun w hw k => by
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 k U hU hw
      exact hm ⟨v, hv, hv'⟩
    obtain ⟨u, hu⟩ := hUn
    have h2 : (closure V)ᶜ ⊆ U := by
      refine sub_of_front L.outside hU (fun w hw k => hw ?_) ⟨u, h1 u hu, hu⟩
      rw [e] at k; exact frontier_subset_closure k
    have h3 : Bornology.IsBounded (univ : Set ℂ) := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun w _ => ?_
      by_cases hw : w ∈ closure V
      · exact L.inside hw
      · exact hUD (h2 hw)
    exact NormedSpace.unbounded_univ ℝ ℂ h3

/-- Loops with a common inner point are finished at the same time. -/
theorem Lp.time_eq (hd : P112.Marks d) (hg : P106.Gen g) (L : Lp (parentTrace d g) a b V) (L' : Lp (parentTrace d g) a' b' V') {z : ℂ}
    (hz : z ∈ V) (hz' : z ∈ V') : b = b' := by
  have key : ∀ {a b a' b' : ℝ≥0} {V V' : Set ℂ}, Lp (parentTrace d g) a b V → Lp (parentTrace d g) a' b' V' → z ∈ V → z ∈ V' → ¬ b < b' := by
    intro a b a' b' V V' L L' hz hz' hlt
    have e : V = V' := (L.comp hd hg hlt.le hz).symm.trans (L'.comp hd hg le_rfl hz')
    subst e
    have h1 : a' ≤ a := not_lt.1 fun k => L'.fresh a k (frontier_subset_closure (by rw [L.rim]; exact ⟨a, ⟨le_rfl, L.lt.le⟩, rfl⟩))
    exact L.lt.ne (L'.inj ⟨h1, L.lt.trans hlt⟩ ⟨h1.trans L.lt.le, hlt⟩ L.closed)
  exact le_antisymm (not_lt.1 (key L' L hz' hz)) (not_lt.1 (key L L' hz hz'))

/-- Loops which are finished at the same time have the same inside. -/
theorem Lp.set_eq (L : Lp (parentTrace d g) a b V) (L' : Lp (parentTrace d g) a' b V') : V = V' := by
  have key : ∀ {a a' : ℝ≥0} {V V' : Set ℂ}, Lp (parentTrace d g) a b V → Lp (parentTrace d g) a' b V' → ¬ a < a' := by
    intro a a' V V' L L' hlt
    exact hlt.ne (L.inj ⟨le_rfl, L.lt⟩ ⟨hlt.le, L'.lt⟩ (L.closed.trans L'.closed.symm))
  obtain rfl := le_antisymm (not_lt.1 (key L' L)) (not_lt.1 (key L L'))
  exact L'.eq_of_front L.isOpen L.conn L.ne (subset_closure.trans L.inside) (L.rim.trans L'.rim.symm)

/-! ## Points in completed loops -/

/-- The point is inside a loop whose tour ends at `b`. -/
def Lo (x y : ℂ) (g : S05.Geometry) (z : ℂ) (b : ℝ≥0) : Prop :=
  ∃ j a V, g.excursion j = some (a, b) ∧ Lp (parentTrace (geometricMarks x y) g) a b V ∧ z ∈ V

theorem Lo.time (G : Good h g) (hd : GoodMarks x y) {z : ℂ} (H : Lo x y g z b) (H' : Lo x y g z b') : b = b' := by
  obtain ⟨-, a, V, -, L, hz⟩ := H
  obtain ⟨-, a', V', -, L', hz'⟩ := H'
  exact L.time_eq (marks hd) G.tour.fine.gen L' hz hz'

variable {A : Layer}

theorem cel_comp (G : Good h g) (hA : A.trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) g '' Icc 0 T)) {z : ℂ}
    (hz : z ∈ P201.off dWin A) : (P201.cel (P201.off dWin A) (P201.ix (P201.off dWin A) z) : Set ℂ) =
      connectedComponentIn (IGBlueprint.D \ parentTrace (geometricMarks x y) g '' Icc 0 T) z := by
  obtain ⟨h1, h2⟩ := P201.ix_spec hz
  rw [P201.cel_idx h1, ← off_eq hA G.tame]
  exact connectedComponentIn_eq h2

/-- The cell of a point in a completed loop. -/
theorem Lp.cell (G : Good h g) (hd : GoodMarks x y) (hA : A.trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) g '' Icc 0 T))
    {z : ℂ} (hT : b ≤ T) (L : Lp (parentTrace (geometricMarks x y) g) a b V) (hz : z ∈ V) : z ∈ P201.off dWin A ∧
      (P201.cel (P201.off dWin A) (P201.ix (P201.off dWin A) z) : Set ℂ) = V := by
  have h1 : z ∈ P201.off dWin A := by
    show z ∈ points dWin \ A.trace
    rw [off_eq hA G.tame]
    exact ⟨L.inside (subset_closure hz), by rintro ⟨t, -, rfl⟩; exact L.free (marks hd) G.tour.fine.gen t hz⟩
  exact ⟨h1, (cel_comp G hA h1).trans (L.comp (marks hd) G.tour.fine.gen hT hz)⟩

/-- Labels other than `c` are in completed loops. -/
theorem loop_of_label (G : Good h g) (hd : GoodMarks x y) {c : ℝ}
    (hL : ∀ n, CellIndex dWin A n → LabelRule c x y g T A n) {z : ℂ} (hz : z ∈ P201.off dWin A)
    (hl : A.label (P201.ix (P201.off dWin A) z) ≠ c) : ∃ b ≤ T, Lo x y g z b := by
  obtain ⟨h1, h2⟩ := P201.ix_spec hz
  set n := P201.ix (P201.off dWin A) z
  have h3 := (hL n ((P201.cellIndex_iff _ _ _).2 h1)).2
  obtain ⟨j, a, b, hj, hb, hf⟩ := not_not.1 (mt h3 hl)
  obtain ⟨V, L⟩ := G.lp hd hj
  have hzc : z ∈ points (S10.cell dWin A n) := P201.mem_cell.2 (P201.mem_cel_ix hz)
  have hc : IsPreconnected (points (S10.cell dWin A n)) := by
    rw [P201.cell_eq, P201.cel_idx h1]; exact isPreconnected_connectedComponentIn
  have hD : points (S10.cell dWin A n) ⊆ IGBlueprint.D := fun w hw => by
    have := P201.off_le _ _ (P201.cel_le _ _ (P201.mem_cell.1 hw)); rw [← pts]; exact this
  have e := L.eq_of_front (S10.cell dWin A n).isOpen hc ⟨z, hzc⟩ hD (hf.trans L.rim.symm)
  exact ⟨b, hb, j, a, V, hj, L, e ▸ hzc⟩

/-- Completed loops have other labels than `c`. -/
theorem label_of_loop (G : Good h g) (hd : GoodMarks x y)
    (hA : A.trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) g '' Icc 0 T)) {c : ℝ}
    (hL : ∀ n, CellIndex dWin A n → LabelRule c x y g T A n) {z : ℂ} (H : Lo x y g z b) (hb : b ≤ T) :
    z ∈ P201.off dWin A ∧ A.label (P201.ix (P201.off dWin A) z) ≠ c := by
  obtain ⟨j, a, V, hj, L, hz⟩ := H
  obtain ⟨h1, h2⟩ := Lp.cell G hd hA hb L hz
  have h3 := (P201.ix_spec h1).1
  have h4 : points (S10.cell dWin A (P201.ix (P201.off dWin A) z)) = V := by rw [P201.cell_eq]; exact h2
  have h5 := (hL _ ((P201.cellIndex_iff _ _ _).2 h3)).1 _ ⟨j, a, b, hj, hb, by rw [h4]; exact L.rim, rfl⟩
  have hg := P201.gap_pos
  refine ⟨h1, ?_⟩
  rw [h5]
  split_ifs
  · intro k; linarith
  · intro k; linarith

/-- **The end of a tour is a free time.** -/
theorem free_end (G : Good h g) {j : ℕ} (hj : g.excursion j = some (a, b)) :
    S05.ZeroGap g b ∧ ¬ StartsTour g b := by
  have key : ∀ {j' a' b'}, g.excursion j' = some (a', b') → a' ≤ b → b < b' → False := by
    intro j' a' b' hj' h1 h2
    obtain ⟨n, hn, S⟩ := G.tour.tours j a b hj
    obtain ⟨n', hn', S'⟩ := G.tour.tours j' a' b' hj'
    have e1 : g.clock a = g.clock b := (S.still a ⟨le_rfl, S.lt.le⟩).trans (S.still b ⟨S.lt.le, le_rfl⟩).symm
    have e2 : g.clock b = g.clock b' := (S'.still b ⟨h1, h2.le⟩).trans (S'.still b' ⟨h1.trans h2.le, le_rfl⟩).symm
    obtain ⟨i, u, v, hi, hu, hv⟩ := G.tour.pause a b' (S.lt.trans h2) (e1.trans e2)
    obtain ⟨m, hm, R⟩ := G.tour.tours i u v hi
    exact S.lt.ne (R.once ⟨hu, S.lt.trans (h2.trans_le hv)⟩ ⟨hu.trans S.lt.le, h2.trans_le hv⟩ S.closed)
  refine ⟨(G.tour.zeroGap_iff b).2 ?_, ?_⟩
  · rintro ⟨j', a', b', hj', hI⟩; exact key hj' hI.1.le hI.2
  · rintro ⟨j', b', hj'⟩
    obtain ⟨n', hn', S'⟩ := G.tour.tours j' b b' hj'
    exact key hj' le_rfl S'.lt

end CriticalFK.P465
