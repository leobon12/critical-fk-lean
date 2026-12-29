import CriticalFK.P872Outline
import CriticalFK.P872Step
import CriticalFK.P874Own

/-! P872: what the steps of ONE caller own. `At x n l`: the darts which step `l` takes off the
disk; `St x n l`: the darts of the state before step `l`. Every piece of a block owns darts of its
own steps only. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01 S03 P873

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem exact_descendMosaic (a : List ℕ) :
    ∀ {c d : FanCaller (ST1.representative x.2.1.1.1)}, Exact c.disk →
      descendMosaicCaller x c a = some d → Exact d.disk := by
  induction a with
  | nil => intro c d hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hc h
    unfold descendMosaicCaller at h
    obtain ⟨⟨f, q, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    refine ih ?_ h
    rw [P505.detachedCaller_disk]
    exact (exact_after hc (List.mem_of_getElem? he)).1

theorem exact_mosaic (h : mosaicCaller x n = some c) : Exact c.disk := by
  unfold mosaicCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := exact_cut hp
  rcases n with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact h1
  · exact exact_descendMosaic a (c := freshCaller x.2.1 pair.2 true) h2 h
  · exact exact_descendMosaic (i :: a) (c := freshCaller x.2.1 pair.1 true) h1 h

theorem Exact.good {k : ℕ+} {M : ST1.Decorated k} {D : EmbeddedDisk M} (h : Exact D) :
    P874.Good D := ⟨h.2.1, h.2.2⟩

/-- The darts of the state before step `l`. -/
def St (x : PalmSample) (n : S12.Address) (l : ℕ) : Darts x :=
  {d | ∃ z, mosaicState x n l = some z ∧ d ∈ range z.disk.dart}

/-- The darts which step `l` takes off. -/
def At (x : PalmSample) (n : S12.Address) (l : ℕ) : Darts x :=
  {d | ∃ z e, mosaicState x n l = some z ∧ (mosaicTrace x n)[l]? = some e ∧
    d ∈ range z.disk.dart ∧ d ∉ range e.after.disk.dart}

section caller
variable (hc : mosaicCaller x n = some c)
include hc

theorem step_data {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) :
    ∃ z, mosaicState x n l = some z ∧ IsPeelEvent x.2.1 z e ∧ Exact z.disk ∧
      P874.Split z e.child e.after.disk (exposedOperation x.2.1 z e) ∧
      mosaicState x n (l + 1) = some e.after := by
  obtain ⟨z, hz, hv⟩ := P874.request_event hc he
  have hx : Exact z.disk := by
    rw [P874.requestState_eq hc] at hz
    unfold P874.stateAt at hz
    split_ifs at hz with h0
    · cases hz; exact exact_mosaic hc
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hz
      rw [P874.requestTrace_eq hc] at he'
      exact (exact_after (exact_mosaic hc) (List.mem_of_getElem? he')).2
  exact ⟨z, hz, hv, hx, P874.event_split hx.good hv, P874.requestState_succ hc he⟩

theorem state_anti {i j : ℕ} (hij : i ≤ j) {y w} (hy : mosaicState x n i = some y)
    (hw : mosaicState x n j = some w) :
    Exact w.disk ∧ range w.disk.dart ⊆ range y.disk.dart := by
  induction j generalizing w with
  | zero =>
    obtain rfl : i = 0 := by omega
    cases hy.symm.trans hw
    rw [P874.requestState_zero hc] at hw
    cases hw
    exact ⟨exact_mosaic hc, subset_rfl⟩
  | succ j ih =>
    have hw' := hw
    rw [P874.requestState_eq hc] at hw'
    simp only [P874.stateAt, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hw'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hw'
    obtain ⟨z, hz, hv, hx, hs, -⟩ := step_data hc he
    refine ⟨(exact_event hx hv).2, ?_⟩
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact hs.after.trans (ih (by omega) hz).2
    · obtain rfl : i = j + 1 := by omega
      cases hy.symm.trans hw
      exact subset_rfl

theorem st_sub (l : ℕ) : St x n l ⊆ nameDarts x n := by
  rintro d ⟨z, hz, hd⟩
  have : d ∈ range c.disk.dart := (state_anti hc (Nat.zero_le l) (P874.requestState_zero hc) hz).2 hd
  simpa [nameDarts, hc] using this

omit hc in
theorem at_sub (l : ℕ) : At x n l ⊆ St x n l := fun _ ⟨z, _, hz, _, hd, _⟩ => ⟨z, hz, hd⟩

theorem at_st {l T : ℕ} (h : l < T) : Disjoint (At x n l) (St x n T) := by
  refine Set.disjoint_left.mpr ?_
  rintro d ⟨z, e, hz, he, hd, hn⟩ ⟨w, hw, hdw⟩
  obtain ⟨-, -, -, -, -, hs⟩ := step_data hc he
  exact hn ((state_anti hc (Nat.succ_le_of_lt h) hs hw).2 hdw)

theorem at_disj {l l' : ℕ} (h : l ≠ l') : Disjoint (At x n l) (At x n l') := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact (at_st hc h).mono_right (at_sub l')
  · exact ((at_st hc h).mono_right (at_sub l)).symm

theorem child_at {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) :
    range e.child.dart ⊆ At x n l := by
  obtain ⟨z, hz, -, -, hs, -⟩ := step_data hc he
  intro d hd
  exact ⟨z, e, hz, he, hs.child hd, fun h => Set.disjoint_left.mp hs.disj hd h⟩

/-- Whole flags inside of the exposed part of step `l`. -/
theorem exposed_at {l : ℕ} {e z} (he : (mosaicTrace x n)[l]? = some e)
    (hz : mosaicState x n l = some z) {t}
    (ht : ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈
      exposedOperation x.2.1 z e) :
    (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ At x n l \ range e.child.dart := by
  obtain ⟨z', hz', -, -, hs, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨h1, h2⟩ := hs.ring t ht
  exact ⟨⟨z, e, hz, he, h1, fun h => h2 (Or.inr h)⟩, fun h => h2 (Or.inl h)⟩

/-- The active slot of the first state is on the boundary of the caller, and no child has it. -/
theorem child_misses {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) :
    Misses x n (range e.child.dart) := by
  obtain ⟨e0, he0⟩ : ∃ e0, (mosaicTrace x n)[0]? = some e0 := by
    have := (List.getElem?_eq_some_iff.mp he).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨z0, hz0, hv0, -, hs0, h1⟩ := step_data hc he0
  rw [P874.requestState_zero hc] at hz0
  cases hz0
  refine ⟨c, hc, (P874.start x c).frame.active, P874.active_boundary hv0.1, fun d hd => ?_⟩
  refine hs0.slot d ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · cases he0.symm.trans he; exact Or.inl hd
  · obtain ⟨z, hz, -, -, hs, -⟩ := step_data hc he
    exact Or.inr ((state_anti hc hl h1 hz).2 (hs.child hd))
end caller

/-- The outer number of a letter is below the outer length. -/
theorem panel_bound {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e}
    {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs)
    (i : Fin (facePanel y z e).length) : (facePanel y z e).baseIndex i < (facePanel y z e).outer := by
  have key : ∀ r : RingPanel (ST1.representative y.1.1), r = facePanel y z e →
      ∀ i, r.baseIndex i < r.outer := by
    intro r hr
    rcases e with ⟨st, ins, C, E⟩
    dsimp only at hs
    subst hs
    by_cases hex : ∃ e, FacePanelIdentification y z s runs C E.disk e
    swap
    · simp only [facePanel, dif_neg hex] at hr
      subst hr
      exact fun i => i.elim0
    simp only [facePanel, dif_pos hex] at hr
    subst hr
    intro i
    have h1 := (List.take_sublist (i.val + 1) (runWord s runs)).count_le true
    rw [(P491.runWord_count s runs).1] at h1
    have h2 : 0 < runs.length := by
      by_contra h0
      obtain rfl : runs = [] := List.length_eq_zero_iff.mp (by omega)
      have := i.2
      simp [runWord] at this
    dsimp only
    split_ifs <;> omega
  exact key _ rfl i

/-- Centres of flags in two slices of one exposed ring: one letter is in both slices. -/
theorem slice_letter {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e}
    (hx : Exact z.disk) (hi0 : Function.Injective z.disk.dart) {lo hi lo' hi' : ℕ} {t : ST1.Flag (ST4.size k)}
    (h : ST1.flagInclusion (ST1.representative y.1.1).1.val t P874.centre ∈ (facePanel y z e).slice lo hi)
    (h' : ST1.flagInclusion (ST1.representative y.1.1).1.val t P874.centre ∈
      (facePanel y z e).slice lo' hi') : ∃ o, lo ≤ o ∧ o < hi ∧ lo' ≤ o ∧ o < hi' := by
  obtain ⟨t1, ⟨i, a1, a2, u, hu, htu⟩, q, hq⟩ := mem_iUnion₂.mp h
  obtain ⟨t2, ⟨i', a1', a2', u', hu', htu'⟩, q', hq'⟩ := mem_iUnion₂.mp h'
  obtain rfl := (P874.centre_flag hq.symm).2
  obtain rfl := (P874.centre_flag hq'.symm).2
  have key : ∀ r : RingPanel (ST1.representative y.1.1), r = facePanel y z e → ∀ i i' u u',
      r.flag i = some u → r.flag i' = some u' →
      triangleOf (ST1.representative y.1.1) u = triangleOf (ST1.representative y.1.1) u' →
      i = i' := by
    clear * - hx hi0
    intro r hr
    rcases e with ⟨st, ins, C, E⟩
    rcases st with ⟨s, j⟩ | ⟨s, runs⟩
    · simp only [facePanel] at hr
      subst hr
      exact fun i => i.elim0
    by_cases hex : ∃ e, FacePanelIdentification y z s runs C E.disk e
    swap
    · simp only [facePanel, dif_neg hex] at hr
      subst hr
      exact fun i => i.elim0
    simp only [facePanel, dif_pos hex] at hr
    subst hr
    intro i i' u u' hu hu' huu
    have h1 := P874.crossed_some hu
    have h2 := P874.crossed_some hu'
    obtain ⟨⟨-, hn, hcr, -⟩, -, -⟩ := hex.choose_spec
    have htt : u' = u ∨ u' = seam _ u := triangle_pair huu
    rcases htt with rfl | rfl
    · have := hex.choose.injective (hi0 (h1.trans h2.symm))
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact this.1
    · have hcx := (hcr (.inr (i, (runWord s runs)[i]))).1 trivial
      have h3 := hx.2.2 _ hcx
      have h4 : faceNext C.filling.2 E.disk.filling.2 (runWord s runs)
          (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := if_pos rfl
      rw [← hn, h4, h1] at h3
      obtain ⟨v, hv⟩ := (hx.2.1 _).1 ((hcr (.inr (i, !(runWord s runs)[i]))).1 trivial)
      rw [hv] at h3
      rw [P874.next_flag h3.symm] at hv
      have := hex.choose.injective (hi0 (hv.trans h2.symm))
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact this.1
  obtain rfl := key _ rfl i i' u u' hu hu' (htu.symm.trans htu')
  exact ⟨_, a1, a2, a1', a2'⟩

end CriticalFK.P872
