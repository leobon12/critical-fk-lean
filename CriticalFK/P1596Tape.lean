import CriticalFK.P1596Callers

/-! P1596: the code of a chart does not read the private seeds of its retained disks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1596
open I01 P1302 P1404 P873 P872 P865
open P564 (Tape tapeAt)

section
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w v : Tape M} {P : ℝ} {m : MosaicMarks}
  {c : FiniteChartCode} (A : Alive (tapeAt M t w) P (reqs c) m) (H : Hidden (tapeAt M t w) P (reqs c) m v.2)
include A H

theorem step_same {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    childStep (setTape (tapeAt M t w) v.2) b = childStep (tapeAt M t w) b := by
  obtain ⟨l, i, r, h3, hN⟩ := entered_need A hb h1 h2
  obtain ⟨s, hs⟩ := child_of h1 h2
  rw [h3]
  rw [hs, child_step] at h3 ⊢
  obtain ⟨q, hq, h3⟩ := Option.bind_eq_some_iff.1 h3
  refine Option.bind_eq_some_iff.2 ⟨q, hq, ?_⟩
  split_ifs at h3 ⊢ with h
  exact index_need A H hN h3

theorem entered_same (a : S12.Address) :
    entered c (setTape (tapeAt M t w) v.2) a = entered c (tapeAt M t w) a := by
  unfold entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h
  · exact step_same A H hb h.1 h.2.1
  · rfl

theorem stop_same (a : S12.Address) :
    stopStep c (setTape (tapeAt M t w) v.2) P m a = stopStep c (tapeAt M t w) P m a := by
  have key : ∀ x : PalmSample, stopStep c x P m a =
      (((((finiteMosaicPieces x P c.key.requests m).map fun p : MosaicPiece x => (p.request.address, p.last)).filter
        fun q : S12.Address × ℕ => q.1 = a).map fun q : S12.Address × ℕ => q.2) ++ (entered c x a).map (· + 1)).foldr max 0 := by
    intro x
    unfold stopStep
    rw [List.filter_map, List.map_map]
    rfl
  rw [key, key, entered_same A H]
  have := P659.forall₂_map_eq (all_soft A H) (fun p : MosaicPiece (tapeAt M t w) => (p.request.address, p.last))
    (fun p : MosaicPiece (tapeAt M t (w.1, v.2)) => (p.request.address, p.last)) fun p p' h => by rw [h.request, h.last]
  rw [this]
  rfl

end

theorem target_same {x : PalmSample} {u : Seeds} {d : FanCaller (ST1.representative x.2.1.1.1)}
    (h : d.targetAt (setTape x u).2.1 = d.targetAt x.2.1) :
    targetIndex (setTape x u).2.1 d = targetIndex x.2.1 d := by
  change firstTarget d (d.targetAt (setTape x u).2.1) = firstTarget d (d.targetAt x.2.1)
  rw [h]

/-- A code reads the first L steps, the caller, and its target only if this is asked. -/
theorem code_congr {x : PalmSample} {u : Seeds} {d : FanCaller (ST1.representative x.2.1.1.1)} {L : ℕ}
    (E : List ℕ) (src tgt : Bool) (h : d.targetAt (setTape x u).2.1 = d.targetAt x.2.1)
    (ht : (callerTrace (setTape x u).2.1 d).take L = (callerTrace x.2.1 d).take L) :
    codeOf (setTape x u).2.1 d L E src tgt = codeOf x.2.1 d L E src tgt := by
  have h1 := target_same h
  unfold codeOf
  dsimp only
  rw [h1, h]
  exact congrArg (fun tr : List (PeelEvent (ST1.representative x.2.1.1.1)) => (⟨d.disk.filling.1,
    if src = true ∧ d.fresh = true then some d.sourceIndex else none,
    if tgt = true then (targetIndex x.2.1 d).map fun j =>
      (d.originalRim.length, j, ((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0) else none,
    tr.zipIdx.map fun q => (q.1.step, if q.2 ∈ E then ⟨0,S03.pointDisk⟩ else q.1.child.filling),
    (tr.getLast?.map (·.after.pointedDisk.filling)).getD d.disk.filling, E⟩ : CallerCode)) ht

theorem code_zero {k k' : ℕ} {x : FiniteSample k} {y : FiniteSample k'} {d : FanCaller (ST1.representative x.1.1)}
    {d' : FanCaller (ST1.representative y.1.1)} (h : d'.disk.filling = d.disk.filling) (E : List ℕ) :
    codeOf y d' 0 E false false = codeOf x d 0 E false false := by
  simp [codeOf, h]

section
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w v : Tape M} {P : ℝ} {m : MosaicMarks}
  {c : FiniteChartCode}

theorem chartCode_same (hG : Good c P (tapeAt M t w) m) (H : Hidden (tapeAt M t w) P (reqs c) m v.2) :
    chartCode c (setTape (tapeAt M t w) v.2) P m = chartCode c (tapeAt M t w) P m := by
  have A := alive_of hG
  refine Prod.ext rfl (List.map_congr_left fun a ha => ?_)
  rw [stop_same A H, entered_same A H]
  set L := stopStep c (tapeAt M t w) P m a with hL
  set E := entered c (tapeAt M t w) a
  by_cases hN : ∃ l i r, Needs (tapeAt M t w) P (reqs c) m a l i r
  · obtain ⟨l, i, r, hN⟩ := hN
    obtain ⟨d, hd⟩ := hN.caller A
    have hd' := (caller_agree A H a hN).trans hd
    rw [hd, hd']
    refine congrArg some (code_congr E _ _ (target_agree A H hN hd).1 ?_)
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0]; rfl
    · obtain ⟨i', r', hN'⟩ := stop_need A (hL ▸ h0)
      have := trace_need A H hN'
      rw [← hL, Nat.sub_add_cancel h0] at this
      have e1 : mosaicTrace (setTape (tapeAt M t w) v.2) a = callerTrace (setTape (tapeAt M t w) v.2).2.1 d := by
        rw [mosaicTrace, hd']; rfl
      have e2 : mosaicTrace (tapeAt M t w) a = callerTrace (tapeAt M t w).2.1 d := by
        rw [mosaicTrace, hd]; rfl
      rw [e1, e2] at this
      exact this
  · have h0 : L = 0 := by
      by_contra h
      obtain ⟨i', r', hN'⟩ := stop_need A (hL ▸ Nat.pos_of_ne_zero h)
      exact hN ⟨_, _, _, hN'⟩
    have hs : ¬ (a, 0) ∈ c.key.marks := by
      intro h
      have hk : c.key.marks = chartMarkKeys (tapeAt M t w) c.key.requests :=
        (congrArg (fun c : FiniteChartCode => c.key.marks) hG.1.2).symm
      rw [hk] at h
      obtain ⟨b, l, i, r, hb, he⟩ := marks_needs A h
      obtain ⟨l', hb'⟩ := birth_needs A hG.1.1.2.2.2.2.2.2.2.2.2 hb
      dsimp only at he
      exact hN ⟨l', i, r, he ▸ hb'⟩
    have ht : ¬ readsTarget c a := by
      rintro ⟨r, hr, rfl, h1, h2⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
      obtain ⟨l, j, r', h3⟩ := mark_needs A hi (by rintro ⟨s, v, rfl⟩; exact h2 _ _ rfl)
        (by rintro b rfl; exact h1 rfl)
      exact hN ⟨l, j, r', h3⟩
    obtain ⟨i, r, hi, hr⟩ := caller_req ha
    obtain ⟨d, d', h1, h2, T⟩ := prefix_twin A H hi a.length
    rw [hr] at h1 h2
    rw [h1, h2, h0]
    simp only [hs, ht, decide_false, Option.map_some]
    exact congrArg some (code_zero (by rw [T.disk]) E)

/-- A map which is in `ShadowAt` for some new seeds has the chart itself. -/
theorem shadow_real (c : FiniteChartCode) {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c}
    {l : P1118.DiskLists c} {s : List (ℕ × ℕ)} {o : ChartOutcome} {x : PalmSample} (hx : x ∈ ShadowAt c K P m k l s o)
    (hb : x.2.2.2 = false) : Good c P x m ∧ P1118.listsOf c x P m = l ∧ chartCode c x P m = o ∧
      InBounds c K P (setTape x hx.choose) m := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := hx.choose_spec
  generalize hx.choose = u at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  obtain ⟨k, ⟨⟨M, a⟩, w⟩, t⟩ := x
  have hG : Good c P (tapeAt M t (a, u)) m := ⟨h1, h3.2.2.2.2.2.2, hb⟩
  have hu : ∀ s ∉ range (P1118.listIndex c (P1118.listsOf c (tapeAt M t (a, u)) P m)),
      w s = P562.palmTape (tapeAt M t (a, u)) s := by
    intro q hq
    have h5' : P1118.listsOf c (tapeAt M t (a, u)) P m = l := h5
    rw [h5'] at hq
    exact (h8 q hq).symm
  have S := stable_at c (M := M) (t := t) (w := (a, u)) (v := (a, w)) hG hu
  have C := chartCode_same (v := (a, w)) hG (hidden_of hG hu)
  exact ⟨S.1, S.2.2.trans h5, C.trans h7, h3⟩

end
end CriticalFK.P1596
