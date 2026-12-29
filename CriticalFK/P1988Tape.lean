import CriticalFK.P1988Slots
import CriticalFK.P1982Lists
import CriticalFK.P1982Same
import CriticalFK.P1982Iface

/-! P1988: the new tape. The readers keep their entries, all other old numbers become the slot 0 of the rim, and the entries of the chosen
disks which are kept whole are written behind them. (`P1893.Relist` asks for an entry for EVERY such disk; there may be none if the disk
has no allowed slot, so the tape is built here directly.) -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P1893 P1920 P1982 P564
open H22 (TakenBy)
open P1302 (callers childStep readsTarget setTape targetIndex)
open P1751 (rimLen)
open P965 (IsCut)

/-- Lists with an entry for each reader, the old one. -/
def Fit (c : FiniteChartCode) (x : PalmSample) (G : S12.Address → Option (ℕ × List ℕ)) : Prop :=
  ∀ b ∈ callers c, poolBirth x b = b → ∃ l, G b = some (rimLen x b, l) ∧ (∀ v ∈ l, v < rimLen x b) ∧
    ∀ r, readsTarget c r → poolBirth x r = b → ∃ i, TakenBy x b r l i ∧ targetPoolIndex x r = some i ∧
      ∀ v, l[i]? = some v → ∀ d, mosaicCaller x r = some d → d.originalRim[v]? = d.target x.2.1

section fit
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {G : S12.Address → Option (ℕ × List ℕ)}
variable (W : H22.Whole c P m x) (L : Fit c x G)
include W L

theorem fit_get {a : S12.Address} (ha : a ∈ callers c) : ∃ l, G (poolBirth x a) = some (rimLen x (poolBirth x a), l) ∧
    (∀ v ∈ l, v < rimLen x (poolBirth x a)) ∧ (readsTarget c a → ∃ i, TakenBy x (poolBirth x a) a l i ∧ targetPoolIndex x a = some i ∧
      ∀ v, l[i]? = some v → ∀ d, mosaicCaller x a = some d → d.originalRim[v]? = d.target x.2.1) := by
  obtain ⟨d, hd⟩ := caller_some W ha
  obtain ⟨h1, D, e, h2, -⟩ := P1598.birth_data W.1 ha hd
  obtain ⟨l, g1, g2, g3⟩ := L _ h1 ((birth_iff W h1).1 (freshAt_eq h2))
  exact ⟨l, g1, g2, fun hr => g3 a hr rfl⟩

theorem fit_retape : Retape c P m x (newTape c x G) := by
  refine ⟨W, fun q hq => ite_eq_right hq, fun a hr d hd => ?_⟩
  have ha := reads_mem hr
  obtain ⟨l, h1, h2, h3⟩ := fit_get W L ha
  obtain ⟨i, h4, h5, h6⟩ := h3 hr
  obtain ⟨k1, v, k2, k3⟩ := first_new W ha hd h1 h2 h4
  exact ⟨k1.trans ((P1598.index_eq hd).trans h5).symm, k3.trans (h6 v k2 d hd)⟩

omit W in
theorem fit_inside (h : ∀ q, 0 < x.2.1.2 q ∧ x.2.1.2 q < 1) (q : SeedKey) : 0 < newTape c x G q ∧ newTape c x G q < 1 := by
  unfold newTape
  split_ifs with hq
  · cases hv : (vals (listAt c x G q.2.1))[q.2.2]? with
    | none => exact h _
    | some r =>
      have hr := List.mem_of_getElem? hv
      unfold listAt at hr
      split_ifs at hr with hb
      · obtain ⟨g1, g2, -⟩ := hb.choose_spec
        obtain ⟨l, g3, g4, -⟩ := L _ g1 g2
        rw [g3] at hr
        obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hr
        exact mid_inside (g4 v hv')
      · simp [vals] at hr
  · exact h _

theorem fit_aimed (h : Aimed c x) : Aimed c (setTape x (newTape c x G)) := by
  intro a ha d hd hex
  have S := fit_retape W L
  have hd' : mosaicCaller x a = some d := (caller_eq S ha).symm.trans hd
  obtain ⟨l, h1, -, -⟩ := fit_get W L ha
  have h3 := h a ha d hd' hex
  rw [← P1598.index_eq hd'] at h3
  rw [← P1598.index_eq hd]
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h3
  have h4 : ∃ j, ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := by
    by_contra hno
    rw [show targetIndex x.2.1 d = none from dite_eq_right hno] at hj; cases hj
  obtain ⟨j, t, h5, h6⟩ := h4
  have h7 : ∃ j, ∃ t, d.targetAt (setTape x (newTape c x G)).2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active :=
    ⟨l.length + j, t, (at_late W ha hd' h1 j).trans h5, h6⟩
  exact Option.isSome_iff_exists.2 ⟨_, dite_eq_left h7⟩
end fit

theorem balanced_congr {c c' : FiniteChartCode} (hq : c.key = c'.key) {P : ℝ} {m : MosaicMarks} {x : PalmSample} (h : H22.Balanced c' P x m) :
    H22.Balanced c P x m := by
  cases c; cases c'; cases hq; exact h

section new
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w : Tape M} {c c' : FiniteChartCode} {P : ℝ} {m : MosaicMarks}
  (hq : c.key = c'.key) {u : Seeds} (S : Retape c' P m (tapeAt M t w) u)
include hq S

theorem new_stp (a : S12.Address) (t' : MosaicTime) (h : IsCut c.key.requests a t') :
    stp c P m (tapeAt M t (w.1, u)) a t' = stp c P m (tapeAt M t w) a t' := by
  rw [congrArg SlotChartKey.requests hq] at h
  have := time_eq S (cut_ok (c := c') h)
  rw [show mosaicRequests c'.key.requests = P1751.requests c from requests_congr hq.symm] at this
  exact this

theorem new_draft (hx : Draft c P m (tapeAt M t w)) (h7 : Aimed c (tapeAt M t (w.1, u))) (h8 : ∀ q, 0 < u q ∧ u q < 1) :
    Draft c P m (tapeAt M t (w.1, u)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hx
  have hr : c.key.requests = c'.key.requests := congrArg _ hq
  have hmk : chartMarkKeys (tapeAt M t (w.1, u)) c.key.requests = chartMarkKeys (tapeAt M t w) c.key.requests := by
    rw [hr]; exact marks_eq S
  refine ⟨by rw [hr]; exact admissible_new S, ?_, balanced_congr hq (balanced_new S), h4, h5, h6, h7, h8⟩
  unfold SlotChartKey.Valid at h2 ⊢
  exact h2.trans hmk.symm

theorem new_kind : SameKind c P m (tapeAt M t w) P m (tapeAt M t (w.1, u)) := by
  have hc : callers c = callers c' := callers_congr hq
  refine ⟨rfl, congrArg _ (layout_new S hq), fun a ha => birth_eq S (hc ▸ ha), fun a ha t' u' ht hu => ?_, fun b hb g1 g2 i hi => ?_⟩
  · rw [new_stp hq S a t' ht, new_stp hq S a u' hu]
  · have e1 : childStep (tapeAt M t (w.1, u)) b = childStep (tapeAt M t w) b := child_eq S (hc ▸ hb) g1 g2
    have e2 := designated_eq S b.dropLast i
    rw [show mosaicRequests c'.key.requests = P1751.requests c from requests_congr hq.symm] at e2
    rw [e1]
    exact Eq.congr_right e2

/-- A chart with another tape on which every reader finds its old target. -/
theorem retaped_of (hx : Draft c P m (tapeAt M t w)) (h7 : Aimed c (tapeAt M t (w.1, u))) (h8 : ∀ q, 0 < u q ∧ u q < 1) :
    Retaped c P m (tapeAt M t w) u := by
  have f1 := new_draft hq S hx h7 h8
  have f2 := new_kind hq S
  have f3 : ∀ a ∈ callers c, mosaicCaller (tapeAt M t (w.1, u)) a = mosaicCaller (tapeAt M t w) a :=
    fun a ha => caller_eq S ((callers_congr hq).symm ▸ ha)
  have f4 : ∀ a, readsTarget c a → mosaicTrace (tapeAt M t (w.1, u)) a = mosaicTrace (tapeAt M t w) a ∧
    ∀ i, mosaicState (tapeAt M t (w.1, u)) a i = mosaicState (tapeAt M t w) a i :=
    fun a h => ⟨trace_eq S ((reads_congr hq.symm a).2 h), state_eq S ((reads_congr hq.symm a).2 h)⟩
  exact ⟨f1, raw_same (same_new S hq), layout_new S hq, npart_new S hq, fun n => npMass_new S hq n, spots_new S hq, f2, f3, f4⟩
end new

end CriticalFK.P1988
