import CriticalFK.P2154Born
import CriticalFK.P1984Fill
import CriticalFK.P1984Place

/-! P2154. The callers of a chart with one filling exchanged: steps `itemAt`, rests `restAt`. They are an exchange in the sense of `P1984.Swap`, `Keep`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen Site)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

/-- A caller which is kept whole makes no step. -/
theorem kept_stop (W : Good c P m x) (h : Kept c x b) : stopStep c x P m b = 0 := by
  by_contra h'
  exact h.2.2.1 (P2119.step_reads W (Nat.pos_of_ne_zero h'))

/-- The kept child which leaves at the step t is unique, and its disk is the child disk of the step. -/
theorem kept_child (W : Good c P m x) (hb : b ∈ callers c) (hk : Kept c x b) {t : ℕ} (ht : childStep x b = some t) {e}
    (he : (mosaicTrace x b.dropLast)[t]? = some e) : ∃ d, mosaicCaller x b = some d ∧ d.disk = e.child := by
  obtain ⟨l, d, e', q1, q2, q3, q4, q5, q6⟩ := kid_at W hb hk.1 hk.2.1
  cases ht.symm.trans q1
  cases he.symm.trans q5
  exact ⟨_, q6, detached_disk _ _ _⟩

theorem choose_child (W : Good c P m x) (hb : b ∈ callers c) (hk : Kept c x b) {t : ℕ} (ht : childStep x b = some t)
    (h : ∃ b' ∈ callers c, Kept c x b' ∧ b'.dropLast = b.dropLast ∧ childStep x b' = some t) : h.choose = b := by
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
  exact (whole_half W).inj _ h1 _ hb h2.1 h2.2.1 hk.1 hk.2.1 h3 (h4.trans ht.symm)

/-- The filling G may stand at the place s: the rest of a caller, or a disk cut off at a seen step which is not entered. -/
structure Fit (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (s : Site) (G : Filling) : Prop where
  mem : s.1 ∈ callers c
  rest : s.2 = none → G.1 = (restOf c x P m s.1).1
  step : ∀ t, s.2 = some t → t < stopStep c x P m s.1 ∧ t ∉ entered c x s.1 ∧ ∀ e, (mosaicTrace x s.1)[t]? = some e → G.1 = e.step.child

/-- The last disks. -/
def restAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (s : Site) (G : Filling) (a : S12.Address) : Filling :=
  if s = (a, none) then G else restOf c x P m a

/-- The steps with the disks cut off; a disk which is itself a caller and kept whole is the rest of this caller. -/
def itemAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (s : Site) (G : Filling) (a : S12.Address) (t : ℕ) : Item :=
  ((itemOld x a t).1, if h : ∃ b ∈ callers c, Kept c x b ∧ b.dropLast = a ∧ childStep x b = some t then restAt c P m x s G h.choose
    else if s = (a, some t) then G else (itemOld x a t).2)

section
variable (W : Good c P m x) {s : Site} {G : Filling} (F : Fit c P m x s G)

theorem item_step {t : ℕ} {e} (he : (mosaicTrace x a)[t]? = some e) : (itemAt c P m x s G a t).1 = e.step := by
  change (itemOld x a t).1 = _
  rw [old_eq he]; rfl

include W F

theorem rest_perim (ha : a ∈ callers c) : (restAt c P m x s G a).1 = P1598.perim x a (stopStep c x P m a) := by
  have h : (restOf c x P m a).1 = P1598.perim x a (stopStep c x P m a) := by
    obtain ⟨d, hd⟩ := caller W ha
    unfold P1598.restOf
    rw [hd, Option.map_some, Option.getD_some, P1598.rest_size hd, min_eq_left (stop_le W ha)]
  unfold restAt
  split_ifs with h1
  · have := F.rest (by rw [h1])
    rw [this, h1]; exact h
  · exact h

theorem item_size {t : ℕ} {e} (he : (mosaicTrace x a)[t]? = some e) : (itemAt c P m x s G a t).2.1 = e.step.child := by
  unfold itemAt
  dsimp only
  split_ifs with h h1
  · obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
    generalize h.choose = b at h1 h2 h3 h4
    subst h3
    obtain ⟨d, hd, hd'⟩ := kept_child W h1 h2 h4 he
    rw [rest_perim W F h1, kept_stop W h2, P1598.perim_eq (P874.requestState_zero hd), (good_at he).1]
    exact congrArg (fun D => D.filling.1) hd'
  · subst h1
    exact (F.step t rfl).2.2 e he
  · rw [old_eq he]; exact (good_at he).1.symm

theorem swap_at : Swap c P m x (P1302.centralRuns x) (itemAt c P m x s G) (restAt c P m x s G) := by
  refine ⟨P1598.central_length x, ?_, fun a ha t ht e he => ?_, fun a ha => ⟨fun d hd h0 => ?_, fun z h0 hz => ?_⟩, ?_⟩
  · obtain ⟨pair, hp⟩ := P1597.cut_exists (adm W)
    exact P1598.central_sum W.1 hp
  · rw [item_step he]
    exact ⟨alike_self _, fun _ => rfl, item_size W F he⟩
  · rw [rest_perim W F ha, h0, P1598.perim_eq (P874.requestState_zero hd)]; rfl
  · rw [rest_perim W F ha, P1598.perim_eq hz]
    obtain ⟨d, hd⟩ := caller W ha
    have he : (mosaicTrace x a)[stopStep c x P m a - 1]? = some _ := List.getElem?_eq_getElem (by have := stop_le W ha; omega)
    obtain ⟨_, _, hv, _, _, h1⟩ := step_data hd he
    rw [Nat.sub_add_cancel h0, hz] at h1
    cases h1
    exact P656.valid_perimeter hv.2.1
  · intro b hb h1 h2 f κ r hn hκ t ht e he
    rw [item_step he]

omit W F in
theorem keep_at : Keep c P m x (P1302.centralRuns x) (itemAt c P m x s G) := by
  refine ⟨fun a ha ε hε f t ht e he => by rw [item_step he], fun i r hi hr e s runs runs' he hs hs' => ?_, fun i t u hi => ⟨rfl, rfl⟩⟩
  rw [item_step he, hs] at hs'
  cases hs'
  exact ⟨rfl, rfl⟩

end

end CriticalFK.P2154
