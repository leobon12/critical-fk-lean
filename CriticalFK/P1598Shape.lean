import CriticalFK.P1596Callers
import CriticalFK.P1598Share

/-! P1598: the steps of a caller: in a sweep, a designated jump, entered, or forgotten. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

/-- A chart in the tube of which nothing is forgotten. -/
structure Good (c : FiniteChartCode) (K P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  real : c.Realized x P m
  proper : Proper c x P m
  tube : InBounds c K P x m
  filled : Filled c x P m

variable {c : FiniteChartCode} {x : PalmSample} {K P : ℝ} {m : MosaicMarks}

namespace Good
variable (G : Good c K P m x)
include G

theorem alive : P1404.Alive x P (rq c) m where
  toAdm := P865.adm_of G.real.1
  live := fun i r hi hr => G.tube.2.2.2.2.2.2 _ (pc_mem hi) (by rw [pc_request]; exact hr)

theorem adm : P865.Adm x P (rq c) m := G.alive.toAdm

theorem caller {a : S12.Address} (h : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := P1596.caller_some G.alive h

theorem last_le {i r} (hi : (rq c)[i]? = some r) (hr : ∀ t u, r ≠ .central t u) :
    (pc c x P m i r).last ≤ (mosaicTrace x r.address).length := by
  by_cases hf : ∃ a, r = .fresh a
  · obtain ⟨a, rfl⟩ := hf; exact Nat.zero_le _
  · exact P1404.last_le G.adm hi ⟨by rintro ⟨t, u, h⟩; exact hr t u h, fun a h => hf ⟨a, h⟩⟩

theorem entered_get {a : S12.Address} {t : ℕ} (h : t ∈ entered c x a) : ∃ e, (mosaicTrace x a)[t]? = some e := by
  obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩ := P1596.mem_entered.1 h
  obtain ⟨d, hd⟩ := G.caller hb
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  obtain ⟨c', l, e, -, h4, h5, -⟩ := P1596.child_exists (n := b.dropLast) (s := s) (by rw [← hs]; exact hd)
  rw [← hs, h3] at h4
  cases h4
  exact ⟨e, h5⟩

theorem stop_le (a : S12.Address) : stopStep c x P m a ≤ (mosaicTrace x a).length := by
  refine P1597.foldr_max_le fun k hk => ?_
  rcases List.mem_append.1 hk with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨hp, ha⟩ := List.mem_filter.1 hp
    rw [decide_eq_true_eq] at ha
    obtain ⟨i, r, hi, rfl, h2⟩ := mem_pc hp
    by_cases hc : ∃ t u, r = .central t u
    · obtain ⟨t, u, rfl⟩ := hc; exact Nat.zero_le _
    · have := G.last_le hi fun t u h => hc ⟨t, u, h⟩
      rw [← ha, h2]; exact this
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    obtain ⟨e, he⟩ := G.entered_get ht
    exact (List.getElem?_eq_some_iff.1 he).1

theorem seen_eq (a : S12.Address) : seenSteps c x P m a = stopStep c x P m a := min_eq_left (G.stop_le a)

end Good

/-- The step number t of the code of the caller a. -/
def stepAt (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) (t : ℕ) : Item :=
  (((mosaicTrace x a)[t]?).map (codeItem (entered c x a) t)).getD (.bridge .left 0, ⟨0,S03.pointDisk⟩)

theorem stepAt_eq {a : S12.Address} {t : ℕ} {e} (h : (mosaicTrace x a)[t]? = some e) :
    stepAt c x a t = codeItem (entered c x a) t e := by simp [stepAt, h]

/-- The step t of a lies in the sweep number i. -/
def InSweep (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) (t : ℕ)
    (i : Fin c.key.schema.sweeps) : Prop :=
  (sR c i).address = a ∧ (sw c x P m i).first ≤ t ∧ t < (sw c x P m i).last

def AtJump (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) (t : ℕ) : Prop :=
  ∃ i r, (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧ (pc c x P m i r).first = t

namespace Good
variable (G : Good c K P m x)
include G

theorem sweep_data (i : Fin c.key.schema.sweeps) : (sw c x P m i).first < (sw c x P m i).last ∧
    (sw c x P m i).last ≤ stopStep c x P m (sR c i).address ∧
    (sweepItems c x P m i).length = (sw c x P m i).last - (sw c x P m i).first ∧ (sR c i).address ∈ callers c := by
  have hs : (sw c x P m i).request.isSweep = true := by rw [sw_request]; exact (s_spec i).2.1
  have h := sweep_facts G.real.1 (sw_mem i) hs
  have h2 := last_le_stop (sw_mem (x := x) (P := P) (m := m) i)
  have h3 := address_caller (sw_mem (x := x) (P := P) (m := m) i)
  rw [sw_request] at h2 h3
  exact ⟨h.1, h2, by rw [actual_length i.isLt]; exact h.2.1, h3⟩

theorem sweep_item {a : S12.Address} {t : ℕ} {i : Fin c.key.schema.sweeps} (h : InSweep c x P m a t i) (ha : a ∈ callers c) :
    t ∉ entered c x a ∧ (sweepItems c x P m i)[t - (sw c x P m i).first]? = some (stepAt c x a t) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : (sw c x P m i).request.isSweep = true := by rw [sw_request]; exact (s_spec i).2.1
  have hne : t ∉ entered c x a := fun ht =>
    G.filled.2.2.2.2 a ha t ht _ (sw_mem i) (by rw [sw_request]; exact h1) hs ⟨h2, h3⟩
  refine ⟨hne, ?_⟩
  obtain ⟨-, j, b, u, v, h4, h5⟩ := P1118.sweep_piece (sw_get (x := x) (P := P) (m := m) i)
  have hb : b = a := by
    rw [sw_request] at h4; rw [← h1, h4]; rfl
  subst hb
  have h6 : (sw c x P m i).events = ((mosaicTrace x b).drop (sw c x P m i).first).take ((sw c x P m i).last - (sw c x P m i).first) := by
    rw [h5]; rfl
  have h7 : t < (mosaicTrace x b).length := lt_of_lt_of_le h3 ((G.sweep_data i).2.1.trans (h1 ▸ G.stop_le _))
  have h8 : sweepItems c x P m i = (sw c x P m i).events.map evItem := by
    simp only [sweepItems]; rw [sw_get]; rfl
  rw [h8, h6, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
    Nat.add_sub_cancel' h2, List.getElem?_eq_getElem h7, stepAt_eq (List.getElem?_eq_getElem h7)]
  simp [evItem, codeItem, hne]

theorem jump_data {i r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    ∃ e, (pc c x P m i r).events = [e] ∧ (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e ∧
      (pc c x P m i r).last = (pc c x P m i r).first + 1 ∧ (pc c x P m i r).last ≤ stopStep c x P m r.address ∧
      r.address ∈ callers c := by
  obtain ⟨e, h1, h2, h3, -⟩ := jump_facts G.real.1 (pc_mem hi) (by rw [pc_request]; exact hj)
  have h4 := last_le_stop (pc_mem (x := x) (P := P) (m := m) hi)
  have h5 := address_caller (pc_mem (x := x) (P := P) (m := m) hi)
  rw [pc_request] at h3 h4 h5
  exact ⟨e, h1, h3, h2, h4, h5⟩

/-- A step which is in no piece and is not entered. -/
theorem forgotten {a : S12.Address} {t : ℕ} (ha : a ∈ callers c) (ht : t < stopStep c x P m a) (h1 : ∀ i, ¬ InSweep c x P m a t i)
    (h2 : ¬ AtJump c x P m a t) (h3 : t ∉ entered c x a) : Bare (stepAt c x a t) := by
  have hl := lt_of_lt_of_le ht (G.stop_le a)
  obtain ⟨e, he⟩ : ∃ e, (mosaicTrace x a)[t]? = some e := ⟨_, List.getElem?_eq_getElem hl⟩
  have h := G.filled.1 a ha t e he ht (fun p hp hpa hk hin => ?_) h3
  · rw [stepAt_eq he]
    have e1 : codeItem (entered c x a) t e = (e.step, e.child.filling) := by simp [codeItem, h3]
    rw [e1]
    exact h
  · obtain ⟨i, r, hi, rfl, hr⟩ := mem_pc hp
    rw [hr] at hpa hk
    rcases hk with hk | hk
    · have hj : sweepRank (rq c) i < c.key.schema.sweeps := by
        have := P865.sweep_value (x := x) (P := P) (m := m) hi hk
        have h4 := List.getElem?_eq_some_iff.1 this
        rw [← sweep_number c x P m]
        exact h4.1
      refine h1 ⟨_, hj⟩ ?_
      have e1 := P865.sweep_value (x := x) (P := P) (m := m) hi hk
      have e2 := sw_get (x := x) (P := P) (m := m) ⟨_, hj⟩
      have e3 : sw c x P m ⟨_, hj⟩ = pc c x P m i r := Option.some.inj (e2.symm.trans e1)
      refine ⟨?_, by rw [e3]; exact hin⟩
      rw [← sw_request (x := x) (P := P) (m := m), e3, hr]; exact hpa
    · refine h2 ⟨i, r, hi, hk, hpa, ?_⟩
      obtain ⟨-, -, -, h4, -⟩ := G.jump_data hi hk
      omega

/-- No jump lies in a sweep, no two sweeps meet. -/
theorem sweep_unique {a : S12.Address} {t : ℕ} {i j : Fin c.key.schema.sweeps} (hi : InSweep c x P m a t i)
    (hj : InSweep c x P m a t j) : i = j := by
  by_contra hne
  have hij : sI c i ≠ sI c j := fun h => hne (Fin.ext ((s_spec i).2.2.1.symm.trans (h ▸ (s_spec j).2.2.1)))
  have := sweeps_apart (p := sw c x P m i) (q := sw c x P m j) (by rw [sw_request]; exact (s_spec i).2.1)
    (by rw [sw_request]; exact (s_spec j).2.1) (G.adm.separate _ _ _ _ (s_spec i).1 (s_spec j).1 hij)
    (by rw [sw_request, sw_request, hi.1, hj.1])
  obtain ⟨-, h1, h2⟩ := hi
  obtain ⟨-, h3, h4⟩ := hj
  omega

theorem sweep_jump {a : S12.Address} {t : ℕ} {i : Fin c.key.schema.sweeps} (hi : InSweep c x P m a t i) :
    ¬ AtJump c x P m a t := by
  rintro ⟨j, r, hj, hr, ha, ht⟩
  obtain ⟨e, -, -, hl, -⟩ := G.jump_data hj hr
  have hij : sI c i ≠ j := by
    rintro h
    have h1 := (s_spec i).1
    rw [h, hj] at h1
    have h2 := (s_spec i).2.1
    rw [← Option.some.inj h1] at h2
    cases r <;> simp [MosaicRequest.isJump, MosaicRequest.isSweep] at hr h2
  have h : (pc c x P m (sI c i) (sR c i)).Separate (pc c x P m j r) := G.adm.separate _ _ _ _ (s_spec i).1 hj hij
  obtain ⟨h1, h2, h3⟩ := hi
  have hs := (s_spec i).2.1
  unfold MosaicPiece.Separate at h
  rw [pc_request, pc_request] at h
  change (sw c x P m i).first ≤ t at h2
  unfold sw at h2 h3
  obtain ⟨r', hr'⟩ : ∃ r', r' = sR c i := ⟨_, rfl⟩
  rw [← hr'] at h h1 h2 h3 hs
  cases r' <;> simp [MosaicRequest.isSweep] at hs
  cases r <;> simp [MosaicRequest.isJump] at hr <;>
  · have := h (h1.trans ha.symm)
    simp only [MosaicRequest.isJump, Bool.false_eq_true, false_and, or_false] at this
    omega

end Good

end CriticalFK.P1598
