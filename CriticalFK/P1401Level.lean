import CriticalFK.P1401Read

/-! P1401: one base and one target label at several scales. The child which is reached at a larger
scale lies outside the blocks of all smaller scales; hence the past of its run determines the
records of the smaller scales completely, and its own record up to the marks in the window. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1401
open I01 F14 S19 P577

variable {d : ℕ} (e : PassageCase) (a : Fin d) (t : Fin d → ℤ) (r P : ℝ) (g : ℕ)

def view (x : HelperSample) : PassageView := actualView e r a (x,t)
def record (x : HelperSample) : PassageRecord := passageRecord e r P (view e a t r x)
/-- The buffers and the regular set hold. -/
def Mask (x : HelperSample) : Prop :=
  S20.Buffered e.regime r P (buffersOf e r P g (view e a t r x)) e.hasHelper
    (decide (e.kind ≠ .none)) false ∧ RegularRecord e r P (record e a t r P x)

def reach (x : HelperSample) : ℕ := (view e a t r x).aperture.step
/-- The aperture lies beyond the outer cut of the protected half. -/
def Good (x : HelperSample) : Prop :=
  if e.half.forward = true then (view e a t r x).aperture.kind = .negative ∨
    (view e a t r x).aperture.kind = .survivor
  else (view e a t r x).aperture.kind = .positive

variable {e a t r P g} {x x' : HelperSample}

lemma kind_ne (hh : e.hasHelper = true) : e.kind ≠ .none := by
  intro h; simp [PassageCase.hasHelper, h] at hh

lemma view_aperture (hh : e.hasHelper = true) : (view e a t r x).aperture =
    x.trace.aperture (x.trace.label (t a).toNat e.half.coordinate) (!e.half.forward)
      (if e.half.forward then (t a).toNat + outerCut e r e.half.forward
        else (t a).toNat - outerCut e r e.half.forward) := by
  unfold view actualView
  dsimp only
  rw [ite_eq_right (kind_ne hh)]

lemma mask_good (hv : e.Valid d) (hh : e.hasHelper = true) (hm : Mask e a t r P g x) :
    Good e a t r x := by
  obtain ⟨⟨hf,-⟩,-⟩ := buffers_charge hv.1 hh hm.1
  have hk : e.kind = .positive ∨ e.kind = .negative := by
    simpa [PassageCase.hasHelper] using hh
  unfold Good
  rcases hk with hk | hk
  · rw [hv.2.2.2.2.1 (Or.inl hk)]
    rw [hk] at hf
    split_ifs at hf with h
    simpa using hf
  · rw [hv.2.2.2.2.2 hk]
    rw [hk] at hf
    split_ifs at hf with h
    · simp [h]
    · simp [hf]

/-- Position of the aperture in the two directions. -/
lemma future_spec (T : SegmentTrace) (H : ℤ) (u : ℕ)
    (h : (T.aperture H false u).kind = .negative ∨ (T.aperture H false u).kind = .survivor) :
    u ≤ (T.aperture H false u).step ∧ (T.aperture H false u).step ≤ T.steps.length ∧
    (∀ v, u < v → v ≤ (T.aperture H false u).step → T.Inside H v) ∧
    ((T.aperture H false u).step < T.steps.length → ¬ T.Inside H ((T.aperture H false u).step+1)) := by
  unfold SegmentTrace.aperture at h ⊢
  by_cases h0 : ¬ T.Inside H u ∨ T.steps.length < u
  · rw [ite_eq_left h0] at h; simp at h
  rw [ite_eq_right h0] at h ⊢
  have hu : u ≤ T.steps.length := by
    by_contra hc; exact h0 (Or.inr (by omega))
  simp only [Bool.false_eq_true, ite_false] at h ⊢
  by_cases hS : ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v).Nonempty
  · rw [dite_eq_left hS]
    have h1 := Finset.min'_mem _ hS
    set m := ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v).min' hS with hm
    obtain ⟨h2,h3⟩ := Finset.mem_filter.1 h1
    obtain ⟨h4,h5⟩ := Finset.mem_Ioc.1 h2
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun v hv hv' => ?_, fun _ => ?_⟩
    · dsimp only at hv'
      by_contra hc
      have hvS : v ∈ (Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_Ioc.2 ⟨hv,by omega⟩,hc⟩
      have := Finset.min'_le _ v hvS
      rw [← hm] at this
      omega
    · dsimp only
      rwa [show m - 1 + 1 = m by omega]
  · rw [dite_eq_right hS]
    refine ⟨hu, le_rfl, fun v hv hv' => ?_, fun h => absurd h (lt_irrefl _)⟩
    by_contra hc
    refine hS ⟨v,?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Ioc.2 ⟨hv,hv'⟩,hc⟩

lemma past_spec (T : SegmentTrace) (H : ℤ) (u : ℕ) (h : (T.aperture H true u).kind = .positive) :
    (T.aperture H true u).step < u ∧ u ≤ T.steps.length ∧
    ¬ T.Inside H (T.aperture H true u).step ∧
    ∀ v, (T.aperture H true u).step < v → v < u → T.Inside H v := by
  unfold SegmentTrace.aperture at h ⊢
  by_cases h0 : ¬ T.Inside H u ∨ T.steps.length < u
  · rw [ite_eq_left h0] at h; simp at h
  rw [ite_eq_right h0] at h ⊢
  have hu : u ≤ T.steps.length := by
    by_contra hc; exact h0 (Or.inr (by omega))
  simp only [ite_true] at h ⊢
  by_cases hS : ((Finset.range u).filter fun v => ¬ T.Inside H v).Nonempty
  · rw [dite_eq_left hS]
    have h1 := Finset.max'_mem _ hS
    set m := ((Finset.range u).filter fun v => ¬ T.Inside H v).max' hS with hm
    obtain ⟨h2,h3⟩ := Finset.mem_filter.1 h1
    refine ⟨Finset.mem_range.1 h2, hu, h3, fun v hv hv' => ?_⟩
    by_contra hc
    have hvS : v ∈ (Finset.range u).filter fun v => ¬ T.Inside H v := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.2 hv',hc⟩
    have := Finset.le_max' _ v hvS
    rw [← hm] at this
    dsimp only at hv
    omega
  · rw [dite_eq_right hS] at h; simp at h

/-- The child of a larger scale lies beyond the outer cut; the child of a smaller scale is the
same or a child whose filling is not the survivor. -/
theorem reach_order (hh : e.hasHelper = true) {r' : ℝ}
    (hc : outerCut e r' e.half.forward ≤ outerCut e r e.half.forward)
    (h : Good e a t r x) (h' : Good e a t r' x) :
    (reach e a t r' x = reach e a t r x ∨ reach e a t r' x < x.trace.steps.length) := by
  unfold Good at h h'
  unfold reach
  rw [view_aperture hh] at h h' ⊢
  rw [view_aperture hh]
  cases hf : e.half.forward with
  | true =>
    simp only [hf, ite_true, Bool.not_true] at h h' hc ⊢
    obtain ⟨h1,h2,h3,-⟩ := future_spec _ _ _ h
    obtain ⟨h4,h5,-,h7⟩ := future_spec _ _ _ h'
    rcases h5.lt_or_eq with h8 | h8
    · exact Or.inr h8
    · left
      -- the smaller scale reaches the survivor
      by_contra hne
      have h9 : (x.trace.aperture (x.trace.label (t a).toNat e.half.coordinate) false
          ((t a).toNat + outerCut e r true)).step < x.trace.steps.length := by omega
      obtain ⟨-,-,h6,-⟩ := future_spec _ _ _ h'
      exact (future_spec _ _ _ h).2.2.2 h9 (h6 _ (by omega) (by omega))
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false, Bool.not_false] at h h' hc ⊢
    obtain ⟨h1,h2,-⟩ := past_spec _ _ _ h'
    exact Or.inr (by omega)

/-- The retained blocks of a scale do not contain the child of a larger one. -/
theorem reach_outside (hh : e.hasHelper = true) {r' : ℝ}
    (hc : ∀ b, outerCut e r' b ≤ outerCut e r b) (h : Good e a t r x) {v : ℕ}
    (h1 : (t a).toNat - outerCut e r' false ≤ v) (h2 : v < (t a).toNat + outerCut e r' true) :
    v ≠ reach e a t r x := by
  have c1 := hc true
  have c2 := hc false
  unfold Good at h
  unfold reach
  rw [view_aperture hh] at h ⊢
  cases hf : e.half.forward with
  | true =>
    simp only [hf, ite_true, Bool.not_true] at h ⊢
    have := (future_spec _ _ _ h).1
    omega
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false, Bool.not_false] at h ⊢
    have := (past_spec _ _ _ h).1
    omega

lemma slice_same {u : ℕ} {T T' : SegmentTrace} (h : P1449.Outside u T T') (lo n : ℕ)
    (hu : ∀ v, lo ≤ v → v < lo + n → v ≠ u) :
    (T.steps.drop lo).take n = (T'.steps.drop lo).take n := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hi
  · rw [List.getElem?_drop, List.getElem?_drop]
    exact other_filling h (hu _ (by omega) (by omega))
  · rfl

/-- A mask forces the base to be farther from the start than the outer cut. -/
lemma mask_base (hv : e.Valid d) (hh : e.hasHelper = true) (hm : Mask e a t r P g x) :
    outerCut e r false ≤ (t a).toNat := by
  obtain ⟨hf,-⟩ := buffers_charge hv.1 hh hm.1
  have h := hm.1.2.2.2.2.2.2.2.1
  unfold buffersOf at h
  simp only [hf, not_true, ite_false, Nat.cast_zero, zero_add] at h
  unfold outerCut
  simp only [Bool.false_eq_true, ite_false]
  refine Nat.floor_le_of_le ?_
  have hb : (view e a t r x).base = (t a).toNat := rfl
  rw [hb] at h
  push_cast at h
  exact h.le

/-! ### Transfer of one record -/

/-- The trace outside child `u`, the earlier runs and the raw word of the present run agree. -/
theorem charge_make {i : Fin 2} {past : Bool} {k : ℕ} {ρ : ℝ}
    (hp : x.trace.perimeter = x'.trace.perimeter)
    (hw : x.trace.steps.map Prod.fst = x'.trace.steps.map Prod.fst) {q : Charge}
    (hq : chargeAt x t ρ a i past k = some q)
    (he : ∀ j < k, P587.earlier x t q.aperture.step j = P587.earlier x' t q.aperture.step j)
    (hr : (scheduledRun x t q.aperture.step k).map (fun r => prim r.trace.steps) =
      (scheduledRun x' t q.aperture.step k).map fun r => prim r.trace.steps) :
    ∃ q', chargeAt x' t ρ a i past k = some q' ∧ ChargeTwin q q' := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := P580.charge_data hq
  have hp' : x.main.1 = x'.main.1 :=
    (P574.main_perimeter _).symm.trans (hp.trans (P574.main_perimeter _))
  have hw' : x.main.word = x'.main.word :=
    (P587.steps_word x).symm.trans (hw.trans (P587.steps_word x'))
  obtain ⟨t1,t2,t3⟩ := P587.trace_eq hp' hw'
  have hs := P587.same_start (t := t) hp' hw' he
  have hP := P587.same_polygons (t := t) hp' hw' he
  rw [h6] at hs hr
  cases hr' : scheduledRun x' t q.aperture.step k with
  | none => simp [hr'] at hs
  | some r' =>
    rw [hr'] at hs hr
    have hk : P587.runKey q.run = P587.runKey r' := Option.some.inj hs
    have k1 : q.run.key = r'.key := congrArg Prod.fst hk
    have k2 : q.run.filling.1 = r'.filling.1 := congrArg (fun x => x.2.1) hk
    have k3 : q.run.slot = r'.slot := congrArg (fun x => x.2.2) hk
    have hA : P580.readAperture x' t ρ a i past = q.aperture := by
      rw [h1]; unfold P580.readAperture; rw [t1, t2]
    refine ⟨⟨q.aperture,q.slot,helperPolygons x' t q.aperture.step k,r',
      (runTape x' d q.aperture.step k).tail,q.position⟩, ?_, ?_⟩
    · unfold P580.readAperture at hA
      unfold chargeAt
      simp only [Option.bind_eq_bind]
      rw [hA, ite_eq_right h2, ← t3, ← t2, h3, Option.bind_some, hr', Option.bind_some, ← hP.place,
        ← h4, h5, Option.bind_some, ite_eq_left k1]
    · refine ⟨rfl,rfl,by rw [h4]; exact hP,k1,k2,k3,rfl,?_,Option.some.inj hr⟩
      have p1 := (P587.segment_facts (P574.run_some h6).2).1
      have p2 := (P587.segment_facts (P574.run_some hr').2).1
      rw [p1, p2, k2]

theorem mask_transfer (hv : e.Valid d) (hh : e.hasHelper = true) {u : ℕ}
    (ho : P1449.Outside u x.trace x'.trace)
    (hu : ∀ v, (t a).toNat - outerCut e r false ≤ v → v < (t a).toNat + outerCut e r true → v ≠ u)
    (he : ∀ j < e.prescription, P587.earlier x t (reach e a t r x) j =
      P587.earlier x' t (reach e a t r x) j)
    (hr : (scheduledRun x t (reach e a t r x) e.prescription).map (fun r => prim r.trace.steps) =
      (scheduledRun x' t (reach e a t r x) e.prescription).map fun r => prim r.trace.steps)
    (hm : Mask e a t r P g x) :
    Mask e a t r P g x' ∧ helperWords (record e a t r P x) = helperWords (record e a t r P x') ∧
      ((scheduledRun x t (reach e a t r x) e.prescription).map (fun ρ =>
          (ρ.trace.steps.drop (helperInner e r)).take (helperOuterCut e r - helperInner e r)) =
        (scheduledRun x' t (reach e a t r x) e.prescription).map (fun ρ =>
          (ρ.trace.steps.drop (helperInner e r)).take (helperOuterCut e r - helperInner e r)) →
        record e a t r P x = record e a t r P x') := by
  obtain ⟨-,q,hq⟩ := buffers_charge hv.1 hh hm.1
  have hlong := run_long hv.1 hh hq hm.1
  have hin : helperInner e r ≤ helperOuterCut e r := by
    unfold helperInner helperOuterCut
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hm.1.1.le)
    exact_mod_cast hv.1.2.2.2.1.le
  have hb0 := mask_base hv hh hm
  have hcq : chargeAt x t (outerCut e r e.half.forward) a e.half.coordinate (!e.half.forward)
      e.prescription = some q := hq
  have hap : q.aperture = (view e a t r x).aperture := by
    rw [(P580.charge_data hcq).1, view_aperture hh]
    unfold P580.readAperture
    rw [Nat.ceil_natCast]
    cases e.half.forward <;> simp
  have hstep : q.aperture.step = reach e a t r x := by rw [hap]; rfl
  obtain ⟨q',hq',htw⟩ := charge_make ho.1 ho.2.1 hcq (by rw [hstep]; exact he)
    (by rw [hstep]; exact hr)
  have hvt : ViewTwin (view e a t r x) (view e a t r x') q q' := by
    refine ⟨ho.1,ho.2.1,rfl,?_,?_,hq,hq',htw⟩
    · rw [view_aperture hh, view_aperture hh, P574.aperture_congr ho.1 ho.2.1,
        (P574.label_congr ho.1 ho.2.1).2.2]
    · exact same_child (z := x'.main) ho _
  have hbl : BlocksSame e r (view e a t r x) (view e a t r x') := by
    have hbase : (view e a t r x).base = (t a).toNat := rfl
    unfold BlocksSame
    rw [hbase]
    exact ⟨slice_same ho _ _ fun v h1 h2 => hu v h1 (by omega),
      slice_same ho _ _ fun v h1 h2 => hu v (by omega) (by omega)⟩
  have hrec := record_twin (P := P) hh hvt hbl (hin.trans hlong)
  have hbuf := buffers_twin (P := P) hvt g (hin.trans hlong)
  refine ⟨⟨by rw [← hbuf]; exact hm.1,regular_words hrec.1 hm.2⟩,hrec.1,fun hw => hrec.2 ?_⟩
  have s1 := (P580.charge_data hcq).2.2.2.2.2
  have s2 := (P580.charge_data hq').2.2.2.2.2
  rw [hstep] at s1
  rw [← htw.aperture, hstep] at s2
  rw [s1, s2] at hw
  exact Option.some.inj hw

end CriticalFK.P1401
