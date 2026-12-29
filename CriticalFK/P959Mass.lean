import CriticalFK.P959Fresh
import CriticalFK.P959Law
import CriticalFK.P800Readout

/-! P959: the physical trace and the exploration with fresh coins have the same atoms. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P959
open I01 S03 S08 S48 P490 P656 P659 F14

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

/-- Seeds with prescribed signs. -/
def seedsOf (σ : ℕ → Bool) : Seeds := fun q => if σ q.2.2 then 0 else 1

theorem loopSign_seedsOf (σ : ℕ → Bool) (i : ℕ) : loopSign (seedsOf σ) i = σ i := by
  unfold loopSign seedsOf
  cases σ i <;> norm_num

/-- Word and detached fillings of the physical trace. -/
def traceOut (y : ST1.Sample (ST4.size k)) (fuel : ℕ)
    (z : PeelState (ST1.representative y.1)) (u : Seeds) : List Step × List Filling :=
  ((peelTrace (y,u) fuel z).map (·.step),(peelTrace (y,u) fuel z).map (fun a => a.child.filling))

theorem traceOut_zero_step {fuel : ℕ} {z : PeelState (ST1.representative y.1)} {u : Seeds}
    (h : nextPeel (y,u) z = none) : traceOut y (fuel+1) z u = ([],[]) := by
  simp only [traceOut,peelTrace,h,List.map_nil]

theorem traceOut_succ {fuel : ℕ} {z : PeelState (ST1.representative y.1)} {u : Seeds} {a}
    (h : nextPeel (y,u) z = some a) : traceOut y (fuel+1) z u =
      (a.step :: (traceOut y fuel a.after u).1,a.child.filling :: (traceOut y fuel a.after u).2) := by
  simp only [traceOut,peelTrace,h,List.map_cons]

theorem traceOut_measurable (fuel : ℕ) (z : PeelState (ST1.representative y.1)) (q) :
    MeasurableSet {σ : ℕ → Bool | traceOut y fuel z (seedsOf σ) = q} := by
  have hm : Measurable (fun (σ : ℕ → Bool) (t : ST1.Flag (ST4.size k)) =>
      physicalDirection (y,seedsOf σ) t) := by
    refine measurable_pi_iff.2 fun t => ?_
    have he : (fun σ : ℕ → Bool => physicalDirection (y,seedsOf σ) t) =
        fun σ => σ (physicalLoopKey (ST1.representative y.1) t) :=
      funext fun σ => loopSign_seedsOf σ _
    rw [he]
    exact measurable_pi_apply _
  have h : Measurable (fun σ : ℕ → Bool => traceOut y fuel z (seedsOf σ)) := by
    have : Nonempty (List Step × List Filling) := ⟨([],[])⟩
    apply P800.measurable_fibres _ hm
    intro σ τ hh
    simp only [traceOut,P800.peelTrace_congr y (seedsOf σ) (seedsOf τ) (congrFun hh) fuel z]
  exact h (measurableSet_singleton q)

/-- A physical event is a step of the rooted exploration, with the physical sign as coin. -/
theorem event_step {u : Seeds} {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    {E : Filling} {r} (hr : Rooted z E r) {d : DiskDart z.disk.filling.2}
    (hd : sideNumber (z.disk.dart d) = z.frame.active)
    {a : PeelEvent (ST1.representative y.1)} (ha : IsPeelEvent (y,u) z a) :
    ∃ F rF, Rooted a.after F rF ∧ P480.FAttach E a.step a.child.filling F ∧
      lengthStep z.frame.lengths a.step = some a.after.frame.lengths ∧
      P480.Fits (sd (loopSign u (ringKey z d))) a.step := by
  obtain ⟨L⟩ := event_lift hr ha
  refine ⟨L.filling,L.rootMap,L.rooted,⟨_,_,rfl,rfl,L.attach⟩,ha.2.2.2.1,?_⟩
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hv,_,_,_,hm⟩ := ha
  cases step with
  | bridge => trivial
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face => exact face_side hz hv hd hm.2.2.1

theorem active_dart {z : PeelState (ST1.representative y.1)} {E : Filling} {r}
    (hr : Rooted z E r) : ∃ d, sideNumber (z.disk.dart d) = z.frame.active := by
  have hp : 0 < E.1 := by
    have hl := List.length_pos_of_mem (List.mem_of_getElem? hr.2)
    rwa [boundary_length] at hl
  obtain ⟨a,ha⟩ := P487.bd_exists E.2 hp 0
  have h1 := boundary_get_eq (atRoot z.disk E r) hp ha
  rw [hr.2] at h1
  exact ⟨r a,(Option.some.inj h1).symm⟩

/-- The two processes stop with the same probability. -/
theorem stop_mass {z : PeelState (ST1.representative y.1)} (hv : z.Valid) (hz : Located z.disk)
    {E : Filling} {r} (hr : Rooted z E r) :
    signLaw {σ | nextPeel (y,seedsOf σ) z = none} =
      signLaw {σ | P480.HaltS (sd (σ 0)) z.frame.lengths E} := by
  obtain ⟨d,hd⟩ := active_dart hr
  have he : {σ | nextPeel (y,seedsOf σ) z = none} =
      {σ : ℕ → Bool | σ (ringKey z d) ∈ {b | P480.HaltS (sd b) z.frame.lengths E}} := by
    ext σ
    constructor
    · intro h
      have hh := halt_side hv hz.toPlaced hr hd h
      rw [loopSign_seedsOf] at hh
      exact hh
    · intro h
      by_contra hn
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hn
      obtain ⟨F,rF,_,hA,hl,hf⟩ := event_step hz hr hd (nextPeel_some ha)
      rw [loopSign_seedsOf] at hf
      have hh := h a.step _ F hA hf
      rw [hl] at hh
      cases hh
  rw [he,sign_eval]
  exact (sign_eval 0 {b | P480.HaltS (sd b) z.frame.lengths E}).symm

/-- **The comparison.** Every value of word and detached fillings has the same probability
for the physical signs and for fresh coins. -/
theorem trace_mass (w : List Step) : ∀ (l : List Filling) (fuel : ℕ)
    (z : PeelState (ST1.representative y.1)) (E : Filling) (r), z.Valid → Located z.disk →
    Fintype.card (DiskDart z.disk.filling.2) < fuel → Rooted z E r →
    signLaw {σ | traceOut y fuel z (seedsOf σ) = (w,l)} =
      signLaw {σ | Out (fun j => sd (σ j)) E z.frame.lengths w l} := by
  induction w with
  | nil =>
    intro l fuel z E r hv hz hf hr
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+1 := ⟨fuel-1,by omega⟩
    have hp : E.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hv)
    have hL : {σ | traceOut y (n+1) z (seedsOf σ) = ([],l)} =
        {σ | l = [] ∧ nextPeel (y,seedsOf σ) z = none} := by
      ext σ
      simp only [mem_ofPred_eq]
      cases hn : nextPeel (y,seedsOf σ) z with
      | none => rw [traceOut_zero_step hn]; simp [eq_comm]
      | some a => rw [traceOut_succ hn]; simp
    have hR : {σ : ℕ → Bool | Out (fun j => sd (σ j)) E z.frame.lengths [] l} =
        {σ | l = [] ∧ P480.HaltS (sd (σ 0)) z.frame.lengths E} := by
      ext σ
      simp only [mem_ofPred_eq,out_nil,hp,true_and]
    rw [hL,hR]
    by_cases hl : l = []
    · simpa only [hl,true_and] using stop_mass hv hz hr
    · simp only [hl,false_and]
  | cons a w ih =>
    intro l fuel z E r hv hz hf hr
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+1 := ⟨fuel-1,by omega⟩
    have hp : E.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hv)
    obtain ⟨d,hd⟩ := active_dart hr
    -- a value of the trace comes from its first event
    have hfirst : ∀ σ C l', traceOut y (n+1) z (seedsOf σ) = (a :: w,C :: l') →
        ∃ ev, nextPeel (y,seedsOf σ) z = some ev ∧ ev.step = a ∧ ev.child.filling = C ∧
          traceOut y n ev.after (seedsOf σ) = (w,l') := by
      intro σ C l' h
      cases hn : nextPeel (y,seedsOf σ) z with
      | none => rw [traceOut_zero_step hn] at h; simp at h
      | some ev =>
        rw [traceOut_succ hn] at h
        obtain ⟨h1,h2⟩ := Prod.mk.inj h
        obtain ⟨h3,h4⟩ := List.cons.inj h1
        obtain ⟨h5,h6⟩ := List.cons.inj h2
        exact ⟨ev,rfl,h3,h5,Prod.ext h4 h6⟩
    cases l with
    | nil =>
      have hL : {σ | traceOut y (n+1) z (seedsOf σ) = (a :: w,[])} = ∅ := by
        ext σ
        simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
        intro h
        cases hn : nextPeel (y,seedsOf σ) z with
        | none => rw [traceOut_zero_step hn] at h; simp at h
        | some ev => rw [traceOut_succ hn] at h; simp at h
      have hR : {σ : ℕ → Bool | Out (fun j => sd (σ j)) E z.frame.lengths (a :: w) []} = ∅ := by
        ext σ
        simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
        exact out_cons_nil
      rw [hL,hR]
    | cons C l =>
      by_cases good : ∃ (v : Bool) (F : Filling) (c : SideLengths),
          lengthStep z.frame.lengths a = some c ∧ P480.FAttach E a C F ∧ P480.Fits (sd v) a
      swap
      · have hL : {σ | traceOut y (n+1) z (seedsOf σ) = (a :: w,C :: l)} = ∅ := by
          ext σ
          simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
          intro h
          obtain ⟨ev,hn,rfl,rfl,_⟩ := hfirst σ C l h
          obtain ⟨F,_,_,hA,hl,hf⟩ := event_step hz hr hd (nextPeel_some hn)
          exact good ⟨_,F,_,hl,hA,hf⟩
        have hR : {σ : ℕ → Bool | Out (fun j => sd (σ j)) E z.frame.lengths (a :: w) (C :: l)} = ∅ := by
          ext σ
          simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
          intro h
          obtain ⟨F,c,_,h2,h3,h4,_⟩ := out_cons.1 h
          exact good ⟨_,F,c,h2,h4,h3⟩
        rw [hL,hR]
      · obtain ⟨v,F,c,hc,hA,hfit⟩ := good
        have hne : nextPeel (y,seedsOf fun _ => v) z ≠ none := by
          intro hn
          have hh := halt_side hv hz.toPlaced hr hd hn
          rw [loopSign_seedsOf] at hh
          rw [hh a C F hA hfit] at hc
          cases hc
        obtain ⟨ev,hev⟩ := Option.ne_none_iff_exists'.mp hne
        have hevent := nextPeel_some hev
        obtain ⟨F',rF,hrF,hA',hc',hfit'⟩ := event_step hz hr hd hevent
        rw [loopSign_seedsOf] at hfit'
        obtain ⟨rfl,rfl,rfl⟩ := P480.FAttach.unique hp hA hA' hfit hfit' (by simp [hc]) (by simp [hc'])
        obtain rfl : c = ev.after.frame.lengths := Option.some.inj (hc.symm.trans hc')
        have hsame : ∀ σ : ℕ → Bool, P480.Fits (sd (σ (ringKey z d))) ev.step →
            nextPeel (y,seedsOf σ) z = some ev := by
          intro σ hσ
          rw [← hev]
          have hsign : ∀ s runs, ev.step = .face s runs → σ (ringKey z d) = v := by
            intro s runs hs
            rw [hs] at hσ hfit
            exact sd_injective (hσ.symm.trans hfit)
          apply nextPeel_of_iff
          intro e
          constructor
          · intro he
            obtain ⟨F₁,_,_,h1,h2,h3⟩ := event_step hz hr hd he
            rw [loopSign_seedsOf] at h3
            have hst := (P480.FAttach.unique hp h1 hA h3 hσ (by simp [h2]) (by simp [hc])).1
            refine event_same_sign hz hv hd (fun s runs hs => ?_) he
            rw [loopSign_seedsOf,loopSign_seedsOf,hsign s runs (hst ▸ hs)]
          · intro he
            obtain ⟨F₁,_,_,h1,h2,h3⟩ := event_step hz hr hd he
            rw [loopSign_seedsOf] at h3
            have hst := (P480.FAttach.unique hp h1 hA h3 hfit (by simp [h2]) (by simp [hc])).1
            refine event_same_sign hz hv hd (fun s runs hs => ?_) he
            rw [loopSign_seedsOf,loopSign_seedsOf,hsign s runs (hst ▸ hs)]
        let S : Set (ℕ → Bool) := {σ | traceOut y n ev.after (seedsOf σ) = (w,l)}
        let Q : Set (ℕ → Bool) := {σ | Out (fun j => sd (σ j)) F ev.after.frame.lengths w l}
        have hS : MeasurableSet S := traceOut_measurable n ev.after (w,l)
        have hQ : MeasurableSet Q := out_measurable F _ w l
        have hIH : signLaw S = signLaw Q := ih l n ev.after F rF hevent.2.1
          (event_located hz hevent).2 (by have := event_smaller hevent; omega) hrF
        have hL : {σ | traceOut y (n+1) z (seedsOf σ) = (ev.step :: w,ev.child.filling :: l)} =
            {σ | P480.Fits (sd (σ (ringKey z d))) ev.step ∧ σ ∈ S} := by
          ext σ
          constructor
          · intro h
            obtain ⟨e,hn,h1,h2,h3⟩ := hfirst σ _ _ h
            obtain ⟨_,_,_,_,_,hf⟩ := event_step hz hr hd (nextPeel_some hn)
            rw [loopSign_seedsOf,h1] at hf
            obtain rfl : ev = e := Option.some.inj ((hsame σ hf).symm.trans hn)
            exact ⟨hf,h3⟩
          · rintro ⟨h1,h2⟩
            have h2 : traceOut y n ev.after (seedsOf σ) = (w,l) := h2
            change traceOut y (n+1) z (seedsOf σ) = _
            rw [traceOut_succ (hsame σ h1),h2]
        have hR : {σ : ℕ → Bool | Out (fun j => sd (σ j)) E z.frame.lengths
              (ev.step :: w) (ev.child.filling :: l)} =
            {σ | P480.Fits (sd (σ 0)) ev.step ∧ (fun j => σ (j+1)) ∈ Q} := by
          ext σ
          constructor
          · intro h
            obtain ⟨F₁,c₁,_,h2,h3,h4,h5⟩ := out_cons.1 h
            obtain ⟨_,_,rfl⟩ := P480.FAttach.unique hp h4 hA h3 h3 (by simp [h2]) (by simp [hc])
            obtain rfl : c₁ = ev.after.frame.lengths := Option.some.inj (h2.symm.trans hc)
            exact ⟨h3,h5⟩
          · rintro ⟨h1,h2⟩
            exact out_cons.2 ⟨F,_,hp,hc,h1,hA,h2⟩
        have hshift : Measurable (fun (σ : ℕ → Bool) j => σ (j+1)) :=
          measurable_pi_iff.2 fun j => measurable_pi_apply (j+1)
        rw [hL,hR]
        cases hst : ev.step with
        | bridge s j =>
          simp only [P480.Fits,true_and]
          exact hIH.trans (shift_law hQ).symm
        | face s runs =>
          rw [hst] at hfit
          have hs : ∀ b : Bool, P480.Fits (sd b) (.face s runs) ↔ b = v := by
            intro b
            have hfit : s = sd v := hfit
            change s = sd b ↔ b = v
            rw [hfit]
            exact ⟨fun h => (sd_injective h).symm,fun h => h ▸ rfl⟩
          simp only [hs]
          have hav := face_avoids hz hd hst hevent
          have h2 := sign_half (hshift hQ) 0 (fun σ τ h hσ => by
            have he : (fun j => τ (j+1)) = fun j => σ (j+1) := funext fun j => (h _ (Nat.succ_ne_zero j)).symm
            change (fun j => τ (j+1)) ∈ Q
            rw [he]
            exact hσ) v
          have h1 := sign_half hS (ringKey z d) (fun σ τ h hσ => by
            have he := trace_avoids (y := y) (u := seedsOf τ) (v := seedsOf σ) (i := ringKey z d)
              (fun j hj => by rw [loopSign_seedsOf,loopSign_seedsOf,h j hj]) n ev.after hav
            change traceOut y n ev.after (seedsOf τ) = _
            unfold traceOut
            rw [he]
            exact hσ) v
          exact h1.trans ((congrArg _ (hIH.trans (shift_law hQ).symm)).trans h2.symm)

end CriticalFK.P959
