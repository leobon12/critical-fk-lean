import CriticalFK.P1734Defs
import CriticalFK.P1734End
import CriticalFK.P1734Same
import CriticalFK.P1735Limit
import CriticalFK.P1311Slices

/-! P1734: the sets of samples for the exchange: the disk at `l` was cut off by a step, or it is a survivor with a given profile and active slot. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1734
open I01 P594 S03 S48 P1158 P480

variable {N : ℕ} {as : Fin N → Bool × List ℕ} {P : ℝ} {l : S12.Address} {V : Set (P1679.Vals N)} {W : Set ℕ}

/-- The common part: length of the disk in the window, readings in `V`. -/
def base (as : Fin N → Bool × List ℕ) (P : ℝ) (l : S12.Address) (V : Set (P1679.Vals N)) (W : Set ℕ) : Set PalmSample :=
  {x | x.2.2.2 = false ∧ diskPerimeter l x ∈ W ∧ P1682.obs2 as P x ∈ V}

def cutSet (as : Fin N → Bool × List ℕ) (P : ℝ) (l : S12.Address) (V : Set (P1679.Vals N)) (W : Set ℕ) : Set PalmSample :=
  base as P l V W ∩ {x | Cut x l}

/-- Active slot and profile of the disk. -/
def HasProf (x : PalmSample) (l : S12.Address) (τ : Option ℕ) (j : ℕ) : Prop :=
  ∃ d, finiteCaller x l = some d ∧ d.sourceIndex = j ∧ rr j d.disk.filling ∈ Prof τ

def endSet (as : Fin N → Bool × List ℕ) (P : ℝ) (l : S12.Address) (V : Set (P1679.Vals N)) (W : Set ℕ) (τ : Option ℕ) (j : ℕ) : Set PalmSample :=
  base as P l V W ∩ ({x | Cut x l}ᶜ ∩ {x | HasProf x l τ j})

theorem flag_measurable : MeasurableSet {x : PalmSample | x.2.2.2 = false} :=
  (P191.measurable_sigma_out (fun x : PalmSample => x.2.2.2) fun _ => (measurable_of_countable (fun t : ST1.Flag _ => t.2)).comp measurable_snd)
    (measurableSet_singleton false)

theorem base_measurable (hV : MeasurableSet V) : MeasurableSet (base as P l V W) :=
  flag_measurable.inter (((P1157.diskPerimeter_measurable l) .of_discrete).inter ((P1735.obs2_measurable as P) hV))

theorem cutSet_measurable (hV : MeasurableSet V) : MeasurableSet (cutSet as P l V W) :=
  (base_measurable hV).inter (measurableSet_setOfPred.2 (cut_measurable l))

theorem endSet_measurable (hV : MeasurableSet V) (τ : Option ℕ) (j : ℕ) : MeasurableSet (endSet as P l V W τ j) := by
  refine (base_measurable hV).inter ((measurableSet_setOfPred.2 (cut_measurable l)).compl.inter (measurableSet_setOfPred.2 ?_))
  exact P1157.two_callers l [] fun _ M (o : Option (FanCaller (ST1.representative M))) _ =>
    ∃ d, o = some d ∧ d.sourceIndex = j ∧ rr j d.disk.filling ∈ Prof τ

/-- The address of the hole is not above the addresses which are read. -/
structure Apart (as : Fin N → Bool × List ℕ) (l : S12.Address) : Prop where
  root : ∀ s, l <+: sideAddress s [] → sideAddress s [] = l
  read : ∀ i, ¬ l <+: sideAddress (as i).1 (as i).2
  ne : l ≠ []
  ne' : l ≠ [0]

theorem apart_of {b : Bool × List ℕ} (hb : b.2 ≠ []) (h : ∀ i, ¬ (b.1 = (as i).1 ∧ b.2 <+: (as i).2)) : Apart as (sideAddress b.1 b.2) := by
  obtain ⟨s, a⟩ := b
  obtain ⟨i, a, rfl⟩ := List.exists_cons_of_ne_nil hb
  have key : ∀ (t : Bool) (c : List ℕ), sideAddress s (i :: a) <+: sideAddress t c → s = t ∧ i :: a <+: c := by
    intro t c h
    cases s <;> cases t
    · cases c with
      | nil => simp [sideAddress] at h
      | cons m c =>
        obtain ⟨h1, h2⟩ := List.cons_prefix_cons.1 h
        exact ⟨rfl, List.cons_prefix_cons.2 ⟨by omega, h2⟩⟩
    · obtain ⟨h1, -⟩ := List.cons_prefix_cons.1 h
      omega
    · cases c with
      | nil => simp [sideAddress] at h
      | cons m c =>
        obtain ⟨h1, -⟩ := List.cons_prefix_cons.1 h
        omega
    · exact ⟨rfl, (List.cons_prefix_cons.1 h).2⟩
  refine ⟨fun t ht => absurd (key t [] ht).2 (by simp), fun k hk => h k (key _ _ hk), ?_, ?_⟩ <;> cases s <;> simp [sideAddress]

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem base_lift (hl : Apart as l) (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hf : Lifts l x x' D D' ρ) (hd : HoleDisk l x D)
    (hx : x ∈ base as P l V W) : x' ∈ base as P l V W := by
  refine ⟨h.bit', ?_, ?_⟩
  · rw [hf.hole.perimeter, h.per, ← hd.perimeter]; exact hx.2.1
  · have h1 := hx.2.2
    rw [obs2_eq as P h.bit] at h1
    rw [obs2_eq as P h.bit']
    have e : (fun i => rd P x' (as i).1 (as i).2) = fun i => rd P x (as i).1 (as i).2 :=
      funext fun i => rd_lift h ht hf P _ _ (hl.root _) (hl.read i)
    rw [e]; exact h1

theorem cut_step (h4 : CriticalFK.P1158.Gap4) (h5 : CriticalFK.P1158.Gap5) (hl : Apart as l) (H : Set S08.Filling) :
    Step l (cutSet as P l V W) H fun _ _ _ _ => True := by
  intro x x' D D' ρ h ht _ _ _ hd hx
  have hf := h5 h4 l x x' D D' ρ h ht hd hx.2
  have hL : Lifts l x x' D D' ρ := ⟨hf.hole, fun a ha => (hf.callers a ha).1, hf.traces⟩
  exact ⟨hf.hole, base_lift hl h ht hL hd hx.1, (hf.callers l fun _ => rfl).2.1 hx.2⟩

/-- The disks of `endSet`. -/
def endFill (τ : Option ℕ) (j : ℕ) : Set S08.Filling := {F | 2 ≤ F.1 ∧ j < F.1 ∧ rr j F ∈ Prof τ}

theorem hole_fill {d : FC x} (hd : finiteCaller x l = some d) (h : HoleDisk l x D) : d.disk.filling = D.filling := by
  obtain ⟨d', h1, h2⟩ := h
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans h1)
  exact congrArg (fun q : Core x => q.1.1) h2

theorem end_step (hF : StopFan) (hl : Apart as l) (τ : Option ℕ) (j : ℕ) : Step l (endSet as P l V W τ j) (endFill τ j) fun x x' D D' =>
    τ = none → loopSign x.2.1.2 (slotKey D j) = loopSign x'.2.1.2 (slotKey D' j) := by
  intro x x' D D' ρ h ht hD hD' hc hd hx
  obtain ⟨hb, hn, d, hd1, hj, hp⟩ := hx
  have hcore : core d.disk = core D := by
    obtain ⟨d', h1, h2⟩ := hd
    obtain rfl : d = d' := Option.some.inj (hd1.symm.trans h1)
    exact h2
  subst hj
  obtain ⟨hf, hn'⟩ := hF l x x' D D' ρ d h ht hd1 hcore hl.ne hl.ne' hn ⟨τ, hD.2.2, hD'.2.2, hc⟩
  refine ⟨hf.hole, base_lift hl h ht hf hd hb, hn', ?_⟩
  obtain ⟨d', h1, -⟩ := id hf.hole
  have hr := hf.callers l fun _ => rfl
  rw [hd1, h1] at hr
  have hr : CallerLift D D' ρ d d' := by cases hr; assumption
  refine ⟨d', h1, hr.source, ?_⟩
  rw [hole_fill h1 hf.hole]; exact hD'.2.2

end CriticalFK.P1734
