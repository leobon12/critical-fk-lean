import CriticalFK.P955Fibre
import CriticalFK.P842Plan

/-! P955: the unobserved child coordinates are fresh given history and root numbers. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P955
open I01 S48 P657 P842

theorem countable_range {Ω B C : Type*} [Countable C] {f : Ω → B} (g : Ω → C)
    (h : ∀ x y, g x = g y → f x = f y) : (range f).Countable := by
  have hi : Function.Injective (fun b : range f => g b.2.choose) := by
    intro b c hbc
    apply Subtype.ext
    rw [← b.2.choose_spec,← c.2.choose_spec]
    exact h _ _ hbc
  exact countable_coe_iff.1 hi.countable

section one
variable {D : S08.Filling} {J : JoinedDisk D.1 D.2} (w : Window)

/-- `history` as a function of the family of traces at the selected cap. -/
def pack (D : S08.Filling) (S : ∀ J, joinedDisk D.2 = some J → Trace J) : History := by
  refine ⟨D,?_⟩
  unfold Events
  split
  · exact ()
  · rename_i J h
    exact S J h

theorem history_ext {u v : Seeds}
    (H : ∀ J, joinedDisk D.2 = some J → trace J w u = trace J w v) :
    history w (D,u) = history w (D,v) := by
  have h : ∀ x, history w (D,x) = pack D (fun J _ => trace J w x) := fun _ => rfl
  rw [h,h]
  exact congrArg (pack D) (funext fun J => funext fun hJ => H J hJ)

theorem history_none (hJ : joinedDisk D.2 = none) (u v : Seeds) :
    history w (D,u) = history w (D,v) :=
  history_ext w fun J h => by rw [hJ] at h; cases h

theorem history_congr (hJ : joinedDisk D.2 = some J) {u v : Seeds}
    (h : trace J w u = trace J w v) : history w (D,u) = history w (D,v) :=
  history_ext w fun J' h' => by
    obtain rfl := Option.some.inj (hJ.symm.trans h')
    exact h

/-- The finite data which determine the trace. -/
def data (J : JoinedDisk D.1 D.2) (u : Seeds) :
    Option (Fin J.interior.filling.1) × Option ℕ ×
      (ST1.Flag (ST4.size J.index) → Bool) :=
  (cyclicSlot J.interior.filling.1 (sourceSeed u J.interior.key),
    (startCaller J u w).target (seeded J u),fun t => physicalDirection (seeded J u) t)

theorem data_trace {u v : Seeds} (h : data w J u = data w J v) :
    trace J w u = trace J w v := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  obtain ⟨h2,h3⟩ := Prod.mk.inj h2
  have hs : startCaller J u w = startCaller J v w := by
    rw [P800.startCaller_eq,P800.startCaller_eq,h1]
  unfold trace
  rw [← hs] at h2 ⊢
  generalize startCaller J u w = c at h2 ⊢
  unfold callerTrace
  rw [h2]
  cases c.target (seeded J v) with
  | none => rfl
  | some t => exact P800.peelTrace_congr J.sample u v (congrFun h3) _ _

theorem trace_range : (range (trace J w)).Countable :=
  countable_range (data w J) fun _ _ => data_trace w

theorem trace_measurable {B : Type*} [MeasurableSpace B] [Nonempty B]
    (f : Trace J → B) : Measurable (fun u => f (trace J w u)) := by
  let _ : MeasurableSpace (Option (Fin J.interior.filling.1)) := ⊤
  have : DiscreteMeasurableSpace (Option (Fin J.interior.filling.1)) := ⟨fun _ => trivial⟩
  have hm := P800.measurable_varying (fun o =>
    P800.trace_readout_measurable J.sample (P800.startWithSlot J w o) f)
    ((P800.cyclicSlot_measurable J.interior.filling.1).comp
      (measurable_pi_apply (1,J.interior.key,0)))
  simpa only [trace,P800.startCaller_eq,sourceSeed,Function.comp_apply] using hm

theorem trace_fibre (c : Trace J) : MeasurableSet {u | trace J w u = c} := by
  have h := trace_measurable (J:=J) w (fun tr => decide (tr = c)) (measurableSet_singleton true)
  simpa only [preimage,mem_singleton_iff,decide_eq_true_eq] using h

end one

theorem history_measurable (w : Window) : Measurable (history w) := by
  apply measurable_from_prod_countable_right
  intro D
  cases hJ : joinedDisk D.2 with
  | none =>
    have he : (fun u : Seeds => history w (D,u)) = fun _ => history w (D,fun _ => 0) :=
      funext fun u => history_none w hJ _ _
    rw [he]
    exact measurable_const
  | some J =>
    have : Nonempty History := ⟨history w (D,fun _ => 0)⟩
    let f : Trace J → History := fun tr =>
      if h : ∃ u, trace J w u = tr then history w (D,h.choose) else Classical.choice this
    have he : (fun u : Seeds => history w (D,u)) = fun u => f (trace J w u) := by
      funext u
      have hh : ∃ v, trace J w v = trace J w u := ⟨u,rfl⟩
      simp only [f,dite_eq_left hh]
      exact history_congr w hJ hh.choose_spec.symm
    rw [he]
    exact trace_measurable w f

theorem exposure_measurable (w : Window) : Measurable (exposure w) :=
  (history_measurable w).prodMk rootNumbers_measurable

local instance : MeasurableSpace (Option SeedKey) := ⊤
local instance : DiscreteMeasurableSpace (Option SeedKey) := ⟨fun _ => trivial⟩

theorem copiedKey_measurable (w : Window) (i : ℕ) (q : SeedKey) :
    Measurable (fun x : FanInput => copiedKey w x i q) := by
  apply measurable_from_prod_countable_right
  intro D
  cases hJ : joinedDisk D.2 with
  | none =>
    simp only [copiedKey,hJ]
    exact measurable_const
  | some J =>
    simp only [copiedKey_eq w hJ]
    exact trace_measurable w fun tr => keyOf tr (i,q)

theorem rawTapes_measurable (w : Window) : Measurable (rawTapes w) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q => ?_
  have hm := P800.measurable_varying (Ω := FanInput × Tapes) (B := ℝ)
    (f := fun v (o : Option SeedKey) => match o with
      | none => v.2 i q
      | some r => v.1.2 r) (fun o => by
        cases o with
        | none => exact (measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_snd)
        | some r => exact (measurable_pi_apply r).comp measurable_fst.snd)
    ((copiedKey_measurable w i q).comp measurable_fst)
  have he : (fun v : FanInput × Tapes => rawTapes w v i q) = fun v =>
      match copiedKey w v.1 i q with
      | none => v.2 i q
      | some r => v.1.2 r := by
    funext v
    unfold rawTapes
    cases copiedKey w v.1 i q <;> rfl
  rw [he]
  exact hm

/-- The product identity for one filling. -/
theorem fibre_law (hc : CapGeometry) {D : S08.Filling} (hk : 2 ≤ D.1) (w : Window)
    (hw : ValidWindow D.1 w) {A : Set (History × (ℝ × (ℕ → ℝ)))} (hA : MeasurableSet A)
    {B : Set Tapes} (hB : MeasurableSet B) :
    (seedsLaw.prod tapesLaw) {p | exposure w (D,p.1) ∈ A ∧ rawTapes w ((D,p.1),p.2) ∈ B} =
      seedsLaw {u | exposure w (D,u) ∈ A} * tapesLaw B := by
  obtain ⟨J,hJ,-⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D (by omega)).1
  have h := adaptive (trace J w) (trace_fibre w) (trace_range w) keyOf
    (E := fun u => exposure w (D,u)) ((exposure_measurable w).comp measurable_prodMk_left)
    (keyOf_injective w hc hk hw hJ) (fun u v huv => by
      obtain ⟨h1,h2⟩ := stable w hc hk hw hJ u v huv
      exact ⟨h1,Prod.ext (history_congr w hJ h1) h2⟩) hA hB
  simp only [rawTapes_eq w hJ]
  exact h

theorem crit_per (k : ℕ) : ∀ᵐ D ∂P480.crit k, D.1 = k := by
  rw [P480.crit, ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete]
  exact .of_forall fun _ => rfl

/-- **The piece of P842.** Conditional freshness of all raw child tapes. -/
theorem Gap1_of : CriticalFK.P842.Gap1 := by
  intro hc k hk w hw
  have hE := exposure_measurable w
  have hR := rawTapes_measurable w
  have hj : Measurable (fun v : FanInput × Tapes => (exposure w v.1,rawTapes w v)) :=
    (hE.comp measurable_fst).prodMk hR
  refine ⟨hE,hR,?_⟩
  have : IsProbabilityMeasure ((fanLaw k).map (exposure w)) :=
    (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  have hS : MeasurableSet {v : FanInput × Tapes | exposure w v.1 ∈ A ∧ rawTapes w v ∈ B} :=
    hj (hA.prod hB)
  have hEA : MeasurableSet (exposure w ⁻¹' A) := hE hA
  rw [Measure.map_apply hj (hA.prod hB),Measure.map_apply hE hA]
  change (((P480.crit k).prod seedsLaw).prod tapesLaw)
      {v : FanInput × Tapes | exposure w v.1 ∈ A ∧ rawTapes w v ∈ B} =
    ((P480.crit k).prod seedsLaw) (exposure w ⁻¹' A) * tapesLaw B
  rw [Measure.prod_apply hS,lintegral_prod _ (measurable_measure_prodMk_left hS).aemeasurable,
    Measure.prod_apply hEA,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hEA)]
  apply lintegral_congr_ae
  filter_upwards [crit_per k] with D hD
  have hm : Measurable (fun p : Seeds × Tapes => (((D,p.1),p.2) : FanInput × Tapes)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h := fibre_law hc (D := D) (hD ▸ hk) w (hD ▸ hw) hA hB
  have hp := Measure.prod_apply (μ := seedsLaw) (ν := tapesLaw) (hm hS)
  exact hp.symm.trans h

end CriticalFK.P955

#print axioms CriticalFK.P955.Gap1_of
