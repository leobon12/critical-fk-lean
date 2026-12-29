import CriticalFK.H22Defs
import CriticalFK.P1302Borel

/-! H22: the repaired good event is Borel. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.H22
open I01 P564
open P1751 (requests piecesOf Closed)

section
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)}

theorem trace_tape (a : S12.Address) : Measurable (β := List (Ev (corner M))) fun u : Seeds =>
    mosaicTrace (tapeAt M t (ST1.cornerMarks _,u)) a :=
  measurable_varying (B := List (Ev (corner M))) (f := fun u (o : Option (Cl (corner M))) =>
    (o.map (callerTrace (k := k) (corner M,u))).getD []) (fun o => by
      cases o with
      | none => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Ev (corner M))))
      | some c => exact callerTrace_measurable (corner M) c) (mosaicCaller_measurable (corner M) t a)
end

/-- A reader of the map, the flag and one trace is Borel. -/
theorem trace_reader {B : Type} [MeasurableSpace B] (a : S12.Address)
    (g : (k : ℕ) → (M : ST1.F (ST4.size k)) → ST1.Flag (ST4.size k) → List (PeelEvent (ST1.representative M)) → B) :
    Measurable fun x : PalmSample => g x.1 x.2.1.1.1 x.2.2 (mosaicTrace x a) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      g k q.1 t (mosaicTrace (tapeAt q.1 t (ST1.cornerMarks _,q.2)) a) :=
    measurable_from_prod_countable_right fun M =>
      (measurable_of_countable (g k M t)).comp (trace_tape (M := M) (t := t) a)
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  refine congrArg (g k x.1.1 t) ?_
  have h := mosaicCaller_marks (t := t) (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl a
  change ((mosaicCaller (tapeAt x.1.1 t (x.1.2,x.2)) a).map _).getD [] = ((mosaicCaller (tapeAt x.1.1 t (ST1.cornerMarks _,x.2)) a).map _).getD []
  rw [h]
  cases mosaicCaller (tapeAt x.1.1 t (ST1.cornerMarks _,x.2)) a with
  | none => rfl
  | some c => exact callerTrace_marks (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl c

/-- `mosaicJumpIndices` as a function of the steps. -/
def jumpsOf (l : List F14.Step) (t : ℝ) (f : Bool) : List ℕ :=
  (List.range l.length).filter fun i => match l[i]? with
    | some (.bridge _ j) => !f ∧ t < j
    | some (.face _ runs) => f ∧ t < max runs.length runs.sum
    | none => false

theorem jumps_eq (x : PalmSample) (a : S12.Address) (P : ℝ) (κ : ℚ) (f : Bool) :
    mosaicJumpIndices x a P κ f = jumpsOf ((mosaicTrace x a).map fun e => e.step) (κ * P) f := by
  unfold mosaicJumpIndices jumpsOf
  rw [List.length_map]
  refine List.filter_congr fun i _ => ?_
  rw [List.getElem?_map]
  cases (mosaicTrace x a)[i]? with
  | none => rfl
  | some e => simp only [Option.map_some]; cases e.step <;> rfl

theorem jumps_measurable (a : S12.Address) (κ : ℚ) (f : Bool) :
    Measurable fun x : PalmSample => mosaicJumpIndices x a (palmBlue x) κ f := by
  have h : Measurable fun x : PalmSample => jumpsOf ((mosaicTrace x a).map fun e => e.step) (κ * (palmBlue x : ℝ)) f :=
    trace_reader a fun k M t (l : List (PeelEvent (ST1.representative M))) =>
      jumpsOf (l.map fun e => e.step) (κ * (palmBlue (tapeAt M t (ST1.cornerMarks _,0)) : ℝ)) f
  simpa only [jumps_eq] using h

theorem childStep_measurable (b : S12.Address) : Measurable fun x : PalmSample => P1302.childStep x b := by
  unfold P1302.childStep
  cases b.getLast? with
  | none => exact measurable_const
  | some i =>
    simp only [bind, Option.bind_some]
    cases (Encodable.decode (α := Bool × ℚ × ℕ) (if b.dropLast = [] then i - 1 else i)) with
    | none => exact measurable_const
    | some q =>
      obtain ⟨f, κ, r⟩ := q
      simp only [Option.bind_some]
      split_ifs
      · exact measurable_const
      · exact (measurable_of_countable fun l : List ℕ => l[r]?).comp (jumps_measurable b.dropLast κ f)

theorem entered_measurable (c : FiniteChartCode) (a : S12.Address) : Measurable fun x : PalmSample => P1302.entered c x a := by
  unfold P1302.entered
  induction P1302.callers c with
  | nil => exact measurable_const
  | cons b L ih =>
    by_cases hb : b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = a
    · convert (measurable_of_countable fun q : Option ℕ × List ℕ => q.1.toList ++ q.2).comp ((childStep_measurable b).prodMk ih) using 1
      funext x
      rw [List.filterMap_cons, ite_eq_left hb]
      cases h : P1302.childStep x b <;> simp [h]
    · convert ih using 1
      funext x
      rw [List.filterMap_cons, ite_eq_right hb]

theorem tight_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => Tight (piecesOf c P z.2 z.1) := by
  refine P1302.pieces_reader c P (fun x l => Tight l) fun M t u v l => ?_
  refine propext ⟨fun h p hp h0 => ?_, fun h p hp h0 => ?_⟩
  · obtain ⟨q, hq, h1⟩ := h _ (List.mem_map_of_mem hp) h0
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact ⟨q', hq', h1⟩
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q, hq, h1⟩ := h p' hp' h0
    exact ⟨_, List.mem_map_of_mem hq, h1⟩

theorem closed_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => Closed c P z.2 z.1 := by
  refine measurable_const.and ?_
  have h1 : ∀ a n, Measurable fun z : PalmSample × MosaicMarks =>
      ∃ p ∈ piecesOf c P z.2 z.1, p.request.isJump = true ∧ p.request.address = a ∧ p.first = n := fun a n => by
    refine P1302.pieces_reader c P (fun x l => ∃ p ∈ l, p.request.isJump = true ∧ p.request.address = a ∧ p.first = n) fun M t u v l => ?_
    refine propext ⟨fun ⟨p, hp, h⟩ => ?_, fun ⟨p, hp, h⟩ => ⟨_, List.mem_map_of_mem hp, h⟩⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact ⟨p', hp', h⟩
  have h2 : ∀ a n, Measurable fun z : PalmSample × MosaicMarks => n ∈ P1302.entered c z.1 a := fun a n =>
    (measurable_of_countable fun l : List ℕ => n ∈ l).comp ((entered_measurable c a).comp measurable_fst)
  have h3 : Measurable fun z : PalmSample × MosaicMarks => ∀ a : S12.Address, ∀ n : ℕ,
      (∃ p ∈ piecesOf c P z.2 z.1, p.request.isJump = true ∧ p.request.address = a ∧ p.first = n) → n ∈ P1302.entered c z.1 a :=
    .forall fun a => .forall fun n => (h1 a n).imp (h2 a n)
  convert h3 using 1
  funext z
  exact propext ⟨fun h a n ⟨p, hp, hj, ha, hn⟩ => by subst ha; subst hn; exact h p hp hj, fun h p hp hj => h _ _ ⟨p, hp, hj, rfl, rfl⟩⟩

/-- **The repaired good event is Borel.** -/
theorem balanced_measurable (c : FiniteChartCode) (P : ℝ) :
    MeasurableSet {z : PalmSample × MosaicMarks | Balanced c P z.1 z.2} :=
  (P1300.balanced_measurable c P).inter
    (measurableSet_setOfPred.2 ((closed_measurable c P).and ((tight_measurable c P).and measurable_const)))

/-- The new part of `P1402.Gap5`: charts which are not `Closed` or not `Tight` have small TOTAL mass. Proof as in `P1755Free.loose_rare`: at a
good sample with quiet marks it cannot happen infinitely often. -/
def OpenRare : Prop := P1402.OnScales fun c bound P =>
  Filter.Tendsto (fun j => ((pairLaw (P j)).prod mosaicMarkLaw) {z | z ∈ P1402.chartEvent c bound (P j) ∧
    P1300.Balanced c (P j) z.1 z.2 ∧ ¬ (Closed c (P j) z.2 z.1 ∧ Tight (piecesOf c (P j) z.2 z.1) ∧ [0] ∈ P1302.callers c)}) Filter.atTop (nhds 0)

/-- `P1402.Gap5` for the repaired event, from the finished one and the new part. -/
theorem mostly_of (h : P1402.Gap5) (h' : OpenRare) : P1402.OnScales fun c bound P =>
    Filter.Tendsto (fun j => ((pairLaw (P j)).prod mosaicMarkLaw)
      {z | z ∈ P1402.chartEvent c bound (P j) ∧ ¬ Balanced c (P j) z.1 z.2}) Filter.atTop (nhds 0) := by
  intro c hc bound P hP hlim
  have h1 : Filter.Tendsto (fun j => P1402.badLaw c bound (P j) univ) Filter.atTop (nhds 0) := by
    have h2 := h c hc bound P hP hlim
    have hf : ∀ j, P1402.badLaw c bound (P j) univ ≠ ∞ := fun j =>
      (P1402.bad_finite c bound (zero_lt_one.trans (hP j))).measure_univ_lt_top.ne
    exact (ENNReal.tendsto_toReal_iff hf ENNReal.zero_ne_top).1 (by simpa [measureReal_def] using h2)
  have h3 := h1.add (h' c hc bound P hP hlim)
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun j => ?_
  unfold P1402.badLaw
  rw [Measure.map_apply (P1402.key_measurable c) .univ, preimage_univ, Measure.restrict_apply_univ]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro z ⟨q1, q2⟩
  by_cases h5 : P1300.Balanced c (P j) z.1 z.2
  · exact .inr ⟨q1, h5, fun h6 => q2 ⟨h5, h6⟩⟩
  · exact .inl ⟨q1, h5⟩

#print axioms balanced_measurable
#print axioms mostly_of
end CriticalFK.H22
