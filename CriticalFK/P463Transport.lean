import CriticalFK.P463Random
import CriticalFK.P463Chord

/-! P463, clause 1 of `S44.Q13_transport`: the record (geometry, revealed layers) is Borel in constant, marks and field. The path stays
in the closed half-plane for EVERY field (`S44.half_crit`): below the axis `S05.parentChart` is not determined. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open S44 (GoodMarks chordField)
open P110 (Mo)

theorem trace_eq {x y : ℂ} (hd : GoodMarks x y) {g : S05.Geometry} (h : ∀ t, 0 ≤ (g.full t).im) (t : ℝ≥0) :
    S05.parentTrace (S07.geometricMarks x y) g t = Mo x (P101.mid x y) (g.full t) := chart_value hd (h t)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random geometry with continuous paths in the closed half-plane, in random good marks. -/
structure Rand (X : Ω → ℂ × ℂ) (g : Ω → S05.Geometry) : Prop where
  mX : Measurable X
  good : ∀ ω, GoodMarks (X ω).1 (X ω).2
  mg : Measurable g
  steady : ∀ ω, S44.Steady (g ω)
  half : ∀ ω t, 0 ≤ ((g ω).full t).im

variable {X : Ω → ℂ × ℂ} {g : Ω → S05.Geometry}

theorem Rand.trace_cont (H : Rand X g) (ω : Ω) : Continuous (S05.parentTrace (S07.geometricMarks (X ω).1 (X ω).2) (g ω)) := by
  have e : S05.parentTrace (S07.geometricMarks (X ω).1 (X ω).2) (g ω) =
      fun t => Mo (X ω).1 (P101.mid (X ω).1 (X ω).2) ((g ω).full t) := funext fun t => trace_eq (H.good ω) (H.half ω) t
  rw [e]
  have hg := H.good ω
  exact continuous_iff_continuousAt.2 fun t =>
    ((P110.mo_cont (P101.mid_im hg.1 hg.2.1 hg.2.2) (H.half ω t)).continuousAt).comp (H.steady ω).1.continuousAt

theorem Rand.trace_meas (H : Rand X g) (t : ℝ≥0) :
    Measurable fun ω => S05.parentTrace (S07.geometricMarks (X ω).1 (X ω).2) (g ω) t := by
  have e : (fun ω => S05.parentTrace (S07.geometricMarks (X ω).1 (X ω).2) (g ω) t) =
      fun ω => Mo (X ω).1 (P101.mid (X ω).1 (X ω).2) ((g ω).full t) := funext fun ω => trace_eq (H.good ω) (H.half ω) t
  rw [e]
  have h1 : Measurable fun ω => P101.mid (X ω).1 (X ω).2 := P101.measurable_mid.comp H.mX
  have h2 : Measurable fun ω => (X ω).1 := H.mX.fst
  have h3 : Measurable fun ω => (g ω).full t := (P106.measurable_full t).comp H.mg
  unfold Mo
  fun_prop

theorem Rand.hits_explored (H : Rand X g) (t : ℝ≥0) :
    Hits fun ω => (S44.exploredSet (X ω).1 (X ω).2 (g ω) t : Set ℂ) :=
  ((hits_const _).union fun _ hO => hit_piece H.trace_cont H.trace_meas (A := fun _ => 0) (B := fun _ => t)
    measurable_const measurable_const hO).closure

theorem Rand.layer (H : Rand X g) (t : ℝ≥0) :
    Measurable fun ω => (⟨S44.exploredSet (X ω).1 (X ω).2 (g ω) t, fun _ => 0⟩ : S10.Layer) :=
  P212.measurable_layer_of (H.hits_explored t) fun _ => measurable_const

theorem Rand.side (H : Rand X g) (t : ℝ≥0) {U : Ω → Window} (hU : Measurable U) (i : Bool) :
    MeasurableSet {ω | S44.CompletedSide (X ω).1 (X ω).2 (g ω) t (U ω) i} := by
  let a : ℕ → Ω → ℝ≥0 := fun j ω => (P106.ends j (g ω)).1
  let b : ℕ → Ω → ℝ≥0 := fun j ω => (P106.ends j (g ω)).2
  have ha : ∀ j, Measurable (a j) := fun j => ((P106.ends_meas j).comp H.mg).fst
  have hb : ∀ j, Measurable (b j) := fun j => ((P106.ends_meas j).comp H.mg).snd
  let D : ℕ → Ω → ℝ := fun j ω => (g ω).driver ((a j ω + b j ω) / 2) - (g ω).force ((a j ω + b j ω) / 2)
  have hD : ∀ j, Measurable (D j) := fun j => by
    have hm : Measurable fun ω => (a j ω + b j ω) / 2 := ((ha j).add (hb j)).div_const 2
    exact (path_at (T := fun ω => (g ω).driver) (fun ω => (H.steady ω).2.2.1) (fun t => (P106.measurable_driver t).comp H.mg) hm).sub
      (path_at (T := fun ω => (g ω).force) (fun ω => (H.steady ω).2.2.2) (fun t => (P106.measurable_force t).comp H.mg) hm)
  have e : {ω | S44.CompletedSide (X ω).1 (X ω).2 (g ω) t (U ω) i} = ⋃ j, ({ω | P106.has j (g ω)} ∩ {ω | b j ω ≤ t} ∩
      {ω | frontier (points (U ω)) = S05.parentTrace (S07.geometricMarks (X ω).1 (X ω).2) (g ω) '' Icc (a j ω) (b j ω)} ∩
      {ω | i = true ↔ D j ω < 0}) := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, S44.CompletedSide, P106.exc_iff]
    constructor
    · rintro ⟨j, _, _, ⟨h1, rfl, rfl⟩, h2, h3, h4⟩
      exact ⟨j, ⟨⟨h1, h2⟩, h3⟩, by rw [h4, decide_eq_true_iff]⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨j, _, _, ⟨h1, rfl, rfl⟩, h2, h3, by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact h4⟩
  rw [e]
  refine MeasurableSet.iUnion fun j => (((H.mg (P106.has_meas j)).inter (measurableSet_le (hb j) measurable_const)).inter ?_).inter
    ((MeasurableSet.const _).iff (measurableSet_lt (hD j) measurable_const))
  exact (hits_frontier hU).eq (fun O hO => hit_piece H.trace_cont H.trace_meas (ha j) (hb j) hO) (fun _ => isClosed_frontier)
    fun ω => (isCompact_Icc.image (H.trace_cont ω)).isClosed

theorem cell_meas (V : Window) {A : Ω → S10.Layer} (hA : Measurable A) (n : ℕ) : Measurable fun ω => S10.cell V (A ω) n := by
  have hp : Measurable fun ω => ((V, A ω) : Window × S10.Layer) := measurable_const.prodMk hA
  have h := (P202.measurable_cell n).comp hp
  exact h

/-- **The revealed layer is measurable.** -/
theorem Rand.revealed (H : Rand X g) {c : Ω → ℝ} (hc : Measurable c) (t : ℝ≥0) :
    Measurable fun ω => S44.revealedLayer (c ω) (X ω).1 (X ω).2 (g ω) t := by
  refine P212.measurable_layer_of (H.hits_explored t) fun n => ?_
  have hU : Measurable fun ω => S10.cell dWin ⟨S44.exploredSet (X ω).1 (X ω).2 (g ω) t, fun _ => 0⟩ n :=
    cell_meas dWin (H.layer t) n
  exact Measurable.ite (H.side t hU true) (hc.sub_const _) (Measurable.ite (H.side t hU false) (hc.add_const _) hc)

theorem Rand.record (H : Rand X g) {c : Ω → ℝ} (hc : Measurable c) :
    Measurable fun ω => (⟨g ω, S44.revealedLayer (c ω) (X ω).1 (X ω).2 (g ω)⟩ : S07.SignedRecord) := by
  have h : Measurable fun ω => (g ω, S44.revealedLayer (c ω) (X ω).1 (X ω).2 (g ω)) :=
    H.mg.prodMk (measurable_pi_iff.2 fun t => H.revealed hc t)
  rintro _ ⟨A, hA, rfl⟩
  exact h hA

/-- **Clause 1 of `Q13_transport`.** -/
theorem measurable_family : Measurable S44.signedExplorationFamily := by
  let X : ℝ × ℂ × ℂ × Fld dWin → ℂ × ℂ := fun p => mk (p.2.1, p.2.2.1)
  let g : ℝ × ℂ × ℂ × Fld dWin → S05.Geometry := fun p => S44.crit (chordField p.1 (X p).1 (X p).2 p.2.2.2)
  have hX : Measurable X := measurable_mk.comp (by fun_prop)
  have H : Rand X g := ⟨hX, fun p => mk_good _, S44.measurable_crit.comp measurable_chordMk, fun _ => S44.steady_crit _, fun _ => S44.half_crit _⟩
  have hF : Measurable fun p => (⟨g p, S44.revealedLayer p.1 (X p).1 (X p).2 (g p)⟩ : S07.SignedRecord) :=
    H.record measurable_fst
  have hS : MeasurableSet {p : ℝ × ℂ × ℂ × Fld dWin | GoodMarks p.2.1 p.2.2.1} :=
    measurableSet_good.preimage (f := fun p : ℝ × ℂ × ℂ × Fld dWin => (p.2.1, p.2.2.1)) (by fun_prop)
  have e : S44.signedExplorationFamily = fun p => if GoodMarks p.2.1 p.2.2.1 then
      (⟨g p, S44.revealedLayer p.1 (X p).1 (X p).2 (g p)⟩ : S07.SignedRecord) else ⟨S05.emptyGeometry, fun _ => S10.emptyLayer⟩ := by
    funext p
    unfold S44.signedExplorationFamily
    split_ifs with h
    · have hp : X p = (p.2.1, p.2.2.1) := ite_eq_left h
      simp only [g, hp]; rfl
    · rfl
  rw [e]
  exact Measurable.ite hS hF measurable_const

/-- **`S44.Q13_transport`**, without hypotheses. -/
theorem Q13_transport_of : CriticalFK.S44.Q13_transport :=
  ⟨measurable_family, fun c _ _ h => ⟨measurable_chord c h, map_chord c h⟩, fun _ hz c => transport_law hz c⟩

end CriticalFK.P463
