import CriticalFK.P1061Match
import CriticalFK.P1061Chart
import CriticalFK.P986Plan

/-! P1061, part 3: the nested loops of an ambient field in the window of a random chart, and
`P986.Gap3`: the comparison of the loops in a random chart is a Borel event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1061
open CriticalFK.P25 CriticalFK.P609 CriticalFK.P986
open ST3 (LoopCollection Occurrence occurrenceLoop mapCollection)
open P38 (AmbientActive ambientState)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Nested loops in a random window of a fixed ambient disk.** -/
theorem measurable_reader (h : S43.U6_1a) {W : Ω → Window} (hW : Measurable W) (hle : ∀ ω, W ω ≤ dWin)
    (c : ℝ) : Measurable fun q : Ω × Fld dWin =>
      P38.nestingCollectionReader (W q.1) c (restrictField (W q.1) q.2) := by
  let p : Ω × Fld dWin → Window × ℝ × Fld dWin := fun q => (W q.1, c, q.2)
  have hp : Measurable p := (hW.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hm := P38.measurable_selectedLoopCollection (Ω := Ω × Fld dWin)
    (A := fun q s => s ≠ [] ∧ AmbientActive dWin (p q) s)
    (l := fun q s => P38.compactJordanReader (P38.windowBoundary (ambientState dWin (p q) s).1))
    (fun s => (MeasurableSet.const _).inter (hp (P38.measurableSet_ambientActive h.1 dWin s)))
    (fun s => P38.measurable_windowBoundaryLoop ((P38.measurable_ambientState h.1 dWin s).fst.comp hp)
      fun q => bdd.2.subset ((P38.ambientState_le dWin (p q) s).trans (hle q.1)))
  convert hm using 1
  funext q
  unfold P38.nestingCollectionReader
  congr 1
  · funext s
    rw [P38.ambientActive_spec (p := p q) (hle q.1)]
  · funext s
    rw [P38.ambientState_spec (p := p q) (hle q.1)]
    rfl

/-- **Loops through a random chart are a Borel relation**, on collections `q.2.2` of simple loops. -/
theorem exists_loopsBy {F : Ω → SphereMap} (hF : ∀ ω, Gd (F ω))
    (hm : ∀ z ∈ H, Measurable fun ω => localCoord (F ω) z) :
    ∃ S : Set (Ω × LoopCollection × LoopCollection), MeasurableSet S ∧ ∀ q, Sm q.2.2 →
      (q ∈ S ↔ S49.LoopsBy (F q.1) (closure half) (closure (F q.1 '' half)) q.2.1 q.2.2) := by
  let Y := Ω × LoopCollection × LoopCollection
  let a : Y → ℕ → P39.TraceSpace := fun q n => P39.traceCompact (P493.enumLoop q.2.1 n)
  let d : Y → ℕ → P39.TraceSpace := fun q n => P39.traceCompact (P493.enumLoop q.2.2 n)
  have mt : Measurable P39.traceCompact := P39.trace_lipschitz.continuous.measurable
  have me : Measurable fun q : Y => ext (hF q.1) := (measurable_ext hF hm).comp measurable_fst
  have ma (n : ℕ) : Measurable fun q => a q n :=
    mt.comp ((P493.measurable_enumLoop n).comp measurable_snd.fst)
  have md (n : ℕ) : Measurable fun q => d q n :=
    mt.comp ((P493.measurable_enumLoop n).comp measurable_snd.snd)
  have mpush {u : Y → P39.TraceSpace} (hu : Measurable u) : Measurable fun q => push (ext (hF q.1)) (u q) :=
    push_continuous.measurable.comp (me.prodMk hu)
  have pΓ (n : ℕ) : MeasurableSet {q : Y | present q.2.1 n} :=
    (P493.measurableSet_enum_present n).preimage measurable_snd.fst
  have pΔ (n : ℕ) : MeasurableSet {q : Y | present q.2.2 n} :=
    (P493.measurableSet_enum_present n).preimage measurable_snd.snd
  have hle : MeasurableSet {p : P39.TraceSpace × P39.TraceSpace | (p.1 : Set Sph) ⊆ p.2} := by
    have e : {p : P39.TraceSpace × P39.TraceSpace | (p.1 : Set Sph) ⊆ p.2} = {p | p.1 ⊔ p.2 = p.2} := by
      ext p
      exact (sup_eq_right (a := p.1) (b := p.2)).symm
    rw [e]
    exact measurableSet_eq_fun
      (TopologicalSpace.NonemptyCompacts.uniformContinuous_sup.continuous.measurable) measurable_snd
  have hA (n : ℕ) : MeasurableSet {q : Y | present q.2.1 n ∧ (a q n : Set Sph) ⊆ push (ext (hF q.1)) halfK} :=
    (pΓ n).inter (hle.preimage ((ma n).prodMk (mpush measurable_const)))
  have hD (n : ℕ) : MeasurableSet {q : Y | present q.2.2 n → (d q n : Set Sph) ⊆ halfK} :=
    (pΔ n).imp (hle.preimage ((md n).prodMk measurable_const))
  have hE := measurableSet_equiv hA pΔ ma (fun n => mpush (md n))
  have hd : MeasurableSet {q : Y | ∀ n, present q.2.2 n → (d q n : Set Sph) ⊆ halfK} := by
    rw [ofPred_forall]; exact MeasurableSet.iInter hD
  refine ⟨_, hd.inter hE, fun q hs => ?_⟩
  rw [loopsBy_iff]
  refine Iff.trans ?_ (and_iff_right hs).symm
  refine and_congr_right fun hh => ?_
  rw [← push_half (hF q.1)]
  refine exists_congr fun e => forall_congr' fun j => ?_
  have hj : (P493.enumLoop q.2.2 j).trace ⊆ closure half := hh j.1 j.2
  have hi : (push (ext (hF q.1)) (d q j) : Set Sph) = F q.1 '' (P493.enumLoop q.2.2 j).trace :=
    ext_image (hF q.1) hj
  exact (SetLike.coe_set_eq (p := a q (e j)) (q := push (ext (hF q.1)) (d q j))).symm.trans
    (iff_of_eq (congrArg (fun T : Set Sph => (P493.enumLoop q.2.1 (e j)).trace = T) hi))

/-- **The comparison of the loops in a random chart is a Borel event.** -/
theorem Gap3_of : CriticalFK.P986.Gap3 := by
  intro h Ω _ F hF hm c
  have hW := measurable_Wn hF hm
  have hr := measurable_reader h hW (fun ω => chartWindow_le (hF ω) rfl) c
  have hL : Measurable fun q : Ω × Fld dWin × HField => (q.1,
      mapCollection TT' (P38.nestingCollectionReader (Wn (hF q.1)) c (restrictField (Wn (hF q.1)) q.2.1)),
      L q.2.2) :=
    measurable_fst.prodMk (((ST3.mapCollection_continuous TT').measurable.comp
      (hr.comp (measurable_fst.prodMk measurable_snd.fst))).prodMk ((L_meas h).comp measurable_snd.snd))
  have he : MeasurableSet {q : Ω × Fld dWin × HField | ambientPull (F q.1) q.2.1 = shift q.2.2 c} :=
    measurableSet_eq_fun ((measurable_ambientPull F hF hm).comp (measurable_fst.prodMk measurable_snd.fst))
      ((Lib.N14_1.measurable_shift_c c).comp measurable_snd.snd)
  obtain ⟨S, hS, hs⟩ := exists_loopsBy hF hm
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mpr (he.imp (hS.preimage hL))
  constructor
  · intro hq hE
    exact (hs _ (L_sm q.2.2)).2 <| hq (Wn (hF q.1)) rfl ((pull_restrict (hF q.1) rfl q.2.1).trans hE)
  · intro hq W hpt hE
    obtain rfl : W = Wn (hF q.1) := TopologicalSpace.Opens.ext hpt
    exact (hs _ (L_sm q.2.2)).1 (hq ((pull_restrict (hF q.1) rfl q.2.1).symm.trans hE))

#print axioms Gap3_of
end CriticalFK.P1061
