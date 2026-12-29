import CriticalFK.P1893Class
import CriticalFK.P1920Plan
import CriticalFK.P1645Finite

/-! P1893. `Mass` (first half of Gap 2) from the three pieces of the plan P1920: up to a null set the class of a typical chart is an explicit event
(`P1920.class_event`), whose mass is a product of factors which are not 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1893
open I01 S48
open P1302 (callers entered readsTarget codeOf CallerCode)
open P1596 (theCode codeSet wordRuns)
open P1920 (nodeMass)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

theorem atom_ne {D : S08.Filling} {k : ℕ} (h : D.1 = k) : S13.terminalAtomMass (some k) D ≠ 0 := by
  subst h
  rw [S13.terminalAtomMass, ite_eq_left rfl]
  exact ENNReal.div_ne_zero.2 ⟨(P71.weight_pos P75.X_pos D.2).ne', P480.Z_ne_top _⟩

/-- A step of a trace has a positive weight, and its disk has the perimeter which the step names. -/
theorem step_real {a : S12.Address} {l : ℕ} {e} (he : (mosaicTrace x a)[l]? = some e) :
    0 < S08.markedWeight e.step ∧ e.child.filling.1 = e.step.child := by
  obtain ⟨d, hd⟩ : ∃ d, mosaicCaller x a = some d := by
    cases h : mosaicCaller x a with
    | none => simp [mosaicTrace, h] at he
    | some d => exact ⟨d, rfl⟩
  obtain ⟨z, hz, hv, -⟩ := P872.step_data hd he
  obtain ⟨k1, k2⟩ := P1645.step_lengths hz he
  have hl := hv.2.2.2.1
  have hc : 0 < S03.cStar⁻¹ := inv_pos.2 P75.cStar_pos
  cases hs : e.step with
  | bridge s j => exact ⟨mul_pos (pow_pos hc _) (P1598.f_pos _), k1 s j hs⟩
  | face s runs =>
    refine ⟨?_, (k2 s runs hs).1⟩
    have h0 : 0 < runs.length := by
      rw [hs] at hl
      by_contra hn
      simp [S08.lengthStep, Nat.eq_zero_of_not_pos hn] at hl
    rw [S08.markedWeight, ite_eq_left h0]
    exact mul_pos (mul_pos (pow_pos hc _) (by positivity)) (P1598.f_pos _)

theorem body_ne (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) : P1595.bodyMass (theCode c x P m a) ≠ 0 := by
  obtain ⟨d, hd⟩ := P1920.caller_some hx ha
  rw [P1596.code_some hd]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (atom_ne rfl)
  · exact (ENNReal.ofReal_pos.2 (div_pos (P1598.f_pos _) (P1598.f_pos _))).ne'
  · refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨⟨⟨st, D⟩, i⟩, hq, h0⟩ := List.mem_map.1 h0
    have hq := List.mk_mem_zipIdx_iff_getElem?.1 hq
    simp only [codeOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at hq
    obtain ⟨e, he, hq⟩ := Option.map_eq_some_iff.1 hq
    have he' : (mosaicTrace x a)[i]? = some e := by
      rw [mosaicTrace, hd]
      rw [List.getElem?_take] at he
      exact (Option.ite_none_right_eq_some.1 he).2
    obtain ⟨g1, g2⟩ := step_real he'
    simp only [Function.comp, zero_add, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    refine mul_ne_zero (ENNReal.ofReal_pos.2 g1).ne' ?_ h0
    dsimp only [codeOf]
    split_ifs with hi
    · exact one_ne_zero
    · exact atom_ne g2

theorem node_ne (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) (s f : Bool) (l : List ℕ) :
    nodeMass s f (theCode c x P m a) l ≠ 0 := by
  have h : (((theCode c x P m a).size : ℝ≥0∞))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  refine mul_ne_zero (mul_ne_zero ?_ (body_ne hx ha)) ?_ <;> split_ifs
  exacts [h, one_ne_zero, pow_ne_zero _ h, one_ne_zero]

theorem ring_ne (hP : 0 < P) {runs : List ℕ} (h : 0 < runs.length) : P1302.ringMass P runs ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (P659.density_pos hP h)).ne' (by positivity)) (List.prod_ne_zero fun h0 => ?_)
  obtain ⟨j, -, hj⟩ := List.mem_map.1 h0
  exact pow_ne_zero (j + 1) (by simp) hj

/-- **`Mass` FOLLOWS FROM THE PLAN P1920**. -/
theorem mass_of (h1 : P1920.Gap1) (h2 : P1920.Gap2) (h3 : P1920.Gap3) : Mass := by
  intro c hc P hP m x hx hcode
  have hP0 : 0 < P := by linarith
  have hW := hx.whole hcode
  have h0 : [0] ∈ callers c := hW.2.2.2.2
  obtain ⟨-, -, -, hbx, hpos, hwin, hax, -⟩ := hx
  have e := P1920.class_event h1 h2 h3 hc h0 hP hW hbx hax
  have hG : Measurable fun y => (P659.readCode y, P1920.tapes P505.ring_law y) :=
    P659.readCode_measurable.prodMk (P1920.tapes_measurable P505.ring_law)
  have hM := P1920.event_measurable h3 h0 hW hbx
  have hL := fun s => P1920.side_law h3 hW h0 s (P1920.in_events hW h0 hW hbx rfl s)
  obtain ⟨r1, r2⟩ := P1596.central_runs P505.ring_law x hbx
  have hk : 0 < (P659.readCode x).1.1 := by rw [r2]; exact hpos
  have m1 : pairLaw P (H22.cls c P m x) = ((S48.mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) (P1920.eventOf c P m x) := by
    rw [measure_congr e, ← P1920.joint_law P505.ring_law hP0, Measure.map_apply hG hM]
  have m2 := P1920.code_mass_eq hP0 hk (P659.readCode x).2.1 fun s => (hL s).1
  have hw : S03.centralWindow (P659.readCode x).1.1 (P659.readCode x).1.2 := by rw [r2]; exact hwin
  rw [m1, P1920.eventOf, m2, ite_eq_left hw]
  have l1 : S48.fanLaw (P659.readCode x).1.1 (P1920.sideEvent c P m x false) = _ := (hL false).2.2
  have l2 : S48.fanLaw (P659.readCode x).1.2 (P1920.sideEvent c P m x true) = _ := (hL true).2.2
  rw [l1, l2]
  have hn : ∀ s, ∏ a ∈ P1596.sideCallers c s, nodeMass (P1920.srcOf c a) (P1920.freshAt x a) (theCode c x P m a) (P1920.poolOf c x a) ≠ 0 :=
    fun s => Finset.prod_ne_zero_iff.2 fun a ha => node_ne hW (P1596.mem_side.1 ha).1 _ _ _
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (P659.codeIntensity_finite P505.ring_law hP0).ne)
    (mul_ne_zero (ring_ne hP0 (by rw [P1596.runs_length]; exact hk)) (mul_ne_zero (hn false) (hn true)))

end CriticalFK.P1893
#print axioms CriticalFK.P1893.mass_of
