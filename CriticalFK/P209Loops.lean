import CriticalFK.P209Sides
import CriticalFK.P209Local
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N19_2Geo

/-! P209: a wall contained in an open set is seen there as one visible portion (the whole
loop), so agreement of visible portions gives agreement of contained walls. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P209
open S10

/-- A closed traversal of a loop. -/
theorem exists_traversal (a : ST3.Loop) : ∃ c : Curve, c.trace = a.trace := by
  let g : C(unitInterval, ST3.LoopCircle) :=
    ⟨fun t => ((t : ℝ) : AddCircle (1 : ℝ)), (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨t, ht, rfl⟩ : z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 (0 + 1) := by
      rw [AddCircle.coe_image_Icc_eq]; trivial
    exact ⟨⟨t, by simpa using ht⟩, rfl⟩
  refine ⟨Curve.ofRaw ((Quot.out a).comp g), ?_⟩
  rw [IGBlueprint.Lib.N19_2.trace_ofRaw]
  exact hg.range_comp _

theorem simple_trace_nontrivial {a : ST3.Loop} (ha : a.IsSimple) : a.trace.Nontrivial := by
  obtain ⟨η, rfl, hη⟩ := ha
  rw [ST3.trace_loopOf]
  refine ⟨η (((0 : ℝ) : AddCircle (1 : ℝ))), mem_range_self _,
    η (((1 / 2 : ℝ) : AddCircle (1 : ℝ))), mem_range_self _, fun h => ?_⟩
  have h0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by norm_num) (by norm_num)).1 (hη h)
  norm_num at h0

theorem mem_left {W : Wall} (h : W.Valid) : W.leftPoint ∈ W.left :=
  mem_connectedComponentIn h.2

/-- The two sides of a valid wall. -/
theorem wall_sides {W : Wall} (h : W.Valid) : TwoSides W.loop.trace W.left W.right := by
  obtain ⟨A, B, hA⟩ := exists_twoSides h.1 h.2
  have key : ∀ {P Q : Set Sph}, TwoSides W.loop.trace P Q → W.leftPoint ∈ P →
      TwoSides W.loop.trace W.left W.right := by
    intro P Q hP hx
    have h1 : W.left = P := hP.compA hx
    have h2 : W.right = Q := by
      show W.loop.traceᶜ \ W.left = Q
      rw [h1, ← hP.union, union_sdiff_left]
      exact sdiff_eq_left.2 hP.disj.symm
    rw [h1, h2]; exact hP
  rcases (hA.union ▸ h.2 : W.leftPoint ∈ A ∪ B) with h' | h'
  · exact key hA h'
  · exact key hA.symm h'

/-- Two valid walls with one loop and equal left sides near one boundary point. -/
theorem left_eq_of_germ {W V : Wall} (hW : W.Valid) (hV : V.Valid) (h : W.loop = V.loop)
    {z : Sph} (hz : z ∈ W.loop.trace) {O : Set Sph} (hO : IsOpen O) (hzO : z ∈ O)
    (he : W.left ∩ O = V.left ∩ O) : W.left = V.left := by
  have h1 := wall_sides hW
  have h2 := wall_sides hV
  rw [← h] at h2
  obtain ⟨x, hxO, hx⟩ := mem_closure_iff.1 (h1.clA hz) O hO hzO
  have hx' : x ∈ V.left := (he ▸ (⟨hx, hxO⟩ : x ∈ W.left ∩ O) : x ∈ V.left ∩ O).1
  rw [← h1.compA hx, ← h2.compA hx']

theorem half_mem (a : Curve) : a.run (1/2) ∈ a.openTrace := ⟨1/2, by norm_num, rfl⟩

theorem isOpen_onSphere (U : Window) : IsOpen (onSphere U) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen

private theorem half {p : Bool} {U : Window} {S T : WallSystem} (hS : ValidSystem p S)
    (hT : ValidSystem p T) (h : SameLocalWalls (onSphere U) S T) {W : Wall} (hW : Occurs S W)
    (hU : W.loop.trace ⊆ onSphere U) : ∃ V, Occurs T V ∧ SameWall W V := by
  obtain ⟨a, ha⟩ := exists_traversal W.loop
  have hWv := (hS.1 W hW).1
  have hsub := IGBlueprint.Lib.N7_3Base.curve_openTrace_subset_trace a
  have hp : LocalPortion (onSphere U) S a W.level W.left :=
    ⟨by rw [Curve.Nontrivial, ha]; exact simple_trace_nontrivial hWv.1,
      (hsub.trans ha.subset).trans hU, W, hW, ha.subset, rfl,
      fun z hz => ⟨onSphere U, isOpen_onSphere U, hU (ha ▸ hsub hz), Subset.rfl, rfl⟩⟩
  obtain ⟨-, -, V, hV, htr, hlev, hger⟩ := (h _ _ _).1 hp
  have hVv := (hT.1 V hV).1
  have hloop : W.loop = V.loop := loop_eq_of_trace_eq hWv.1 hVv.1
    (trace_eq_of_subset hWv.1 hVv.1 hVv.2 (ha ▸ htr))
  obtain ⟨O, hO, hzO, -, he⟩ := hger _ (half_mem a)
  exact ⟨V, hV, hloop, left_eq_of_germ hWv hVv hloop (ha ▸ hsub (half_mem a)) hO hzO he, hlev⟩

theorem loopsFromPortions : LoopsFromPortions := by
  intro p U S T hS hT h
  refine ⟨fun W hW hU => half hS hT h hW hU, fun V hV hU => ?_⟩
  obtain ⟨W, hW, a, b, c⟩ := half hT hS (fun a c l => (h a c l).symm) hV hU
  exact ⟨W, hW, a.symm, b.symm, c.symm⟩

end CriticalFK.P209
