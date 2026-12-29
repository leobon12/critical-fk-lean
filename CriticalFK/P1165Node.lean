import CriticalFK.P1165Split
import CriticalFK.P1084Counting

/-! P1165: at an active node the bounded side of the wall is the cell of the node, the shifted height
of the cell is the datum of that side, and the layer character splits accordingly. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1165
open S10 P38 P201 P203 P1084

/-- What is used of almost every sample of the field. -/
structure Good (U : Window) (c : ℝ) (h : Fld U) : Prop where
  cells : ∀ n, GenerationCells U c h n (generationLayer U c n h)
  steps : ∀ s, ActiveNode U c h s → RootLabelSteps (nodeState U c h s).1 (nodeState U c h s).2
    (restrictField (nodeState U c h s).1 h)
  jordan : ∀ s : ActiveIndex U c h, (nestingLoopReader U c h s).IsSimple ∧
    (nestingLoopReader U c h s).trace = frontier (onSphere (nodeState U c h s).1)
  bound : ∀ n k, idx (off U (generationLayer U c n h)) k →
    |(generationLayer U c n h).label k| ≤ generationBound c n

theorem ae_good (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), Good U c h := by
  filter_upwards [ae_generationCells hF hU c, ae_node_labelSteps hF.1 hU c,
    s43_ae_node_jordanTrace hF hU c, ae_all_iff.2 fun n => (generationLayer_reveals hF hU c n).lab]
    with h h1 h2 h3 h4
  exact ⟨h1, h2, fun s => (h3 s).reader_spec, fun n k hk => abs_le.2 (h4 n k hk)⟩

variable {U : Window} {c : ℝ} {h : Fld U}

theorem good_valid (hU : Bornology.IsBounded (points U)) (hg : Good U c h) {s : List ℕ}
    (hs : s ≠ []) (ha : ActiveNode U c h s) : (nodeWall U c h s).Valid :=
  nodeWall_valid hU s hs ha (hg.jordan ⟨s, hs, ha⟩).1 (hg.jordan ⟨s, hs, ha⟩).2

/-- **The bounded side**, with its datum, for both signs of the step. -/
theorem bounded_side (hU : Bornology.IsBounded (points U)) (hg : Good U c h) {i : ℕ} {t : List ℕ}
    (ha : ActiveNode U c h (i :: t)) :
    (pole ∈ (nodeWall U c h (i :: t)).side .left ∧
      points (sideWindow (nodeWall U c h (i :: t)) .right) = points (nodeState U c h (i :: t)).1 ∧
      nodeShift U c h (i :: t) + (nodeState U c h (i :: t)).2 =
        (nodeWall U c h (i :: t)).datum .right) ∨
    (pole ∉ (nodeWall U c h (i :: t)).side .left ∧
      points (sideWindow (nodeWall U c h (i :: t)) .left) = points (nodeState U c h (i :: t)).1 ∧
      nodeShift U c h (i :: t) + (nodeState U c h (i :: t)).2 =
        (nodeWall U c h (i :: t)).datum .left) := by
  have hW := good_valid hU hg (List.cons_ne_nil i t) ha
  have hT : (nodeWall U c h (i :: t)).loop.trace = frontier (onSphere (nodeState U c h (i :: t)).1) :=
    (hg.jordan ⟨i :: t, List.cons_ne_nil i t, ha⟩).2
  have hq : rationalPoint i ∈ points (nodeState U c h (i :: t)).1 := rationalPoint_mem_cell ha.2
  have hc : IsPreconnected (points (nodeState U c h (i :: t)).1) := by
    change IsPreconnected (points (cell (nodeState U c h t).1 (nodeLayer U c h t) i))
    rw [P202.points_cell ha.2]
    exact isPreconnected_connectedComponentIn
  have hsc := side_cell hW hc hq hT
  have hgap := heightGap_pos
  have hstep := hg.steps t ha.1 i ha.2
  change (nodeState U c h (i :: t)).2 = (nodeState U c h t).2 - 2 * heightGap ∨
    (nodeState U c h (i :: t)).2 = (nodeState U c h t).2 + 2 * heightGap at hstep
  have hlp : (nodeWall U c h (i :: t)).leftPoint =
      if (nodeState U c h t).2 < (nodeState U c h (i :: t)).2 then pole
        else pt (rationalPoint i) := rfl
  have hl : (nodeWall U c h (i :: t)).leftPoint ∈ (nodeWall U c h (i :: t)).left :=
    mem_connectedComponentIn hW.2
  have hsh : nodeShift U c h (i :: t) = integerHeight (nodeWall U c h (i :: t)).level -
      ((nodeState U c h t).2 + (nodeState U c h (i :: t)).2) / 2 := rfl
  rcases hstep with hb | hb
  · right
    rw [ite_eq_right (by linarith)] at hlp
    have he := hsc.2 hlp
    refine ⟨?_, ?_, ?_⟩
    · change pole ∉ (nodeWall U c h (i :: t)).left
      rw [he]
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz
    · rw [P209.points_sideWindow hW]
      change pt ⁻¹' (nodeWall U c h (i :: t)).left = _
      rw [he, preimage_onSphere]
    · rw [hsh, hb]
      simp only [S10.Wall.datum, sideHeight, Side.sign]
      ring
  · left
    rw [ite_eq_left (by linarith)] at hlp
    have he := hsc.1 hlp
    refine ⟨?_, ?_, ?_⟩
    · rw [hlp] at hl
      exact hl
    · rw [P209.points_sideWindow hW]
      change pt ⁻¹' (nodeWall U c h (i :: t)).right = _
      rw [he, preimage_onSphere]
    · rw [hsh, hb]
      simp only [S10.Wall.datum, sideHeight, Side.sign]
      ring

theorem mass_asTest {φ : PlaneTest} (hφ : tsupport φ ⊆ points U) :
    ∫ z, asTest U φ z = mass φ := by
  rw [Lib.N2_3.coe_asTest φ hφ]; rfl

/-- **The splitting of the layer character at an active node.** -/
theorem node_split (hU : Bornology.IsBounded (points U)) (hg : Good U c h) {i : ℕ} {t : List ℕ}
    (ha : ActiveNode U c h (i :: t)) {φ ψ : PlaneTest}
    (hφ : tsupport φ ⊆ points U) (hψ : tsupport ψ ⊆ points U)
    (hL : tsupport φ ⊆ points (sideWindow (nodeWall U c h (i :: t)) .left))
    (hR : tsupport ψ ⊆ points (sideWindow (nodeWall U c h (i :: t)) .right)) :
    cis (nodeShift U c h (i :: t) * mass φ + nodeShift U c h (i :: t) * mass ψ) *
        layerChar U (asTest U φ + asTest U ψ) (generationLayer U c t.length h) =
      if pole ∈ (nodeWall U c h (i :: t)).side .left then
        (cis (nodeShift U c h (i :: t) * mass φ) * sideCharacter .right ψ (nodeWall U c h (i :: t))) *
          layerChar U (asTest U φ) (generationLayer U c t.length h)
      else (sideCharacter .left φ (nodeWall U c h (i :: t)) * cis (nodeShift U c h (i :: t) * mass ψ)) *
          layerChar U (asTest U ψ) (generationLayer U c t.length h) := by
  have hW := good_valid hU hg (List.cons_ne_nil i t) ha
  have hdis := sideWindow_disjoint hW
  obtain ⟨-, hst⟩ := node_index (hg.cells t.length) rfl ha
  have hV : (nodeState U c h (i :: t)).1 = cel (off U (generationLayer U c t.length h)) i :=
    congrArg Prod.fst hst
  have hb : (nodeState U c h (i :: t)).2 = (generationLayer U c t.length h).label i :=
    congrArg Prod.snd hst
  have hB := generationBound_nonneg c t.length
  have eφ : (asTest U φ : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest φ hφ
  have eψ : (asTest U ψ : ℂ → ℝ) = ψ := Lib.N2_3.coe_asTest ψ hψ
  have hcis (x y : ℝ) : cis (x + y) = cis x * cis y := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have zero_off (χ : PlaneTest) {S : Set ℂ} (hs : tsupport χ ⊆ S) {z : ℂ} (hz : z ∉ S) : χ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hs h)
  rcases bounded_side hU hg ha with ⟨hp, hw, hd⟩ | ⟨hp, hw, hd⟩
  · rw [ite_eq_left hp]
    have hw' : points (sideWindow (nodeWall U c h (i :: t)) .right) =
        points (cel (off U (generationLayer U c t.length h)) i) := by rw [hw, hV]
    rw [layerChar_split hU hB (hg.bound t.length) i (asTest U φ) (asTest U ψ)
      (fun z hz => by
        rw [eφ]
        exact zero_off φ hL fun h' => hdis.le_bot ⟨h', hw' ▸ hz⟩)
      (fun z hz => by rw [eψ]; exact zero_off ψ (hw' ▸ hR) hz),
      mass_asTest hψ, eψ, ← hw', ← hb, sideCharacter, ← hd, add_mul, ← cis_mul_charGaussian, hcis]
    ring
  · rw [ite_eq_right hp]
    have hw' : points (sideWindow (nodeWall U c h (i :: t)) .left) =
        points (cel (off U (generationLayer U c t.length h)) i) := by rw [hw, hV]
    rw [add_comm (asTest U φ), layerChar_split hU hB (hg.bound t.length) i (asTest U ψ) (asTest U φ)
      (fun z hz => by
        rw [eψ]
        exact zero_off ψ hR fun h' => hdis.le_bot ⟨hw' ▸ hz, h'⟩)
      (fun z hz => by rw [eφ]; exact zero_off φ (hw' ▸ hL) hz),
      mass_asTest hφ, eφ, ← hw', ← hb, sideCharacter, ← hd, add_mul, ← cis_mul_charGaussian, hcis]
    ring

end CriticalFK.P1165
