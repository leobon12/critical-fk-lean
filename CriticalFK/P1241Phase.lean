import CriticalFK.P1241Mass

/-! P1241: the finite identity between the phase of the field and the phases of the loops. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P38 P201 P203 P1084 P1165 P1166
variable {U : Window} {c : ℝ} {h : Fld U}

/-- Loops above the counted one push the exterior the other way. -/
def flip (s u : List ℕ) : ℝ := if u <:+ s then -1 else 1

/-- Datum of the side which carries the test. -/
theorem datum_side (hU : Bornology.IsBounded (points U)) (hg : Good U c h) {i : ℕ} {t : List ℕ}
    (ha : ActiveNode U c h (i :: t)) {χ : PlaneTest} {s : Side}
    (hs : tsupport χ ⊆ points (sideWindow (nodeWall U c h (i :: t)) s)) :
    (nodeShift U c h (i :: t) + (nodeState U c h t).2) * mass χ +
        2 * heightGap * sg (pos U c h (i :: t)) * cellMass U c h χ (i :: t) =
      (nodeWall U c h (i :: t)).datum s * mass χ := by
  have hW := good_valid hU hg (List.cons_ne_nil i t) ha
  have h1 := wall_side hU hg ha
  have hd := sideWindow_disjoint hW
  have hsh : nodeShift U c h (i :: t) = integerHeight (nodeWall U c h (i :: t)).level -
      ((nodeState U c h t).2 + (nodeState U c h (i :: t)).2) / 2 := rfl
  rw [height_step hg ha] at hsh
  have full {S : Set ℂ} (hS : tsupport χ ⊆ S) : ∫ z in S, χ z = mass χ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => test_off hS hz
  have none' {S S' : Set ℂ} (hS : tsupport χ ⊆ S) (hm : MeasurableSet S') (hd : Disjoint S S') :
      ∫ z in S', χ z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => test_off hS fun h' => hd.le_bot ⟨h', hz⟩
  have hV := measurableSet_cell (U := U) (c := c) (h := h) (i :: t)
  have hcell {r : Side} (hr : (nodeWall U c h (i :: t)).side r =
      onSphere (nodeState U c h (i :: t)).1) :
      points (sideWindow (nodeWall U c h (i :: t)) r) = points (nodeState U c h (i :: t)).1 := by
    rw [P209.points_sideWindow hW, hr, preimage_onSphere]
  cases hp : pos U c h (i :: t)
  · have hc := hcell (h1.2 hp)
    rw [hp] at hsh
    cases s
    · rw [hc] at hs
      rw [cellMass, full hs, hsh]
      simp only [S10.Wall.datum, sideHeight, Side.sign, sg, Bool.false_eq_true, ite_false]
      ring
    · rw [hc] at hd
      rw [cellMass, none' hs hV hd.symm, hsh]
      simp only [S10.Wall.datum, sideHeight, Side.sign, sg, Bool.false_eq_true, ite_false]
      ring
  · have hc := hcell (h1.1 hp)
    rw [hp] at hsh
    cases s
    · rw [hc] at hd
      rw [cellMass, none' hs hV hd, hsh]
      simp only [S10.Wall.datum, sideHeight, Side.sign, sg, ite_true]
      ring
    · rw [hc] at hs
      rw [cellMass, full hs, hsh]
      simp only [S10.Wall.datum, sideHeight, Side.sign, sg, ite_true]
      ring

/-- **The finite identity.** The left side tends to the normalised evaluation of the field, the
right side only reads the datum, the unsigned loops and the signs of the other loops. -/
theorem finite_identity (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) {i : ℕ}
    {t : List ℕ} (ha : ActiveNode U c h (i :: t)) {χ : PlaneTest} {s : Side}
    (hχ : tsupport χ ⊆ points U)
    (hs : tsupport χ ⊆ points (sideWindow (nodeWall U c h (i :: t)) s))
    {F : Finset (List ℕ)} (hF : anc (i :: t) ⊆ F) :
    nodeShift U c h (i :: t) * mass χ + c * mass χ + ∑ u ∈ F, nodeTerm U c h χ u =
      (nodeWall U c h (i :: t)).datum s * mass χ + ∑ u ∈ F.erase (i :: t),
        if u ≠ [] ∧ ActiveNode U c h u then sg (pos U c h u) * (2 * heightGap * flip (i :: t) u *
          awayMass χ (nodeWall U c h u).loop (nodeWall U c h (i :: t)).loop) else 0 := by
  have hn := List.cons_ne_nil i t
  have hself : i :: t ∈ F := hF (by rw [anc]; exact Finset.mem_insert_self _ _)
  have hsub : anc t ⊆ F.erase (i :: t) := fun u hu => by
    refine Finset.mem_erase.2 ⟨fun e => cons_notMem_anc i t (e ▸ hu), hF ?_⟩
    rw [anc]; exact Finset.mem_insert_of_mem hu
  have hterm (u : List ℕ) (hu : u ∈ F.erase (i :: t)) :
      (if u ≠ [] ∧ ActiveNode U c h u then sg (pos U c h u) * (2 * heightGap * flip (i :: t) u *
          awayMass χ (nodeWall U c h u).loop (nodeWall U c h (i :: t)).loop) else 0) =
        nodeTerm U c h χ u -
          if u ∈ anc t then 2 * heightGap * sg (pos U c h u) * mass χ else 0 := by
    have hne := (Finset.mem_erase.1 hu).1
    have hiff : u ∈ anc t ↔ u ≠ [] ∧ u <:+ i :: t := by
      rw [mem_anc, List.suffix_cons_iff]
      exact and_congr_right fun _ => (or_iff_right hne).symm
    unfold nodeTerm flip
    by_cases h1 : u ≠ [] ∧ ActiveNode U c h u
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : u <:+ i :: t
      · rw [ite_eq_left h2, ite_eq_left (hiff.2 ⟨h1.1, h2⟩),
          awayMass_above hU hf hχ hn ha h1.1 h1.2 h2 hne]
        ring
      · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (hiff.1 h3).2,
          awayMass_off hU hf χ hn ha h1.1 h1.2 h2]
        ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right, sub_zero]
      intro h3
      have h4 := hiff.1 h3
      exact h1 ⟨h4.1, active_suffix h4.2 ha⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hsub, ← Finset.sum_mul, height_sum hf.good ha.1,
    ← Finset.add_sum_erase _ _ hself, ← datum_side hU hf.good ha hs]
  have h1 : nodeTerm U c h χ (i :: t) =
      2 * heightGap * sg (pos U c h (i :: t)) * cellMass U c h χ (i :: t) :=
    ite_eq_left ⟨hn, ha⟩
  rw [h1]
  ring

end CriticalFK.P1241
