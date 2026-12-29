import CriticalFK.P209Nice
import CriticalFK.P209LiftLoc
import CriticalFK.P205Palm

/-! P209: the pieces behind the children of a wall are the cells of its first layer, and the label of a
piece is read at the loop of the child. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- A fixed test of mass one. -/
def one0 : PlaneTest := Classical.choose P205.exists_unit
theorem mass_one0 : mass one0 = 1 := Classical.choose_spec P205.exists_unit

/-- The difference of the lifts at two walls. -/
def gap (J : AuxiliaryField) (P V : Wall) : ℝ := liftAtWall J P one0 - liftAtWall J V one0

theorem real_lifts {J : AuxiliaryField} {h k : PlaneField} (hh : IsRealLift J h) (hk : IsRealLift J k) :
    ∃ j : ℤ, ∀ φ : PlaneTest, h φ = k φ + (j * commonPeriod) * mass φ := by
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.1 (hk.trans hh.symm)
  exact ⟨j, fun φ => by rw [hj, Lib.N21_2.shift_apply]⟩

section
variable {J : AuxiliaryField} (hJ : Nice J) {p q : Bool} {P V : Wall} (hP : Occurs (walls p J) P)
  (hV : Occurs (walls q J) V)
include hJ hP hV

theorem gap_spec : (∃ j : ℤ, gap J P V = j * commonPeriod) ∧
    ∀ φ : PlaneTest, liftAtWall J P φ = liftAtWall J V φ + gap J P V * mass φ := by
  obtain ⟨j, hj⟩ := real_lifts (hJ.lift p P hP).1 (hJ.lift q V hV).1
  have h : gap J P V = j * commonPeriod := by
    unfold gap; rw [hj one0, mass_one0]; ring
  exact ⟨⟨j, h⟩, fun φ => by rw [h]; exact hj φ⟩

/-- The actual level of the statement. -/
theorem level_gap (s : Side) :
    sideHeight (actualLevel (liftAtWall J P) V) s = V.datum s + gap J P V := by
  have h := (P205.actualLevel_eq (valid_of (hJ.valid q) hV) (hJ.lift p P hP).1 (hJ.lift q V hV) mass_one0).2
  rw [h]
  unfold gap Wall.datum sideHeight
  ring

/-- The gap is seen outside. -/
theorem gap_local {J' : AuxiliaryField} (hJ' : Nice J') {P' V' : Wall} (hP' : Occurs (walls p J') P')
    (hV' : Occurs (walls q J') V') (hPP : SameWall P P') (hVV : SameWall V V') {U : Window}
    (hU : P.loop.trace ⊆ onSphere U) (hU' : V.loop.trace ⊆ onSphere U) (hl : localField U J = localField U J') :
    gap J P V = gap J' P' V' := by
  have hPv := valid_of (hJ.valid p) hP
  have hVv := valid_of (hJ.valid q) hV
  have hne : (points U).Nonempty := by
    obtain ⟨x, hx⟩ := (simple_trace_nontrivial hPv.1).nonempty
    obtain ⟨z, hz, -⟩ := hU hx
    exact ⟨z, hz⟩
  obtain ⟨χ, h1, h2⟩ := exists_unit_test hne
  have k1 : LiftAtWall J' P (liftAtWall J' P) := by
    have h := hJ'.lift p P' hP'
    simpa only [LiftAtWall, P208.sameWall_liftAtWall hPP, P208.sameWall_sideChart hPP, P208.sameWall_datum hPP] using h
  have k2 : LiftAtWall J' V (liftAtWall J' V) := by
    have h := hJ'.lift q V' hV'
    simpa only [LiftAtWall, P208.sameWall_liftAtWall hVV, P208.sameWall_sideChart hVV, P208.sameWall_datum hVV] using h
  have a1 := lift_local hPv (hJ.lift p P hP) k1 hU hl χ h2
  have a2 := lift_local hVv (hJ.lift q V hV) k2 hU' hl χ h2
  have b1 := (gap_spec hJ hP hV).2 χ
  have b2 := (gap_spec hJ' hP' hV').2 χ
  rw [← P208.sameWall_liftAtWall hPP J'] at b2
  rw [← P208.sameWall_liftAtWall hVV J'] at b2
  have h3 : mass χ = 1 := h1
  rw [h3, mul_one] at b1 b2
  rw [a1, a2] at b1
  linarith
end

section
variable {J : AuxiliaryField} (hJ : Nice J) {p : Bool} {P : Wall} (hP : Occurs (walls p J) P) (t : Side)
include hJ hP

theorem mem_side {z : ℂ} : z ∈ points (sideWindow P t) ↔ pt z ∈ P.side t := by
  rw [points_sideWindow (valid_of (hJ.valid p) hP) t]; rfl

theorem mem_trace {z : ℂ} : z ∈ (lyr J P t).trace ↔ pt z ∈ closure (P.side t) \ hol (walls p J) P t := by
  rw [← sideCarpet_eq (hJ.valid p) hP]
  have h := hJ.carpet p P hP t
  constructor
  · intro hz
    have h1 : pt z ∈ sideCarpet (walls p J) P t \ {pole} := h ▸ mem_image_of_mem pt hz
    exact h1.1
  · intro hz
    have h1 : pt z ∈ pt '' (lyr J P t).trace := by rw [h]; exact ⟨hz, OnePoint.coe_ne_infty z⟩
    exact (hcoe.injective.mem_set_image).1 h1

/-- The complement of the layer is the union of the pieces. -/
theorem points_off : points (offL (sideWindow P t) (lyr J P t)) = pt ⁻¹' hol (walls p J) P t := by
  ext z
  rw [points_offL, Set.mem_sdiff, mem_side hJ hP, mem_trace hJ hP]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨subset_closure h1, h3⟩
  · intro h
    exact ⟨hol_sub h, fun h2 => h2.2 h⟩

theorem cell_edge {V : Wall} {u : Side} (hV : Edge (walls p J) P t V u) {z : ℂ} (hz : pt z ∈ V.side u) :
    ∃ i, CellIndex (sideWindow P t) (lyr J P t) i ∧ cell (sideWindow P t) (lyr J P t) i = sideWindow V u ∧
      z ∈ points (cell (sideWindow P t) (lyr J P t) i) := by
  have hVv := valid_of (hJ.valid p) hV.1.1
  have hoff := points_off hJ hP t
  have hz1 : z ∈ points (sideWindow P t) \ (lyr J P t).trace := by
    rw [← points_offL, hoff]; exact ⟨V, u, hV.1, hz⟩
  obtain ⟨i, hi⟩ := exists_cell hz1
  have hidx := index_of_mem hi
  refine ⟨i, hidx, TopologicalSpace.Opens.ext ?_, hi⟩
  show points _ = points _
  have e1 : points (cell (sideWindow P t) (lyr J P t) i) = connectedComponentIn (pt ⁻¹' hol (walls p J) P t) z := by
    have h1 := points_cell hidx
    rw [h1] at hi ⊢
    rw [connectedComponentIn_eq hi, ← points_offL, hoff]
  rw [e1, points_sideWindow hVv u]
  refine Subset.antisymm ?_ ?_
  · intro w hw
    have hc : IsPreconnected (pt '' connectedComponentIn (pt ⁻¹' hol (walls p J) P t) z) :=
      isPreconnected_connectedComponentIn.image _ hcoe.continuous.continuousOn
    refine sub_side hVv hc ?_ ⟨pt z, mem_image_of_mem pt (mem_connectedComponentIn ⟨V, u, hV.1, hz⟩), hz⟩
      (mem_image_of_mem pt hw)
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ h3
    exact hV.2.le_bot ⟨h3, show y ∈ pt ⁻¹' hol (walls p J) P t from connectedComponentIn_subset _ _ hy⟩
  · have h2 : pt ⁻¹' V.side u = connectedComponentIn (pt ⁻¹' V.loop.trace)ᶜ z := by
      rw [← points_sideWindow hVv u, sideWindow_eq hVv hz, points_component]
      exact comp_plane (isClosed_trace _) z
    refine IsPreconnected.subset_connectedComponentIn (x := z) ?_ hz fun w hw => ⟨V, u, hV.1, hw⟩
    rw [h2]; exact isPreconnected_connectedComponentIn

/-- **The label of a piece.** -/
theorem label_edge {V : Wall} {u : Side} (hV : Edge (walls p J) P t V u) {z : ℂ} (hz : pt z ∈ V.side u) :
    layerMean (sideWindow P t) (lyr J P t) z = V.datum u + gap J P V := by
  obtain ⟨i, h1, h2, h3⟩ := cell_edge hJ hP t hV hz
  rw [layerMean_of_mem h3]
  have hs := hJ.side p V hV.1.1 u
  have h4 := (hJ.side p P hP t).read i h1 (h2 ▸ hs.tame)
  rw [h2] at h4
  exact reads_unique h4 (reads_shift hs.tame (fun φ _ => (gap_spec hJ hP hV.1.1).2 φ) hs.self)

theorem label_values {z : ℂ} (hz : pt z ∈ hol (walls p J) P t) :
    layerMean (sideWindow P t) (lyr J P t) z = P.datum t - 2 * heightGap ∨
      layerMean (sideWindow P t) (lyr J P t) z = P.datum t + 2 * heightGap := by
  have hz1 : z ∈ points (sideWindow P t) \ (lyr J P t).trace := by
    rw [← points_offL, points_off hJ hP]; exact hz
  obtain ⟨i, hi⟩ := exists_cell hz1
  rw [layerMean_of_mem hi]
  exact (hJ.side p P hP t).label i (index_of_mem hi)

theorem mean_off {z : ℂ} (hz : pt z ∉ hol (walls p J) P t) : layerMean (sideWindow P t) (lyr J P t) z = 0 := by
  refine layerMean_of_notMem fun n hn => hz ?_
  have h : z ∈ points (offL (sideWindow P t) (lyr J P t)) := cell_le _ _ _ hn
  rwa [points_off hJ hP] at h
end

section
variable {J J' : AuxiliaryField} (hJ : Nice J) (hJ' : Nice J') {p : Bool} {P P' : Wall} (hP : Occurs (walls p J) P)
  (hP' : Occurs (walls p J') P') (hPP : SameWall P P') {t : Side} {U : Window} {K : Set Sph}
  (hS : SameIn (onSphere U) (walls p J) (walls p J')) (hl : localField U J = localField U J')
  (hO : ∀ p, Off K (onSphere U) (walls p J)) (hO' : ∀ p, Off K (onSphere U) (walls p J'))
  (hK : K ⊆ hol (walls p J) P t)
include hJ hJ' hP hP' hPP hS hl hO hO' hK

/-- **The layer outside.** The field off a compact set in the pieces determines the means of the pieces. -/
theorem mean_local (z : ℂ) : layerMean (sideWindow P t) (lyr J P t) z = layerMean (sideWindow P' t) (lyr J' P' t) z := by
  have h0 := keep_hol (hJ.valid p) (hJ'.valid p) hP hP' hPP hS (hO p) (hO' p) hK
  by_cases hz : pt z ∈ hol (walls p J) P t
  · obtain ⟨V₀, u₀, hV₀, hz₀⟩ := id hz
    obtain ⟨V, u, hV, hsub⟩ := exists_edge (hJ.valid p) hP hV₀
    have hzV := hsub hz₀
    obtain ⟨h1, V', hVV, hV'⟩ := keep_edge (hJ.valid p) (hJ'.valid p) hP hP' hPP hS (hO p) (hO' p) hK hV
    rw [label_edge hJ hP t hV hzV, label_edge hJ' hP' t hV' (same_side hVV u ▸ hzV), P208.sameWall_datum hVV]
    congr 1
    have hPK : P.loop.trace ⊆ onSphere U := hO p P hP
      (((side_disj (valid_of (hJ.valid p) hP) t).mono_left (hK.trans hol_sub)).symm)
    exact gap_local hJ hP hV.1.1 hJ' hP' hV'.1.1 hPP hVV hPK h1 hl
  · rw [mean_off hJ hP t hz, mean_off hJ' hP' t (h0 ▸ hz)]
end

end CriticalFK.P209
