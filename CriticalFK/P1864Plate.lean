import CriticalFK.P1864Facts
import CriticalFK.P357Sign
import CriticalFK.P231Cells

/-! P1864: the full layer of a caller, described by the walls inside (`Plate`): off the layer lie the walls strictly inside, and the label
on the outermost wall around a point is given by the side of the wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 P202 P209

/-- The sign of a side as a label. -/
def lift2 (m : ℝ) (u : Side) : ℝ := m * heightGap + u.sign * (2 * heightGap)

/-- The side u of V lies strictly inside D. -/
def InD (J : AuxiliaryField) (D : Window) (V : Wall) (u : Side) : Prop :=
  Occurs (walls false J) V ∧ points (sideWindow V u) ⊆ points D ∧ points (sideWindow V u) ≠ points D

/-- The full layer A of the window D with mean m, seen from the walls. -/
structure Plate (J : AuxiliaryField) (D : Window) (m : ℝ) (A : Layer) : Prop where
  off : ∀ V u, InD J D V u → ∀ z ∈ points (sideWindow V u), z ∉ A.trace
  val : ∀ z ∈ points D, z ∉ A.trace → ∃ V u, InD J D V u ∧ z ∈ points (sideWindow V u) ∧
    (∀ V' u', InD J D V' u' → z ∈ points (sideWindow V' u') → points (sideWindow V' u') ⊆ points (sideWindow V u)) ∧
    layerMean D A z = lift2 m u

theorem datum_sign (V : Wall) (u : Side) : V.datum u = V.datum u.opp + u.sign * (2 * heightGap) := by
  unfold Wall.datum sideHeight
  cases u <;> simp only [Side.opp, Side.sign] <;> ring

section
variable {J : AuxiliaryField} (hJ : Nice J) {P : Wall} (hP : Occurs (walls false J) P) {t : Side}
include hJ hP

/-- A side in the plane determines the side on the sphere. -/
theorem side_sub {V : Wall} (hV : Occurs (walls false J) V) {u : Side} :
    points (sideWindow V u) ⊆ points (sideWindow P t) ↔ V.side u ⊆ P.side t := by
  have hPv := valid_of (hJ.valid false) hP
  have hVv := valid_of (hJ.valid false) hV
  rw [points_sideWindow hPv, points_sideWindow hVv]
  refine ⟨fun h x hx => ?_, fun h => preimage_mono h⟩
  cases x using OnePoint.rec with
  | coe z => exact h hx
  | infty =>
    by_contra hn
    have h1 : pole ∈ P.side t.opp := by
      have h2 : pole ∉ P.loop.trace := hJ.noPole false P hP
      exact (((sides hPv t).union ▸ h2 : pole ∈ P.side t ∪ P.side t.opp)).resolve_left hn
    obtain ⟨_, ⟨a, b⟩, z, rfl⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) OnePoint.infty) _
      ((side_open hVv u).inter (side_open hPv t.opp)) ⟨hx, h1⟩
    exact (sides hPv t).disj.le_bot ⟨h a, b⟩

theorem side_ne {V : Wall} (hV : Occurs (walls false J) V) {u : Side} (hs : V.side u ⊆ P.side t) :
    points (sideWindow V u) ≠ points (sideWindow P t) ↔ V.loop ≠ P.loop := by
  have hS := hJ.valid false
  have hPv := valid_of hS hP
  have hVv := valid_of hS hV
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    have h1 : P.side t ⊆ V.side u := (side_sub hJ hV hP).1 h.symm.subset
    obtain ⟨x, hx⟩ := (trace_connected hVv).nonempty
    have h2 : x ∈ closure (P.side t) := closure_mono hs ((sides hVv u).clA hx)
    rw [(sides hPv t).closureA] at h2
    rcases h2 with h2 | h2
    · exact (side_disj hVv u).le_bot ⟨h1 h2, hx⟩
    · exact (disj_of hS hV hP hne).le_bot ⟨hx, h2⟩
  · obtain rfl := P357.occ_eq hS hV hP h
    rcases side_cases u t with rfl | rfl
    · rfl
    · obtain ⟨x, hx⟩ := (sides hVv u).connA.nonempty
      exact ((sides hVv u).disj.le_bot ⟨hx, hs hx⟩).elim

theorem inD_iff {V : Wall} {u : Side} : InD J (sideWindow P t) V u ↔ Inn (walls false J) P t V u := by
  constructor
  · rintro ⟨a, b, c⟩
    have h := (side_sub hJ hP a).1 b
    exact ⟨a, (side_ne hJ hP a h).1 c, h⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, (side_sub hJ hP a).2 c, (side_ne hJ hP a c).2 b⟩

/-- **The sign rule** where both labels occur; the side may contain the pole. -/
theorem sign_both (hB : BothM (sideWindow P t) (lyr J P t) (P.datum t)) {V : Wall} {u : Side} (hV : Edge (walls false J) P t V u) :
    P209.gap J P V = P.datum t - V.datum u.opp := by
  have hS := hJ.valid false
  have h0 := heightGap_pos
  have hoff := points_off hJ hP t
  have ch : ∀ v, (∃ z ∈ points (sideWindow P t), z ∉ (lyr J P t).trace ∧ layerMean (sideWindow P t) (lyr J P t) z = v) →
      ∃ X w, Edge (walls false J) P t X w ∧ X.datum w + P209.gap J P X = v := by
    rintro v ⟨z, a, b, c⟩
    have h : z ∈ points (offL (sideWindow P t) (lyr J P t)) := by rw [points_offL]; exact ⟨a, b⟩
    rw [hoff] at h
    obtain ⟨V, u, hV, hz⟩ := h
    obtain ⟨X, w, hX, hs⟩ := exists_edge hS hP hV
    exact ⟨X, w, hX, by rw [← label_edge hJ hP t hX (hs hz), c]⟩
  obtain ⟨X, v, hX, hXl⟩ := ch _ hB.1
  obtain ⟨Y, w, hY, hYl⟩ := ch _ hB.2
  have key : ∀ {X : Wall} {v : Side}, Edge (walls false J) P t X v → V.loop ≠ X.loop →
      X.datum v + P209.gap J P X = V.datum u.opp + P209.gap J P V - 2 * heightGap ∨
        X.datum v + P209.gap J P X = V.datum u.opp + P209.gap J P V + 2 * heightGap := by
    intro X v hX hne
    have he := P357.sibling hS hP hV hX hne
    obtain ⟨z, hz⟩ : ∃ z : ℂ, pt z ∈ X.side v := by
      obtain ⟨n, hn⟩ := exists_rp (side_open (valid_of hS hX.1.1) v) (sides (valid_of hS hX.1.1) v).connA.nonempty
      exact ⟨_, hn⟩
    have h1 := label_edge hJ hV.1.1 u.opp he hz
    have h2 := label_values hJ hV.1.1 u.opp (z := z) ⟨X, v, he.1, hz⟩
    rw [h1] at h2
    rw [P357.gap_add J P V X]
    rcases h2 with h2 | h2
    · left; linarith
    · right; linarith
  have fin : ∀ {X : Wall} {v : Side}, Edge (walls false J) P t X v →
      X.datum v + P209.gap J P X = V.datum u.opp + P209.gap J P V - 2 * heightGap ∨
        X.datum v + P209.gap J P X = V.datum u.opp + P209.gap J P V + 2 * heightGap := by
    intro X v hX
    by_cases he : V.loop = X.loop
    · obtain rfl := P357.occ_eq hS hV.1.1 hX.1.1 he
      rw [← P357.side_eq hS hP hV.1 hX.1, datum_sign V u]
      cases u <;> simp only [Side.sign]
      · left; ring
      · right; ring
    · exact key hX he
  rcases fin hX with a | a <;> rcases fin hY with b | b <;> linarith

/-- **The plate of a window D inside a side.** -/
theorem plate_core (hB : BothM (sideWindow P t) (lyr J P t) (P.datum t)) {D : Window} {m κ : ℝ} {g : PlaneField}
    (hr : ReadsAll D m g) (hg : ∀ φ : PlaneTest, g φ = liftAtWall J P φ + κ * mass φ) (hm : m * heightGap = P.datum t + κ)
    (_ : points D ⊆ points (sideWindow P t))
    (hoff : ∀ z ∈ points D, z ∈ (fullLayer D m (restrictField D g)).trace ↔ pt z ∉ hol (walls false J) P t)
    (hin : ∀ X v, Edge (walls false J) P t X v → ∀ z ∈ points D, pt z ∈ X.side v → InD J D X v)
    (hI : ∀ V u, InD J D V u → Inn (walls false J) P t V u) : Plate J D m (fullLayer D m (restrictField D g)) := by
  have hS := hJ.valid false
  set A := fullLayer D m (restrictField D g) with hA
  refine ⟨fun V u hV z hz h => ?_, fun z hz h => ?_⟩
  · refine (hoff z (hV.2.1 hz)).1 h ⟨V, u, hI V u hV, ?_⟩
    rwa [points_sideWindow (valid_of hS hV.1)] at hz
  have h1 : pt z ∈ hol (walls false J) P t := by by_contra hn; exact h ((hoff z hz).2 hn)
  obtain ⟨V, u, hV, hzV⟩ := h1
  obtain ⟨X, v, hX, hs⟩ := exists_edge hS hP hV
  have hzX := hs hzV
  have hXv := valid_of hS hX.1.1
  have hXD := hin X v hX z hz hzX
  have hzX' : z ∈ points (sideWindow X v) := by rw [points_sideWindow hXv]; exact hzX
  refine ⟨X, v, hXD, hzX', fun V' u' hV' hz' => ?_, ?_⟩
  · have hVv := valid_of hS hV'.1
    rw [side_sub hJ hX.1.1 hV'.1]
    rw [points_sideWindow hVv] at hz'
    refine sub_side hXv (sides hVv u').connA.isPreconnected ?_ ⟨pt z, hz', hzX⟩
    exact (hX.2.mono_right fun x hx => ⟨V', u', hI V' u' hV', hx⟩).symm
  · obtain ⟨i, hi⟩ := P202.exists_cell (V := D) (A := A) ⟨hz, h⟩
    have hidx := P202.index_of_mem hi
    have hc : points (cell D A i) ⊆ points (offL D A) := P202.cell_le _ _ _
    have hcell : cell D A i = sideWindow X v := by
      refine TopologicalSpace.Opens.ext (Subset.antisymm ?_ ?_)
      · show points (cell D A i) ⊆ points (sideWindow X v)
        rw [points_sideWindow hXv]
        intro w hw
        refine sub_side hXv ((P211.cell_preconn D A i).image _ OnePoint.continuous_coe.continuousOn) ?_
          ⟨pt z, ⟨z, hi, rfl⟩, hzX⟩ ⟨w, hw, rfl⟩
        rw [disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ h3
        have hy' : y ∈ points D ∧ y ∉ A.trace := by have h4 := hc hy; rwa [points_offL] at h4
        refine hX.2.le_bot ⟨h3, ?_⟩
        by_contra hn
        exact hy'.2 ((hoff y hy'.1).2 hn)
      · show points (sideWindow X v) ⊆ points (cell D A i)
        have hconn : IsPreconnected (points (sideWindow X v)) := by
          rcases P220.sideWindow_dirichlet hXv (hJ.noPole false X hX.1.1) v with h | h
          · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
          · exact (P201.dirichlet_iff2.1 h).1.isPreconnected
        have e1 := P202.points_cell hidx
        rw [e1] at hi ⊢
        rw [connectedComponentIn_eq hi]
        refine hconn.subset_connectedComponentIn hzX' fun w hw => ⟨hXD.2.1 hw, fun h3 => ?_⟩
        refine (hoff w (hXD.2.1 hw)).1 h3 ⟨X, v, hX.1, ?_⟩
        rwa [points_sideWindow hXv] at hw
    have hsX := hJ.side false X hX.1.1 v
    have r1 := hr i hidx (hcell ▸ hsX.tame)
    change P209.Reads (cell D A i) g (A.label i) at r1
    rw [hcell] at r1
    have r2 := reads_shift (κ := P209.gap J P X + κ) hsX.tame (k' := g) (fun φ _ => by
      rw [hg, (gap_spec hJ hP hX.1.1).2 φ]; ring) hsX.self
    rw [layerMean_of_mem hi, reads_unique r1 r2, sign_both hJ hP hB hX]
    unfold lift2
    rw [hm, datum_sign X v]; ring
end

end CriticalFK.P1864
