import CriticalFK.P357Walls
import CriticalFK.P209Plate

/-! The value of a wall towards its parent, seen from the parent, is the value of the parent. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P357
open S10 P202 P209

section sys
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {P : Wall} (hP : Occurs S P) {t : Side}
include hS

theorem occ_eq {V X : Wall} (hV : Occurs S V) (hX : Occurs S X) (h : V.loop = X.loop) : V = X := by
  obtain ⟨n, hn⟩ := hV
  obtain ⟨m, hm⟩ := hX
  have := hS.2.1 n m V X hn hm h
  subst this
  exact Option.some.inj (hn.symm.trans hm)

include hP

/-- Not both sides of a wall are inner. -/
theorem side_eq {V : Wall} {u v : Side} (hu : Inn S P t V u) (hv : Inn S P t V v) : u = v := by
  by_contra hne
  have hvu : v = u.opp := (side_cases u v).resolve_left fun h => hne h.symm
  subst hvu
  have hPv := valid_of hS hP
  have hVv := valid_of hS hu.1
  obtain ⟨x, hx⟩ := (sides hPv t).connB.nonempty
  have hd := (sides hPv t).disj
  have h1 : x ∉ V.loop.trace := fun h => hd.le_bot ⟨inn_trace hS hP hu h, hx⟩
  rcases ((sides hVv u).union ▸ h1 : x ∈ V.side u ∪ V.side u.opp) with h | h
  · exact hd.le_bot ⟨hu.2.2 h, hx⟩
  · exact hd.le_bot ⟨hv.2.2 h, hx⟩

/-- **A sibling is a child from the outside.** -/
theorem sibling {V X : Wall} {u v : Side} (hV : Edge S P t V u) (hX : Edge S P t X v) (hne : V.loop ≠ X.loop) :
    Edge S V u.opp X v := by
  have hPv := valid_of hS hP
  have hVv := valid_of hS hV.1.1
  have hXv := valid_of hS hX.1.1
  have hVs := sides hVv u
  have hXs := sides hXv v
  have hsubV : V.side u ⊆ hol S P t := fun x hx => ⟨V, u, hV.1, hx⟩
  have hsubX : X.side v ⊆ hol S P t := fun x hx => ⟨X, v, hX.1, hx⟩
  have hXV : Disjoint X.loop.trace V.loop.trace := disj_of hS hX.1.1 hV.1.1 (Ne.symm hne)
  have h1 : X.side v ⊆ V.side u.opp := by
    have hd : Disjoint (X.side v) V.loop.trace := (hV.2.symm.mono_left hsubX)
    refine (hVs.side_of hXs.connA.isPreconnected hd).resolve_left fun h => ?_
    obtain ⟨x, hx⟩ := (trace_connected hXv).nonempty
    have h2 : x ∈ closure (V.side u) := closure_mono h (hXs.clA hx)
    rw [hVs.closureA] at h2
    rcases h2 with h2 | h2
    · exact hX.2.le_bot ⟨hx, hsubV h2⟩
    · exact hXV.le_bot ⟨hx, h2⟩
  refine ⟨⟨hX.1.1, Ne.symm hne, h1⟩, ?_⟩
  rw [disjoint_left]
  rintro x hx ⟨Y, w, ⟨hY, hYV, hYs⟩, hxY⟩
  have hYv := valid_of hS hY
  have hYs' := sides hYv w
  have hVdY : Disjoint (V.side u) (Y.side w) := hVs.disj.mono_right hYs
  by_cases hYP : Y.loop = P.loop
  · obtain rfl := occ_eq hS hY hP hYP
    have hxP : x ∈ Y.side t := inn_trace hS hP hX.1 hx
    have hwt : w = t := by
      rcases side_cases t w with h | h
      · exact h
      · subst h; exact ((sides hPv t).disj.le_bot ⟨hxP, hxY⟩).elim
    subst hwt
    obtain ⟨y, hy⟩ := hVs.connA.nonempty
    exact hVdY.le_bot ⟨hy, hV.1.2.2 hy⟩
  have hPY : Disjoint P.loop.trace Y.loop.trace := disj_of hS hP hY (Ne.symm hYP)
  have hxP : x ∈ P.side t := inn_trace hS hP hX.1 hx
  have hnot : ¬ Y.side w ⊆ P.side t := fun h => hX.2.le_bot ⟨hx, Y, w, ⟨hY, hYP, h⟩, hxY⟩
  have hin : P.loop.trace ⊆ Y.side w := by
    refine (hYs'.side_of (trace_connected hPv).isPreconnected hPY).resolve_right fun h => hnot ?_
    exact sub_side hPv hYs'.connA.isPreconnected (hYs'.disj.mono_right h) ⟨x, hxY, hxP⟩
  have hVY : V.side u ⊆ Y.side w.opp := by
    rw [sub_iff hYv (side_open hVv u), opp_opp]; exact hVdY
  have hop : Y.side w.opp ⊆ P.side t := by
    obtain ⟨y, hy⟩ := hVs.connA.nonempty
    exact sub_side hPv hYs'.connB.isPreconnected (hYs'.disj.symm.mono_right hin) ⟨y, hVY hy, hV.1.2.2 hy⟩
  have hYi : Inn S P t Y w.opp := ⟨hY, hYP, hop⟩
  obtain ⟨y, hy⟩ := (trace_connected hVv).nonempty
  have h2 : y ∈ closure (Y.side w.opp) := closure_mono hVY (hVs.clA hy)
  rw [hYs'.symm.closureA] at h2
  rcases h2 with h2 | h2
  · exact hV.2.le_bot ⟨hy, Y, _, hYi, h2⟩
  · exact (disj_of hS hV.1.1 hY (Ne.symm hYV)).le_bot ⟨hy, h2⟩
end sys

theorem datum_opp (V : Wall) (u : Side) : V.datum u = V.datum u.opp + g2 ∨ V.datum u = V.datum u.opp - g2 := by
  unfold Wall.datum sideHeight g2
  cases u <;> simp only [Side.opp, Side.sign] <;> [right; left] <;> ring

section field
variable {J : AuxiliaryField} (hJ : Nice J) {p : Bool} (hM : More p J) {P : Wall} (hP : Occurs (walls p J) P) {t : Side}
include hJ hP

omit hJ hP in
theorem gap_add (J : AuxiliaryField) (P V X : Wall) : P209.gap J P X = P209.gap J P V + P209.gap J V X := by
  unfold P209.gap; ring

/-- A child whose label is given. -/
theorem child_label {i : ℕ} (hi : CellIndex (sideWindow P t) (lyr J P t) i) :
    ∃ X v, Edge (walls p J) P t X v ∧ X.datum v + P209.gap J P X = (lyr J P t).label i := by
  have h1 : rationalPoint i ∈ points (cell (sideWindow P t) (lyr J P t) i) := by
    rw [P201.cell_eq]
    exact P201.mem_cel.2 ⟨((P201.cellIndex_iff _ _ _).1 hi).1, P201.ix_rat ((P201.cellIndex_iff _ _ _).1 hi),
      (P201.cellIndex_iff _ _ _).1 hi⟩
  have h2 : pt (rationalPoint i) ∈ hol (walls p J) P t := by
    have h := cell_le _ _ _ h1
    have h' : rationalPoint i ∈ points (offL (sideWindow P t) (lyr J P t)) := h
    rwa [points_off hJ hP] at h'
  obtain ⟨V, u, hV, hz⟩ := h2
  obtain ⟨X, v, hX, hs⟩ := exists_edge (hJ.valid p) hP hV
  exact ⟨X, v, hX, by rw [← label_edge hJ hP t hX (hs hz), layerMean_of_mem h1]⟩

include hM

/-- **The sign rule.** -/
theorem sign_rule (hs : pole ∉ P.side t) {V : Wall} {u : Side} (hV : Edge (walls p J) P t V u) :
    P209.gap J P V = P.datum t - V.datum u.opp := by
  have hS := hJ.valid p
  have h0 := g2_pos
  obtain ⟨⟨i, hi, hi'⟩, j, hj, hj'⟩ := hM.both P hP t hs
  rw [first_eq] at hi hi' hj hj'
  obtain ⟨X, v, hX, hXl⟩ := child_label hJ hP hi
  obtain ⟨Y, w, hY, hYl⟩ := child_label hJ hP hj
  rw [show (lyr J P t).label i = P.datum t - g2 from hi'] at hXl
  rw [show (lyr J P t).label j = P.datum t + g2 from hj'] at hYl
  -- the label of a sibling, seen from `V`
  have key : ∀ {X : Wall} {v : Side}, Edge (walls p J) P t X v → V.loop ≠ X.loop →
      X.datum v + P209.gap J P X = V.datum u.opp + P209.gap J P V - g2 ∨
        X.datum v + P209.gap J P X = V.datum u.opp + P209.gap J P V + g2 := by
    intro X v hX hne
    have he := sibling hS hP hV hX hne
    obtain ⟨z, hz⟩ : ∃ z : ℂ, pt z ∈ X.side v := by
      obtain ⟨n, hn⟩ := exists_rp (side_open (valid_of hS hX.1.1) v) (sides (valid_of hS hX.1.1) v).connA.nonempty
      exact ⟨_, hn⟩
    have h1 := label_edge hJ hV.1.1 u.opp he hz
    have h2 := label_values hJ hV.1.1 u.opp (z := z) ⟨X, v, he.1, hz⟩
    rw [h1] at h2
    rw [gap_add J P V X]
    unfold g2
    rcases h2 with h2 | h2
    · left; linarith
    · right; linarith
  have hd := datum_opp V u
  have same : ∀ {X : Wall} {v : Side}, Edge (walls p J) P t X v → V.loop = X.loop →
      X.datum v + P209.gap J P X = V.datum u + P209.gap J P V := by
    intro X v hX he
    obtain rfl := occ_eq hS hV.1.1 hX.1.1 he
    rw [side_eq hS hP hV.1 hX.1]
  have fin : ∀ {X : Wall} {v : Side}, Edge (walls p J) P t X v →
      X.datum v + P209.gap J P X = V.datum u.opp + P209.gap J P V - g2 ∨
        X.datum v + P209.gap J P X = V.datum u.opp + P209.gap J P V + g2 := by
    intro X v hX
    by_cases he : V.loop = X.loop
    · rw [same hX he]
      rcases hd with h | h
      · right; linarith
      · left; linarith
    · exact key hX he
  rcases fin hX with a | a <;> rcases fin hY with b | b <;> linarith
end field

end CriticalFK.P357
