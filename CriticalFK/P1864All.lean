import CriticalFK.P1864Cells
import CriticalFK.P231CallersOf

/-! P1864: the plate of every visited caller (`plates_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 S11 P214 P223 P227 P231 K13 P1832 P1853

/-- The facts depend on the field in the window. -/
theorem facts_congr {D : Window} {m : ℝ} {g g' : PlaneField} (e : restrictField D g = restrictField D g') (h : NodeFacts D m g) : NodeFacts D m g' := by
  obtain ⟨a, b, c, d⟩ := h
  have key : ∀ {E : Window}, E ≤ D → P209.Tame E → ∀ v, P209.Reads E g v → P209.Reads E g' v := fun hE ht v hv => by
    rw [← P209.restrict_read hE ht] at hv ⊢
    rwa [← e]
  refine ⟨e ▸ a, e ▸ b, fun i hi ht => ?_, fun ht => key le_rfl ht _ (d ht)⟩
  have h2 := c i
  rw [e] at h2
  exact key (P202.cell_le' _ _ _) ht _ (h2 hi ht)

/-- What is used of one tour. -/
structure Seen (r : Tour) : Prop where
  nice : P209.Nice (signs r)
  fair : Fair (signs r)
  more : P357.More false (signs r)
  facts : ∀ n, Met r.2.1 n → ∃ g : PlaneField, NodeFacts (caller r.2.1 n).node.domain (caller r.2.1 n).node.mean g ∧
      FieldIs (caller r.2.1 n).node g
  both : ∀ n, Met r.2.1 n → BothM dWin (diskLayer r n) ((caller r.2.1 n).node.mean * heightGap)
  full : ∀ n, Met r.2.1 n → FullIn (quantum r.2.1 n) (caller r.2.1 n).node.domain (diskLayer r n) (nodeLayer r n)
  tame : ∀ n, Met r.2.1 n → Tame (quantum r.2.1 n) (caller r.2.1 n).node.domain

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

theorem seen_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), Seen r := by
  have h1 : U6_1a := P201.U6_1a_new
  have f1 := field_ae hC h6 (ae_fair h1 h6.1 h6.2.1) hΛ hq
  filter_upwards [field_nice hC h6 hΛ hq, f1, field_ae hC h6 (P357.ae_more h1 h6.1 h6.2.1 false) hΛ hq,
    slots_ae meas_facts (fun _ _ h m => facts_null h m) hC h6 hΛ hq, disks_both h6 hq f1, fulls_ae hC h6 hΛ hq, tame_met hC h6 hΛ hq]
    with r a b c d e f g using ⟨a, b, c, d, e, f, g⟩

section
variable {r : Tour} (h : Seen r)
include h

/-- The slot of a side. -/
theorem side_slot {m : ℕ} {t : Side} {V : Wall} (hw : comparisonWalls (signs r) m = some V) (hp : WallParity false V)
    (hr : m = (baseOf r.2).roots 0 ∨ Disjoint (wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0)) (V.side t)) :
    ∃ k, Met r.2.1 k ∧ (caller r.2.1 k).node = swp (signs r) V t [] ∧ (caller r.2.1 k).kind = 0 ∧
      (caller r.2.1 k).interiorSide = decide (t = .left) := by
  have hC : CallerAt K13.depth ((baseOf r.2).scalar 0) ((baseOf r.2).roots 0) m t [] V := ⟨hw, hp, hr, (congrArg HalfNode.present (P223.node_eq (d := K13.depth) (r := (baseOf r.2).roots 0) (s := t) (a := []) hw)).trans rfl⟩
  obtain ⟨k, k1, k2⟩ := exists_slot hC
  obtain ⟨m', t', a', V', hC', e'⟩ := slot_at k1
  rw [e'] at k2
  obtain ⟨d1, d2, d3, d4⟩ := k2
  have ha : a' = [] := (kind_eq (a := []) (b := a') d3).1.1 rfl
  subst ha
  have oV := occurs_of h.fair hw hp
  have oV' := occurs_of h.fair hC'.wall hC'.parity
  have d1 : sideWindow V t = sideWindow V' t' := ((congrArg HalfNode.domain (P223.node_eq hw)).symm.trans d1).trans
    (congrArg HalfNode.domain (P223.node_eq hC'.wall))
  have hs : V.side t ⊆ V'.side t' := (side_sub h.nice oV' oV).1 (by rw [d1])
  have hl : V.loop = V'.loop := by
    by_contra hn
    exact (side_ne h.nice oV' oV hs).2 hn (by rw [d1])
  obtain rfl := P357.occ_eq (h.nice.valid false) oV oV' hl
  have ht : t = t' := by cases t <;> cases t' <;> first | rfl | exact absurd d4 (by simp [callerFrom])
  subst ht
  have e2 : caller r.2.1 k = callerFrom K13.depth ((baseOf r.2).scalar 0) ((baseOf r.2).roots 0) m' t [] := e'
  refine ⟨k, ⟨k1, ?_⟩, ?_, ?_, ?_⟩
  · rw [e2]; simp [callerFrom]
  · rw [e2]; exact P223.node_eq hC'.wall
  · rw [e2]; simp [callerFrom]
  · rw [e2]; rfl

/-- Both labels occur on every side which is a caller. -/
theorem side_both {m : ℕ} {t : Side} {V : Wall} (hw : comparisonWalls (signs r) m = some V) (hp : WallParity false V)
    (hr : m = (baseOf r.2).roots 0 ∨ Disjoint (wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0)) (V.side t)) :
    BothM (sideWindow V t) (P209.lyr (signs r) V t) (V.datum t) := by
  obtain ⟨k, k1, k2, -⟩ := side_slot h hw hp hr
  have h1 := both_node (h.tame k k1).fits (h.full k k1) (h.both k k1)
  unfold nodeLayer at h1
  rw [k2] at h1
  change BothM (sideWindow V t) (fullLayer (sideWindow V t) (baseMean V t) (baseField (signs r) V t)) (baseMean V t * heightGap) at h1
  rw [← lyr_full] at h1
  unfold baseMean at h1
  rwa [div_mul_cancel₀ _ heightGap_pos.ne'] at h1

theorem root_sub {m : ℕ} {s t : Side} {W X : Wall} (hw : comparisonWalls (signs r) m = some W) (oW : Occurs (walls false (signs r)) W)
    (hr : m = (baseOf r.2).roots 0 ∨ Disjoint (wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0)) (W.side s)) (hs : X.side t ⊆ W.side s) :
    Disjoint (wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0)) (X.side t) := by
  rcases hr with rfl | hr
  · have e : wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0) = W.loop.trace := by simp [wallTrace, hw]
    rw [e]
    exact (P202.side_disj (P202.valid_of (h.nice.valid false) oW) s).symm.mono_right hs
  · exact hr.mono_right hs

/-- An index of a wall. -/
theorem comp_index {X : Wall} (hX : Occurs (walls false (signs r)) X) : ∃ m, comparisonWalls (signs r) m = some X ∧ WallParity false X := by
  obtain ⟨n, hn⟩ := hX
  refine ⟨2 * n + 1, ?_, ((h.nice.valid false).1 X ⟨n, hn⟩).2.1⟩
  unfold comparisonWalls
  rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega, hn]

/-- **The plates of all visited callers**, and the slots of the walls inside. -/
theorem plate_met {n : ℕ} (hn : Met r.2.1 n) :
    Plate (signs r) (caller r.2.1 n).node.domain (caller r.2.1 n).node.mean (nodeLayer r n) ∧
    ∀ V u, InD (signs r) (caller r.2.1 n).node.domain V u → ∃ k, Met r.2.1 k ∧ (caller r.2.1 k).node.domain = sideWindow V u ∧
      (caller r.2.1 k).kind = 0 ∧ (caller r.2.1 k).interiorSide = decide (u = .left) := by
  obtain ⟨m, t, a, W, hC, e⟩ := slot_at hn.1
  have e : caller r.2.1 n = callerFrom K13.depth ((baseOf r.2).scalar 0) ((baseOf r.2).roots 0) m t a := e
  have oW : Occurs (walls false (signs r)) W := occurs_of h.fair hC.wall hC.parity
  have en : (caller r.2.1 n).node = swp (signs r) W t a := by rw [e]; exact P223.node_eq hC.wall
  have hp : (swp (signs r) W t a).present = true := by rw [← en, e]; exact hC.present
  have he : Even a.length := by
    have := hn.2
    rw [e, caller_kind] at this
    by_contra h0
    have ha : a ≠ [] := by rintro rfl; exact h0 ⟨0, rfl⟩
    rw [ite_eq_right ha, ite_eq_right h0] at this
    exact this rfl
  have hB := side_both h hC.wall hC.parity hC.root
  have hin : ∀ X t', Occurs (walls false (signs r)) X → X.side t' ⊆ W.side t → ∃ m', comparisonWalls (signs r) m' = some X ∧ WallParity false X ∧
      (m' = (baseOf r.2).roots 0 ∨ Disjoint (wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0)) (X.side t')) := fun X t' hX hs => by
    obtain ⟨m', a1, a2⟩ := comp_index h hX
    exact ⟨m', a1, a2, Or.inr (root_sub h hC.wall oW hC.root hs)⟩
  obtain ⟨g, g1, g2⟩ := h.facts n hn
  unfold nodeLayer
  rw [en] at g1 g2 ⊢
  have hf : (swp (signs r) W t a).field = restrictField (swp (signs r) W t a).domain (liftAtWall (signs r) W) := by
    refine (from_field _ _ _ _ a).trans ?_
    exact MoT.S03S2.rest_rest (from_domain_le _ _ _ _ a) le_top _
  have g3 := facts_congr (g2.symm.trans hf) g1
  constructor
  · by_cases hl : Live (swp (signs r) W t a)
    · exact plate_live h.fair oW h.nice hB hl he g3 hf
    · refine plate_end h.fair oW h.nice h.more hp hl (fun X t' hX hs => ?_) g3 hf
      obtain ⟨m', a1, a2, a3⟩ := hin X t' hX hs
      exact side_both h a1 a2 a3
  · intro V u hV
    obtain ⟨m', a1, a2, a3⟩ := hin V u hV.1 ((side_sub h.nice oW hV.1).1 (hV.2.1.trans (swp_le _ _ _ _)))
    obtain ⟨k, k1, k2, k3, k4⟩ := side_slot h a1 a2 a3
    exact ⟨k, k1, by rw [k2]; rfl, k3, k4⟩
end

end CriticalFK.P1864
