import CriticalFK.P1348Piece
import CriticalFK.P1206

/-! P1348, 11: what holds on one piece for almost every sample: the child, its cell, the two traces. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 P801 P1018 P1065 P1207 P1210 P1211 P209 MoT.S05M2

/-- The child with the rational point `i`, and its inner side. -/
def IsPick (S : WallSystem) (W : S10.Wall) (s : Side) (i : ℕ) (q : S10.Wall × Side) : Prop :=
  (∃ n, ChildAt S W s n q.1 q.2) ∧ pt (rationalPoint i) ∈ q.1.side q.2

def child (S : WallSystem) (W : S10.Wall) (s : Side) (i : ℕ) : S10.Wall × Side :=
  if h : ∃ q, IsPick S W s i q then Classical.choose h else (defaultWall, .left)

theorem child_spec {S : WallSystem} {W : S10.Wall} {s : Side} {i : ℕ}
    (h : ∃ q, IsPick S W s i q) : IsPick S W s i (child S W s i) := by
  unfold child
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem child_eq {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall}
    (hW : Occurs S W) {s : Side} {i : ℕ} {q : S10.Wall × Side} (hq : IsPick S W s i q) :
    child S W s i = q := by
  obtain ⟨⟨n, h1⟩, h2⟩ := child_spec ⟨q, hq⟩
  obtain ⟨⟨m, h3⟩, h4⟩ := hq
  obtain ⟨e1, e2, -⟩ := child_unique hS hW h1 h3 h2 h4
  exact Prod.ext e1 e2

/-- A side with bounded finite part and boundary off the pole has its closure off the pole. -/
theorem off_closure {X : S10.Wall} (hX : X.Valid) (hp : pole ∉ X.loop.trace) {u : Side}
    (hb : Bornology.IsBounded (points (sideWindow X u))) : pole ∉ closure (X.side u) := by
  have hs := sides hX u
  have h1 : pole ∉ X.side u := fun h => by
    obtain ⟨n, hn⟩ := exists_far hs.openA h
    have h2 : Bornology.IsBounded (univ : Set ℂ) := by
      refine (hb.union (Metric.isBounded_ball (x := (0 : ℂ)) (r := n))).subset fun z _ => ?_
      by_cases hz : (n : ℝ) ≤ ‖z‖
      · exact Or.inl (by rw [P206.points_side]; exact hn hz)
      · exact Or.inr (by rw [mem_ball_zero_iff]; exact not_le.1 hz)
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  have h3 : pole ∈ X.side u ∪ X.side u.opp := hs.union ▸ hp
  exact fun h => (hs.disj.closure_left hs.openB).le_bot ⟨h, h3.resolve_left h1⟩

section Half
variable {a : ST3.Sphere} {ρ : Measure WallSample} {s : Side}

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

variable (H : Half ρ s) (l : ℤ) (i : ℕ) [IsProbabilityMeasure ρ] (hρ : RootLaw a ρ)
  (hp : ∀ᵐ x ∂ρ, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace)
include hρ hp

/-- **The base trace.** -/
theorem base_trace_ae : ∀ᵐ x ∂ρ, x ∈ baseEvent a H l →
    AngularTrace (H.K x) (sideChart (H.wall x) s) (hgt l s) := by
  have hr : ∀ᵐ x ∂ρ, ∀ q, Rdb (rationalPoint q) (H.K x) := by
    have h1 : ∀ᵐ J ∂auxiliaryLaw, ∀ q : ℕ, ∀ h, IsRealLift J h → Rdb (rationalPoint q) h :=
      ae_all_iff.2 fun q => ae_rdb _
    rw [← hρ.field] at h1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with x hx q
    exact hx q _ (H.lift x)
  filter_upwards [hr, hρ.valid, ae_all_iff.2 (base_good H l hρ hp)] with x h1 h2 h3 hB
  have hW := (h2.1 _ (H.occurs x hB.1)).1
  have hS := sides hW s
  obtain ⟨q, hq⟩ := exists_rp hS.openB hS.connB.nonempty
  have hc : pt (rationalPoint q) ∉ closure ((H.wall x).side s) := fun h =>
    (hS.disj.closure_left hS.openB).le_bot ⟨h, hq⟩
  exact base_trace hW hc (h1 q) (h3 q hB hq)

/-- **All facts on one piece.** -/
theorem piece_facts : ∀ᵐ x ∂ρ, x ∈ Ev a H l i →
    IsRealLift x.1 (H.K x) ∧ Occurs x.2 (H.wall x) ∧ a ∉ (H.wall x).side s ∧
    DirectChild x.2 (H.wall x) s (child x.2 (H.wall x) s i).1 ∧
    (child x.2 (H.wall x) s i).1.side (child x.2 (H.wall x) s i).2 ⊆ (H.wall x).side s ∧
    pole ∉ closure ((child x.2 (H.wall x) s i).1.side (child x.2 (H.wall x) s i).2) ∧
    points (cel (H.OC x) i) =
      pt ⁻¹' (child x.2 (H.wall x) s i).1.side (child x.2 (H.wall x) s i).2 ∧
    AngularTrace (H.K x) (sideChart (H.wall x) s) (hgt l s) ∧
    AngularTrace (H.K x)
      (sideChart (child x.2 (H.wall x) s i).1 (child x.2 (H.wall x) s i).2)
      (hgt l s + (if x ∈ Uv H l i then 2 else -2) * heightGap) ∧
    ∀ φ : PlaneTest, low (H.K x) (cel (H.OC x) i) φ =
      H.K x φ - 4 * heightGap * ∫ z in points (cel (H.OC x) i), φ z := by
  filter_upwards [hρ.valid, hp, H.layer, H.mean, base_trace_ae H l hρ hp,
    child_good H l i hρ hp] with x h1 h2 h3 h4 h5 h6 hx
  have hB := hx.1.1
  have hW := H.occurs x hB
  obtain ⟨e1, -, e3⟩ := h3 hB
  have hi : Lead rationalPoint (childWindow x.2 (H.wall x) s) i := e1 ▸ hx.2.1
  have hdat : (H.wall x).datum s = hgt l s := by
    rw [Wall.datum, hx.1.2.2]
  obtain ⟨n₀, X₀, u₀, hX₀, hz₀⟩ := lead_child h1 hi
  obtain ⟨⟨n, hX⟩, hz⟩ := child_spec ⟨(X₀, u₀), ⟨n₀, hX₀⟩, hz₀⟩
  set X := (child x.2 (H.wall x) s i).1
  set u := (child x.2 (H.wall x) s i).2
  have hXo : Occurs x.2 X := ⟨n, hX.1⟩
  have hXv := (h1.1 X hXo).1
  have hcel : cel (H.OC x) i = sideWindow X u := by
    rw [e1]; exact cel_child h1 hW hX hi hz
  have hb : Bornology.IsBounded (points (sideWindow X u)) := hcel ▸ hx.2.2
  have hoff := off_closure hXv (h2 X hXo) hb
  have hps : pole ∉ X.side u := fun h => hoff (subset_closure h)
  refine ⟨H.lift x, hW, hx.1.2.1, hX.2.1, hX.2.2, hoff, ?_, h5 hx.1, ?_, fun φ => low_apply _ _ φ⟩
  · rw [hcel, P206.points_side]
  · have hg := h6 hx
    have hl : lab (H.gC x) i = hgt l s + (if x ∈ Uv H l i then 2 else -2) * heightGap := by
      obtain ⟨e, he, hv⟩ := value_cel (κ := H.κ x) (c := (H.wall x).datum s) h1 hW e3 hi
      have h7 : lab (H.gC x) i = e := by
        have h8 := lab_eq (W := sideWindow (H.wall x) s) (childWindow_le x.2 (H.wall x) s)
          (fun φ hφ => (h4 hB φ hφ).2) hi hv
        exact h8
      have hgap := P201.gap_pos
      by_cases hU : x ∈ Uv H l i
      · rw [ite_eq_left hU]; exact hU
      · rw [ite_eq_right hU, h7]
        rcases he with he | he
        · rw [he, hdat]; ring
        · refine (hU ?_).elim
          show lab (H.gC x) i = hgt l s + 2 * heightGap
          rw [h7, he, hdat]
    rw [hl, hcel] at hg
    refine P1206.cell_trace (P1206.side_disk hXv hps (h2 X hXo)) hg ?_
    rw [P1206.sphere_side hps]
    exact (P205.sideChart_spec hXv u).1

omit [IsProbabilityMeasure ρ] in
/-- **Every bounded child is on some piece.** -/
theorem piece_cover : ∀ᵐ x ∂ρ, x ∈ H.B → a ∉ (H.wall x).side s → ∀ (Y : S10.Wall) (u : Side),
    DirectChild x.2 (H.wall x) s Y → Y.side u ⊆ (H.wall x).side s → pole ∉ closure (Y.side u) →
    ∃ i, x ∈ Ev a H (H.wall x).level i ∧ child x.2 (H.wall x) s i = (Y, u) := by
  filter_upwards [hρ.valid, hp, H.layer] with x h1 h2 h3 hB ha Y u hY hsub hoff
  have hW := H.occurs x hB
  obtain ⟨e1, -, -⟩ := h3 hB
  obtain ⟨n, hn⟩ := hY.1
  have hYv := (h1.1 Y hY.1).1
  have hc : ChildAt x.2 (H.wall x) s n Y u := ⟨hn, hY, hsub⟩
  obtain ⟨z, hz⟩ := P202.sideWindow_nonempty hYv u
  rw [P206.points_side] at hz
  have hz' : z ∈ points (childWindow x.2 (H.wall x) s) := by
    rw [points_child h1]; exact ⟨n, Y, u, hc, hz⟩
  obtain ⟨i, ⟨hi, hzi⟩, -⟩ := existsUnique_lead P202.denseRange_rationalPoint hz'
  obtain ⟨m, X, v, hX, hr⟩ := lead_child h1 hi
  have hcel := cel_child h1 hW hX hi hr
  have hzX : pt z ∈ X.side v := by
    rw [← cel_of hi, hcel, P206.points_side] at hzi
    exact hzi
  obtain ⟨rfl, rfl, -⟩ := child_unique h1 hW hX hc hzX hz
  refine ⟨i, ⟨⟨hB, ha, rfl⟩, by rw [e1]; exact hi, ?_⟩, child_eq h1 hW ⟨⟨m, hX⟩, hr⟩⟩
  rw [e1, hcel]
  exact (P1206.side_disk hYv (fun h => hoff (subset_closure h)) (h2 _ hY.1)).2

end Half
end CriticalFK.P1348
