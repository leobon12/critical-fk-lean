import CriticalFK.P1309Geometry
import CriticalFK.P201Ext

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Bornology IGBlueprint
open scoped Classical
namespace CriticalFK.P1309
open S10 P801 P1081 P1183 P201 IGBlueprint.Lib.SphereTopology
open SupercriticalConformalCovariance (IsConformalBijection)

def fw (a z : ℂ) : ℂ := (z - a)⁻¹

section Chart
variable (D : SphereSample) {a : ℂ} (ha : pt a ∉ closure (D.wall.side D.side))

include ha in
theorem old_ne {z : ℂ} (hz : z ∈ points D.U) : z ≠ a := by
  intro he
  apply ha
  apply subset_closure
  rw [← he]
  change z ∈ points (sideWindow D.wall D.side) at hz
  rwa [P206.points_side] at hz

theorem fw_mem {z : ℂ} (hz : z ∈ points D.U) :
    fw a z ∈ points (punct (smp D ha).U) := by
  have hn : fw a z ≠ 0 := inv_ne_zero (sub_ne_zero.2 (old_ne D ha hz))
  exact ⟨(mv_points a D.valid D.side hn).2 (by rwa [fw, bk_inv]), hn⟩

theorem fw_bk {w : ℂ} (hw : w ∈ points (punct (smp D ha).U)) : fw a (bk a w) = w := by
  simp [fw, bk]

theorem forward : IsConformalBijection (fw a) D.U (punct (smp D ha).U) := by
  refine ⟨fun z hz => ((differentiableAt_id.sub_const a).inv
    (sub_ne_zero.2 (old_ne D ha hz))).differentiableWithinAt,
    fun z hz => fw_mem D ha hz, ?_, ?_⟩
  · intro z hz w hw he
    exact sub_left_injective (inv_injective he)
  · intro w hw
    exact ⟨bk a w, (bij D.valid ha).2.mapsTo hw, fw_bk D ha hw⟩

theorem chart : Ch (smp D ha).U D.U (punct (smp D ha).U) D.U (bk a) (fw a) where
  hV := fun _ h => h.1
  hW := le_rfl
  hf := bij D.valid ha
  hg := forward D ha
  gf := fun _ h => fw_bk D ha h
  fg := fun _ _ => bk_inv a
  rat := fun _ h => h
  cc := fun C _ hc hsub => by rw [inter_eq_left.2 hsub]; exact hc
  nul := by simp

theorem exterior (hp : pole ∈ D.wall.side D.side) :
    ∃ f, IsUniformization f disc (onSphere D.U ∪ {pole}) := by
  have hs : onSphere D.U ∪ {pole} = D.wall.side D.side := by
    ext x
    cases x using OnePoint.rec with
    | infty =>
      change pole ∈ onSphere D.U ∪ {pole} ↔ pole ∈ D.wall.side D.side
      exact iff_of_true (Or.inr rfl) hp
    | coe z =>
      have he : pt z ∈ onSphere D.U ↔ z ∈ points D.U := mem_onSphere
      change pt z ∈ onSphere D.U ∨ pt z = pole ↔ pt z ∈ D.wall.side D.side
      simpa only [he, show pt z ≠ pole from OnePoint.coe_ne_infty z, or_false]
        using (show z ∈ points D.U ↔ pt z ∈ D.wall.side D.side from by
          rw [P206.points_side]; rfl)
  rw [hs]
  exact ⟨_, (P205.sideChart_spec D.valid D.side).1.1⟩

theorem zero_mem (hp : pole ∈ D.wall.side D.side) : (0 : ℂ) ∈ points (smp D ha).U := by
  change 0 ∈ points (sideWindow (mv a D.wall) D.side)
  rw [P206.points_side, mv_side a D.valid]
  exact (zero_mem_iff a _).2 hp

abbrev backLayer : Layer → Layer :=
  tr (smp D ha).U D.U (punct (smp D ha).U) D.U (bk a) (fw a)

theorem back_bounded (hp : pole ∈ D.wall.side D.side) {B : Layer} (hq : (0 : ℂ) ∉ B.trace) :
    IsBounded (backLayer D ha B).trace := by
  have ht : Tendsto (fw a) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded a)
  have h1 : ∀ᶠ w in cobounded ℂ, fw a w ∉ B.trace :=
    ht.eventually (B.closed.isClosed.isOpen_compl.mem_nhds hq)
  have h2 : IsBounded {w | fw a w ∈ B.trace} := by
    rw [isBounded_def]
    exact h1
  have hub := (dirichlet_iff2.1 (exterior D hp)).2.1.1
  refine IsBounded.union (h2.subset ?_).closure (hub.closure.subset ?_)
  · rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    show fw a (bk a z) ∈ B.trace
    rwa [fw_bk D ha hz0]
  · rw [← frontier_compl]
    exact frontier_subset_closure

theorem back_ring (hp : pole ∈ D.wall.side D.side) {B : Layer} (hq : (0 : ℂ) ∉ B.trace)
    (hB : IsConnected (B.trace ∪ (points (smp D ha).U)ᶜ)) :
    P201.Ring (off D.U (backLayer D ha B)) := by
  have hub := (dirichlet_iff2.1 (exterior D hp)).2.1
  rw [P201.Ring, off_compl]
  exact ⟨tr_conn (chart D ha) (fun _ hs hn => absurd hs hn) (back_bounded D ha hp hq)
    hB (dirichlet_iff1.1 (mv_bounded D.valid ha)).2.2.nonempty hub.2,
    Or.inr ((back_bounded D ha hp hq).union hub.1)⟩

end Chart
end CriticalFK.P1309
