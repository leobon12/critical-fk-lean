import CriticalFK.P766KArc
import CriticalFK.P461Good

/-! P766: a disk of odd level which is cut off, seen in the half-plane chart of its cell. The incoming prime is the mark `∞`, a point of the boundary of
the parent disk which is the image of a real point `u` of the cell has the prime `u`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.K
open S04 (DiskAut autMap diskState)
open S05 (MarkedD Geometry unitField parentChart PinchDisk rawCut incomingPrime primePreimage pulledDisk)
open MoT.Anc6 (ofStrip toStrip)
open P470 (Fine FineD LM)
open P88 (moved autI)
open J (arcL)
open S44 P468 P25
open P733 (cellDisk)

variable {d : MarkedD} {G : SphereMap}

theorem cellDisk_one (d : MarkedD) (G : SphereMap) : cellDisk d G 1 = value (parentChart d (G pole)) := by
  unfold P733.cellDisk
  rw [show Lib.N5_3Fin.ofRound 1 = pole by simp [Lib.N5_3Fin.ofRound]]

theorem cellDisk_line (d : MarkedD) (G : SphereMap) (u : ℝ) : cellDisk d G (S04.cayley u) = value (parentChart d (G (realPt u))) := by
  unfold P733.cellDisk
  have h : Lib.N5_3Fin.ofRound (S04.cayley (u : ℂ)) = realPt u :=
    Lib.N5_3Fin.ofRound_toRound (x := realPt u) (Lib.N9_8.realPt_mem_closure_half _)
  rw [h]

theorem prime_eq {f : ℂ → ℂ} (hc : ContinuousOn f (Metric.closedBall 0 1)) (hi : InjOn f (Metric.closedBall 0 1)) {q p : ℂ} (hq : ‖q‖ = 1) (hp : f q = p) :
    primePreimage f p = q := by
  have hone : ‖(1 : ℂ)‖ = 1 := norm_one
  have hn := fun a : ℝ => P461.norm_circleFrom hone a
  set S : Set ℝ := {a | a ∈ Icc 0 1 ∧ f (S04.circleFrom 1 a) = p} with hS
  have hcl : IsClosed S := (hc.comp (P461.continuous_circleFrom 1).continuousOn
    fun a _ => mem_closedBall_zero_iff.2 (hn a).le).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hne : S.Nonempty := by
    have h1 : q ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hq
    rw [← P461.circle_img hone (Or.inl rfl)] at h1
    obtain ⟨a, ha, e⟩ := h1
    refine ⟨a, ha, ?_⟩
    have e : S04.circleFrom 1 a = q := by simpa using e
    rw [e, hp]
  have h2 := (hcl.csInf_mem hne ⟨0, fun a ha => ha.1.1⟩).2
  exact hi (mem_closedBall_zero_iff.2 (hn _).le) (mem_closedBall_zero_iff.2 hq.le) (h2.trans hp.symm)

/-- **The cut disk in the chart of its cell.** -/
theorem cut_seen {x : Duo} {g : Geometry} (H : GeometryData d x g) (hx : x.1 = chg 2 hWin (localCoord (parentChart d)) (unitField 2 d.1.1))
    {v : Node} (hG : Gd v.chart) (hv : Charted x v) {j : ℕ} {ch : PinchDisk S05.D} (hj : rawCut 2 d g j = some ch) (hf : FineD ch.disk.1)
    (he : ch.chart '' IGBlueprint.D = P114.Ma d '' v.region) (hr : RootAt d v false ch) :
    ∃ θ : DiskAut, Seen ch.disk.1 θ v.duo.1 ∧ incomingPrime d g ch = autMap θ 1 ∧ ch.root = cellDisk d v.chart 1 ∧
      ∀ u : ℝ, primePreimage ch.chart (cellDisk d v.chart (S04.cayley u)) = autMap θ (S04.cayley u) := by
  have hd := H.marks
  have hreg : v.region = V v.chart := rfl
  obtain ⟨-, -, hp1, hp2⟩ := P112.pinch_run hd H.gen.tame H.gen.full0 hj
  have hF : P112.Cht (P114.Ma d '' V v.chart) ch.chart := by
    obtain ⟨hc, -, rfl⟩ := P100.raw_iff.1 hj
    have h := hc.chart hd ⟨H.gen.tame, H.gen.full0⟩
    rw [← hreg, ← he, rawCut_image hd ⟨H.gen.tame, H.gen.full0⟩ hj]
    exact h
  have hdisk : ch.disk.1 = pulledDisk 2 d.1.1 ch.chart := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hj
    rfl
  have hU : P114.Ma d '' V v.chart ⊆ IGBlueprint.D := by
    rintro _ ⟨z, hz, rfl⟩
    rw [P104.ball_eq]
    exact (P114.ma_bij hd).mapsTo (hG.V_sub hz)
  obtain ⟨θ, hθ⟩ := P100.chart_aut P733.idA hF (P733.cellDisk_cht hd hG) hU (by simp [P733.idA_map])
  replace hθ : ∀ z : ℂ, ‖z‖ ≤ 1 → ch.chart (autMap θ z) = cellDisk d v.chart z := fun z hz => (hθ z hz).trans (P733.idA_map _)
  have hp : ‖incomingPrime d g ch‖ = 1 := hp1
  have hroot : ch.root = cellDisk d v.chart 1 := by
    refine OnePoint.coe_injective (?_ : IGBlueprint.pt ch.root = IGBlueprint.pt _)
    rw [cellDisk_one, P733.pt_value (P733.parent_ne hd (hG.maps_cl S26B.ends_frontier.2.1))]
    exact hr
  have hinj : InjOn ch.chart (Metric.closedBall 0 1) := by
    intro a ha b hb e
    have ha := mem_closedBall_zero_iff.1 ha
    have hb := mem_closedBall_zero_iff.1 hb
    have h1 := P88.autMap_le (autI θ) ha
    have h2 := P88.autMap_le (autI θ) hb
    rw [← P88.autMap_autI θ ha, ← P88.autMap_autI θ hb, hθ _ h1, hθ _ h2] at e
    have := P733.cellDisk_inj hd hG (mem_closedBall_zero_iff.2 h1) (mem_closedBall_zero_iff.2 h2) e
    rw [← P88.autMap_autI θ ha, ← P88.autMap_autI θ hb, this]
  refine ⟨θ, seen_of (by rw [hdisk]; rfl) hf ?_, ?_, hroot, fun u => ?_⟩
  · rw [P733.field_eq hd hG hθ (unitField 2 d.1.1) (hv.field.trans (by rw [hx])), hdisk]; rfl
  · refine hinj (mem_closedBall_zero_iff.2 hp.le) (mem_closedBall_zero_iff.2 (P88.autMap_circle θ (by simp)).le) ?_
    rw [hp2, hθ 1 (by simp), hroot]
  · exact prime_eq hF.cont hinj (P88.autMap_circle θ (P88.cayley_real u)) (hθ _ (P88.cayley_real u).le)

end CriticalFK.P766.K
