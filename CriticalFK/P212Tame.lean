import CriticalFK.P112Pinch
import CriticalFK.P101Chart
import CriticalFK.S10Checks
import CriticalFK.S10DefsCapture

/-! P212: the drawn branches of the full exploration stay in the closed disk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P212
open S10 S05

theorem closure_discT : closure IGBlueprint.D = Metric.closedBall 0 1 := closure_ball _ one_ne_zero

theorem frontier_onSphere : frontier (onSphere dWin) = pt '' Metric.sphere 0 1 := by
  have ho : IsOpen (pt '' IGBlueprint.D) := P103.pt_emb.isOpenMap _ Metric.isOpen_ball
  rw [onSphere_dWin, disc, ho.frontier_eq, P103.closure_disk,
    ← image_sdiff P103.pt_emb.injective]
  congr 1
  ext z
  simp only [IGBlueprint.D, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere,
    not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem mem_circle_of {x : ℂ} (h : pt x ∈ frontier (onSphere dWin)) : x ∈ S04.boundaryCircle := by
  rw [frontier_onSphere] at h
  obtain ⟨w, hw, he⟩ := h
  rw [← P103.pt_emb.injective he]
  simpa [S04.boundaryCircle] using hw

/-- Source and targets of an ordinary list are distinct points of the circle. -/
theorem ordinary_marks {x : ℂ} {y : ℕ → ℂ} (h : OrdinaryTargets dWin (pt x) fun n => pt (y n))
    (j : ℕ) : x ∈ S04.boundaryCircle ∧ y j ∈ S04.boundaryCircle ∧ x ≠ y j :=
  ⟨mem_circle_of h.1, mem_circle_of (h.2.2.1 j).1, fun he => (h.2.2.1 j).2 (by rw [he])⟩

/-- The normalized chart exists for distinct boundary marks. -/
theorem parentChart_spec {d : MarkedD} (hx : d.1.2 ∈ S04.boundaryCircle)
    (hy : d.2 ∈ S04.boundaryCircle) (h : d.1.2 ≠ d.2) :
    ChordChart (parentChart d) disc (pt d.1.2) (pt d.2) := by
  have hm := P101.mid_im hx hy h
  have hm1 := P101.mid_norm d.1.2 d.2
  have hg := P110.moS_chart (x := d.1.2) hx hm1 hm
  rw [P101.mid_sq hx hy] at hg
  have h1 : P110.MoS d.1.2 (P101.mid d.1.2 d.2) (realPt 1) = pt (d.1.2 * P101.mid d.1.2 d.2) := by
    rw [realPt, P110.moS_pt]
    congr 1
    have : (1 : ℂ) + P101.mid d.1.2 d.2 ≠ 0 := P110.mo_den hm (by simp)
    rw [P110.Mo, Complex.ofReal_one]
    field_simp
    ring
  have H : ∃ f : SphereMap, ChordChart f disc (pt d.1.2) (pt d.2) ∧
      f (realPt 1) = pt (S04.circleFrom d.1.2 (S04.turn d.1.2 d.2 / 2)) :=
    ⟨_, hg, by rw [h1, P101.circleFrom_mid]⟩
  have hp : parentChart d = H.choose := dite_eq_left H
  rw [hp]
  exact H.choose_spec.1

/-- A tame branch between distinct boundary marks stays in the closed disk. -/
theorem parentTrace_mem {d : MarkedD} (hx : d.1.2 ∈ S04.boundaryCircle)
    (hy : d.2 ∈ S04.boundaryCircle) (h : d.1.2 ≠ d.2) {g : Geometry} (hg : P103.Tame g)
    (s : ℝ≥0) : parentTrace d g s ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hc := (parentChart_spec hx hy h).1
  have h2 := hc.2.image_closure (mem_image_of_mem _ (P103.pt_mem_closure_half (hg.2 s)))
  rw [hc.1.2.2.1.image_eq, show closure disc = pt '' Metric.closedBall 0 1 from
    P103.closure_disk] at h2
  obtain ⟨w, hw, he⟩ := h2
  show value (parentChart d (pt (g.full s))) ∈ _
  rw [← he]
  exact hw

/-- The critical readout is tame on every field sample. -/
theorem ae_tame (hb : AEMeasurable (branchGeometry 4) (branchSampleLaw 4)) (c : ℝ) {x y : ℂ}
    (hx : x ∈ S04.boundaryCircle) (hy : y ∈ S04.boundaryCircle) (h : x ≠ y) :
    ∀ᵐ J ∂gffLaw dWin (fun _ => c), P103.Tame (S07.signedExploration c x y J).geometry := by
  refine ae_of_all _ fun J => ?_
  rw [S07.geometry_eq c x y J ⟨hx, hy, h⟩]
  exact ⟨(S44.steady_crit _).1, S44.half_crit _⟩

/-- The tested trace stays in the closed disk. -/
theorem tested_subset {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}
    (hm : ∀ j, x ∈ S04.boundaryCircle ∧ y j ∈ S04.boundaryCircle ∧ x ≠ y j)
    (ht : ∀ j, P103.Tame (S07.signedExploration (c * heightGap) x (y j) h).geometry) (n : ℕ) :
    testedFullTrace d c x y h n ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal (union_subset ?_ (iUnion₂_subset fun j _ => ?_)) Metric.isClosed_closedBall
  · exact frontier_subset_closure.trans closure_discT.subset
  · rintro _ ⟨s, rfl⟩
    exact parentTrace_mem (d := ((d, x), y j)) (hm j).1 (hm j).2.1 (hm j).2.2 (ht j) s

/-- Every cut domain lies in the closed disk (a missing chart is the constant zero). -/
theorem childDomain_subset {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ} {b : PinchDisk S05.D}
    (h : (pinchRun γ d g).offspring n = some b) : childDomain b ⊆ IGBlueprint.D := by
  obtain ⟨s, U, ⟨p, hp, hU⟩, hc⟩ := P103.offspring_spec h
  have hUD : U ⊆ IGBlueprint.D := by
    rw [hU]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  rintro _ ⟨z, hz, rfl⟩
  rw [hc]
  unfold componentChart
  split_ifs with hf
  · rw [P103.radial_inside hz]
    exact hUD (hf.choose_spec.1.2.mapsTo hz)
  · simp [IGBlueprint.D]

end CriticalFK.P212
