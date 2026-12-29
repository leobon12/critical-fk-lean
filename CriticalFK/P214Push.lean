import CriticalFK.P214Point
import CriticalFK.S10DefsEnergy
import CriticalFK.S10Checks
import IGBlueprint.Lib.N30_1Chart
import IGBlueprint.Lib.N8_2Jordan
import IGBlueprint.Lib.N4_1NoiseTransport
import SupercriticalConformalCovariance.Reversal.Inverse

/-! The image of a layer of the round disk under a Jordan chart: trace, labels, cells, measurability. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

/-- The closed disk. -/
abbrev cD : Set ℂ := Metric.closedBall 0 1

theorem closure_D : closure D = cD := closure_ball _ one_ne_zero

theorem exists_jordanMap {U : Window} (hU : IsJordanWindow U) : ∃ f, JordanConformalMap f U := by
  have hU' := hU
  obtain ⟨⟨F, hF, hi⟩, hb⟩ := hU
  obtain ⟨-, hcont, hbij, hd⟩ := Lib.N30_1Chart.coordinate_data hF hb.isCompact_closure
  have hc := Lib.N30_1Chart.coordinate_data hF hb.isCompact_closure
  refine ⟨localCoord F, hU', hd, fun z hz => ?_, hbij, hcont, fun z hz w hw h => ?_⟩
  · exact QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball hd hbij.injOn hz
  · have hp : ∀ v ∈ closure D, pt v ∈ closure disc := fun v hv =>
      OnePoint.continuous_coe.closure_preimage_subset _ (closure_mono (subset_preimage_image _ _) hv)
    have hn : ∀ v ∈ closure D, pt (localCoord F v) = F (pt v) := fun v hv => by
      have h1 : F (pt v) ∈ closure (onSphere U) := by
        have := hF.2.image_closure (mem_image_of_mem F (hp v hv))
        rwa [hF.1.2.2.1.image_eq] at this
      have h2 : closure (onSphere U) ⊆ pt '' closure (points U) :=
        closure_minimal (image_mono subset_closure) (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed
      obtain ⟨u, -, hu⟩ := h2 h1
      show pt (value (F (pt v))) = _
      rw [← hu]; rfl
    exact OnePoint.coe_injective (hi (hp z hz) (hp w hw) ((hn z hz).symm.trans ((congrArg pt h).trans (hn w hw))))

section Geo
variable {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U)
include hf

/-- The inverse chart. -/
theorem conf : IsConformalBijection f (points dWin) (points U) := by
  rw [points_dWin]; exact ⟨hf.2.1, hf.2.2.2.1⟩

theorem contc : ContinuousOn f cD := closure_D ▸ hf.2.2.2.2.1
theorem injc : InjOn f cD := closure_D ▸ hf.2.2.2.2.2

theorem conf_inv : IsConformalBijection (Function.invFunOn f D) (points U) (points dWin) := by
  have h := SupercriticalConformalCovariance.Reversal.inverse_conformal (U := dWin) (V := U) (conf hf)
  have e : ((dWin : Window) : Set ℂ) = D := points_dWin
  rw [e] at h
  rw [points_dWin]; exact h

theorem g_mem {x : ℂ} (hx : x ∈ points U) : Function.invFunOn f D x ∈ D := by
  have := (conf_inv hf).2.mapsTo hx; rwa [points_dWin] at this

theorem f_g {x : ℂ} (hx : x ∈ points U) : f (Function.invFunOn f D x) = x := by
  obtain ⟨w, hw, rfl⟩ := hf.2.2.2.1.surjOn hx
  exact Function.invFunOn_eq ⟨w, hw, rfl⟩

theorem g_f {z : ℂ} (hz : z ∈ D) : Function.invFunOn f D (f z) = z :=
  hf.2.2.2.1.injOn.leftInvOn_invFunOn hz

theorem image_cD : f '' cD = closure (points U) := by
  have h1 : IsCompact (closure D) := by rw [closure_D]; exact isCompact_closedBall _ _
  rw [← closure_D, image_closure_eq h1 hf.2.2.2.2.1, hf.2.2.2.1.image_eq]
where
  image_closure_eq {s : Set ℂ} (h1 : IsCompact (closure s)) (h2 : ContinuousOn f (closure s)) :
      f '' closure s = closure (f '' s) :=
    Subset.antisymm h2.image_closure
      (closure_minimal (image_mono subset_closure) (h1.image_of_continuousOn h2).isClosed)

theorem rim_image : f '' Metric.sphere 0 1 = frontier (points U) := by
  ext x
  rw [show frontier (points U) = closure (points U) \ points U from U.isOpen.frontier_eq, ← image_cD hf]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : z ∈ cD := Metric.sphere_subset_closedBall hz
    refine ⟨⟨z, hz1, rfl⟩, fun h => ?_⟩
    have h2 := injc hf (Metric.ball_subset_closedBall (g_mem hf h)) hz1 (f_g hf h)
    have h3 : z ∈ D := h2 ▸ g_mem hf h
    have h4 := mem_ball_zero_iff.1 h3
    rw [mem_sphere_zero_iff_norm] at hz
    linarith
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    refine ⟨z, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h1 => h ?_)
    exact hf.2.2.2.1.mapsTo (mem_ball_zero_iff.2 h1)

end Geo

/-- The image layer; each cell gets the label of its preimage. -/
def push (f : ℂ → ℂ) (A : Layer) : Layer :=
  ⟨⟨closure (f '' (A.trace ∩ cD)), isClosed_closure⟩, fun n => layerMean dWin A (Function.invFunOn f D (rationalPoint n))⟩

/-- What is used of a valid layer of the disk. -/
def Neat (A : Layer) : Prop := Metric.sphere 0 1 ⊆ A.trace ∧ A.trace ⊆ cD

theorem neat_of {A : Layer} (h : ValidLayer dWin A) : Neat A := by
  have h1 := h.1
  have h2 := h.2.1
  rw [points_dWin] at h1 h2
  refine ⟨?_, closure_D ▸ h2⟩
  rwa [show frontier D = Metric.sphere 0 1 from frontier_ball _ one_ne_zero] at h1

section Trace
variable {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U) {A : Layer} (hA : Neat A)
include hf hA

theorem push_trace : (push f A).trace = f '' A.trace := by
  have hc : IsCompact A.trace := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset A.closed.isClosed hA.2
  show closure (f '' (A.trace ∩ cD)) = _
  rw [inter_eq_left.2 hA.2]
  exact (hc.image_of_continuousOn ((contc hf).mono hA.2)).isClosed.closure_eq

theorem mem_push {x : ℂ} (hx : x ∈ points U) : x ∈ (push f A).trace ↔ Function.invFunOn f D x ∈ A.trace := by
  rw [push_trace hf hA]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 := injc hf (Metric.ball_subset_closedBall (g_mem hf hx)) (hA.2 hw) (f_g hf hx)
    rwa [h1]
  · exact fun h => ⟨_, h, f_g hf hx⟩

theorem mem_push' {z : ℂ} (hz : z ∈ D) : f z ∈ (push f A).trace ↔ z ∈ A.trace := by
  rw [mem_push hf hA (hf.2.2.2.1.mapsTo hz), g_f hf hz]

theorem image_off : Function.invFunOn f D '' (points U \ (push f A).trace) = points dWin \ A.trace := by
  rw [points_dWin]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨g_mem hf hx.1, fun h => hx.2 ((mem_push hf hA hx.1).2 h)⟩
  · exact fun hz => ⟨f z, ⟨hf.2.2.2.1.mapsTo hz.1, fun h => hz.2 ((mem_push' hf hA hz.1).1 h)⟩, g_f hf hz.1⟩

/-- Components go to components. -/
theorem image_comp {x : ℂ} (hx : x ∈ points U \ (push f A).trace) :
    f '' connectedComponentIn (points dWin \ A.trace) (Function.invFunOn f D x) =
      connectedComponentIn (points U \ (push f A).trace) x := by
  have hz : Function.invFunOn f D x ∈ points dWin \ A.trace := image_off hf hA ▸ mem_image_of_mem _ hx
  have hs1 : connectedComponentIn (points dWin \ A.trace) (Function.invFunOn f D x) ⊆ D := fun z hz => by
    have := (connectedComponentIn_subset _ _ hz).1; rwa [points_dWin] at this
  refine Subset.antisymm ?_ fun y hy => ?_
  · refine (isPreconnected_connectedComponentIn.image f (hf.2.1.continuousOn.mono hs1)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn hz, f_g hf hx.1⟩ ?_
    rintro _ ⟨z, hz', rfl⟩
    have h1 := connectedComponentIn_subset _ _ hz'
    exact ⟨hf.2.2.2.1.mapsTo (hs1 hz'), fun h => h1.2 ((mem_push' hf hA (hs1 hz')).1 h)⟩
  · have hyU := connectedComponentIn_subset _ _ hy
    refine ⟨Function.invFunOn f D y, ?_, f_g hf hyU.1⟩
    refine (isPreconnected_connectedComponentIn.image (Function.invFunOn f D)
      ((conf_inv hf).1.continuousOn.mono ((connectedComponentIn_subset _ _).trans sdiff_subset))).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_ (mem_image_of_mem _ hy)
    rw [← image_off hf hA]
    exact image_mono (connectedComponentIn_subset _ _)

/-- The mean of the image layer is the mean at the preimage, at every point of the window. -/
theorem push_mean {x : ℂ} (hx : x ∈ points U) :
    layerMean U (push f A) x = layerMean dWin A (Function.invFunOn f D x) := by
  by_cases hxB : x ∈ (push f A).trace
  · rw [P202.layerMean_of_notMem fun n hn => (P202.cell_le U _ n hn |> fun h => by
        have h : x ∈ points (P202.offL U (push f A)) := h
        rw [P202.points_offL] at h; exact h.2 hxB),
      P202.layerMean_of_notMem fun n hn => (P202.cell_le dWin _ n hn |> fun h => by
        have h : Function.invFunOn f D x ∈ points (P202.offL dWin A) := h
        rw [P202.points_offL] at h; exact h.2 ((mem_push hf hA hx).1 hxB))]
  · obtain ⟨n, hn⟩ := P202.exists_cell (V := U) (A := push f A) ⟨hx, hxB⟩
    have hI := P202.index_of_mem hn
    rw [P202.layerMean_of_mem hn]
    show layerMean dWin A (Function.invFunOn f D (rationalPoint n)) = _
    have hz : Function.invFunOn f D (rationalPoint n) ∈ points dWin \ A.trace :=
      image_off hf hA ▸ mem_image_of_mem _ hI.1
    obtain ⟨j, hj⟩ := P202.exists_cell hz
    have hJ := P202.index_of_mem hj
    rw [P202.points_cell hI, ← image_comp hf hA hI.1] at hn
    obtain ⟨w, hw, hwx⟩ := hn
    have hwD : w ∈ D := by
      have := (connectedComponentIn_subset _ _ hw).1; rwa [points_dWin] at this
    have e : Function.invFunOn f D x = w := by rw [← hwx, g_f hf hwD]
    have hwj : w ∈ points (cell dWin A j) := by
      rw [P202.points_cell hJ] at hj ⊢
      rw [connectedComponentIn_eq hj]; exact hw
    rw [P202.layerMean_of_mem hj, e, P202.layerMean_of_mem hwj]

end Trace

end CriticalFK.P214
