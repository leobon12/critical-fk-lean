import CriticalFK.P38ConformalField
import CriticalFK.P25DiscKoebe
import SupercriticalConformalCovariance.Reversal.Inverse

/-! A measurable pullback of layers. Invalid inputs are totalized by
adjoining the source boundary. The component labels are transported by
the component containing the image of each rational representative. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical

namespace CriticalFK.P38
open S10

def conformalPullLayer (U V : Window) (f : ℂ → ℂ) (A : Layer) : Layer where
  closed := ⟨frontier (points U) ∪ closure (points U ∩ f ⁻¹' A.trace),
    isClosed_frontier.union isClosed_closure⟩
  label n := A.label (P201.ix (P201.off V A) (f (rationalPoint n)))

theorem conformalPullLayer_valid (U V : Window) (f : ℂ → ℂ) (A : Layer) :
    ValidLayer U (conformalPullLayer U V f A) := by
  apply (P201.validLayer_iff _ _).2
  exact ⟨subset_union_left,
    union_subset frontier_subset_closure (closure_mono inter_subset_left)⟩

theorem conformalPullLayer_mem_trace {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer)
    {z : ℂ} (hz : z ∈ points U) :
    z ∈ (conformalPullLayer U V f A).trace ↔ f z ∈ A.trace := by
  have ho : IsOpen (points U ∩ f ⁻¹' A.traceᶜ) :=
    hf.1.continuousOn.isOpen_inter_preimage U.isOpen A.closed.isClosed.isOpen_compl
  have hd : Disjoint (points U ∩ f ⁻¹' A.trace) (points U ∩ f ⁻¹' A.traceᶜ) :=
    disjoint_left.2 fun _ hx hy => hy.2 hx.2
  constructor
  · rintro (hbd | hc)
    · exact False.elim ((disjoint_left.1 (disjoint_frontier_iff_isOpen.2 U.isOpen)) hbd hz)
    · by_contra hn
      exact (disjoint_left.1 (hd.closure_left ho)) hc ⟨hz, hn⟩
  · intro hx
    exact Or.inr (subset_closure ⟨hz, hx⟩)

theorem conformalPullLayer_off {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) :
    points (P201.off U (conformalPullLayer U V f A)) =
      points U ∩ f ⁻¹' points (P201.off V A) := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨hz, hf.2.mapsTo hz, fun hx => hn ((conformalPullLayer_mem_trace hf A hz).2 hx)⟩
  · rintro ⟨hz, _, hn⟩
    exact ⟨hz, fun hx => hn ((conformalPullLayer_mem_trace hf A hz).1 hx)⟩

theorem conformalPullLayer_image_off {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) :
    f '' points (P201.off U (conformalPullLayer U V f A)) = points (P201.off V A) := by
  rw [conformalPullLayer_off hf, image_inter_preimage,
    show f '' points U = points V from hf.2.image_eq]
  exact inter_eq_right.2 (P201.off_le V A)

theorem conformalPullLayer_hit {U V : Window} {f : ℂ → ℂ} (A : Layer)
    {O : Set ℂ} (hO : IsOpen O) :
    ((conformalPullLayer U V f A).trace ∩ O).Nonempty ↔
      (frontier (points U) ∩ O).Nonempty ∨ (A.trace ∩ f '' (points U ∩ O)).Nonempty := by
  change ((frontier (points U) ∪ closure (points U ∩ f ⁻¹' A.trace)) ∩ O).Nonempty ↔ _
  rw [union_inter_distrib_right, union_nonempty, closure_inter_open_nonempty_iff hO]
  apply or_congr_right
  constructor
  · rintro ⟨z, ⟨hz, hA⟩, hzo⟩
    exact ⟨f z, hA, z, ⟨hz, hzo⟩, rfl⟩
  · rintro ⟨_, hA, z, ⟨hz, hzo⟩, rfl⟩
    exact ⟨z, ⟨hz, hA⟩, hzo⟩

theorem measurable_conformalPullLayer {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) :
    Measurable (conformalPullLayer U V f) := by
  apply P201.meas_layer
  · intro n
    have ho : IsOpen (f '' (points U ∩ P201.bl n)) :=
      P25.Disc.isOpen_image (U.isOpen.inter (P201.bl n).isOpen)
        (hf.1.mono inter_subset_left) (hf.2.injOn.mono inter_subset_left)
    simp only [conformalPullLayer_hit (hO := (P201.bl n).isOpen)]
    exact MeasurableSet.union (MeasurableSet.const _) (P201.meas_hit ho)
  · intro n
    have hm : Measurable fun A : Layer => P201.off V A :=
      P201.meas_off.comp (measurable_const.prodMk measurable_id)
    exact P201.meas_diag
      (P201.meas_ix.comp (hm.prodMk measurable_const)) (fun j => P201.meas_lab j)

theorem conformalPullLayer_null {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {A : Layer}
    (hA : volume (A.trace ∩ points V) = 0) :
    volume ((conformalPullLayer U V f A).trace ∩ points U) = 0 := by
  let g := Function.invFunOn f (points U)
  have hg := Reversal.inverse_conformal (U := U) (V := V) hf
  have hs : (conformalPullLayer U V f A).trace ∩ points U ⊆ g '' (A.trace ∩ points V) := by
    rintro z ⟨hzA, hz⟩
    exact ⟨f z, ⟨(conformalPullLayer_mem_trace hf A hz).1 hzA, hf.2.mapsTo hz⟩,
      hf.2.injOn.leftInvOn_invFunOn hz⟩
  apply measure_mono_null hs
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hg.1.restrictScalars ℝ).mono inter_subset_right) hA

#print axioms measurable_conformalPullLayer
#print axioms conformalPullLayer_null

end CriticalFK.P38
