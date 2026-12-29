import CriticalFK.P38ConformalCharts
import CriticalFK.P38HeightTree

/-! Conformal compatibility is a jointly measurable local property.
This allows its deterministic-domain theorem to be used in random cells. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38
open S10

theorem conformalPullWindow_mono {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {W Z : Window} (hWZ : W ≤ Z) :
    conformalPullWindow hf W ≤ conformalPullWindow hf Z :=
  fun _ hz => ⟨hz.1, hWZ hz.2⟩

def ConformalCompatible {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (W : Window) (c : ℝ) (k : Fld W) : Prop :=
  ∀ hWV : W ≤ V,
    let D := conformalPullWindow hf W
    let B := rootLayer D c (distPullback (conformalPullWindow_bijection hf hWV) k)
    let A := conformalPullLayer D W f (rootLayer W c k)
    B.trace = A.trace ∧ ∀ i, CellIndex D A i → B.label i = A.label i

theorem restrict_conformal_subdomain {U V Z W : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (hWV : W ≤ V) (hWZ : W ≤ Z) (k : Fld Z) :
    restrictField (conformalPullWindow hf W)
        (distPullback (conformalPullWindow_bijection hf (show V ⊓ Z ≤ V from inf_le_left))
          (restrictField (V ⊓ Z) k)) =
      distPullback (conformalPullWindow_bijection hf hWV) (restrictField W k) := by
  rw [restrict_distPullback _ _ (conformalPullWindow_mono hf (le_inf hWV hWZ))
    (le_inf hWV hWZ), P202.restrict_restrict inf_le_right (le_inf hWV hWZ)]

def conformalAmbientField {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (Z : Window) (k : Fld Z) :
    Fld (conformalPullWindow hf (V ⊓ Z)) :=
  distPullback (conformalPullWindow_bijection hf inf_le_left) (restrictField (V ⊓ Z) k)

def conformalTargetLayer {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (Z : Window) (p : Window × ℝ × Fld Z) : Layer :=
  conformalPullLayer (conformalPullWindow hf p.1) p.1 f (P202.firstLayer Z p)

def conformalSourceLayer {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (Z : Window) (p : Window × ℝ × Fld Z) : Layer :=
  P202.firstLayer (conformalPullWindow hf (V ⊓ Z))
    (conformalPullWindow hf p.1, p.2.1, conformalAmbientField hf Z p.2.2)

theorem measurable_conformalTargetLayer {U V : Window} {f : ℂ → ℂ}
    (hF : TwoValuedFamilySpec twoValuedFamily) (hf : IsConformalBijection f U V) (Z : Window) :
    Measurable (conformalTargetLayer hf Z) := by
  have hp : Measurable (fun p : Window × ℝ × Fld Z => (p.1, P202.firstLayer Z p)) :=
    measurable_fst.prodMk (P202.measurable_firstLayer hF Z)
  change Measurable ((fun q : Window × Layer =>
    conformalPullLayer (conformalPullWindow hf q.1) q.1 f q.2) ∘
      (fun p : Window × ℝ × Fld Z => (p.1, P202.firstLayer Z p)))
  exact Measurable.comp (measurable_conformalPullLayer_varying hf) hp

theorem measurable_conformalSourceLayer {U V : Window} {f : ℂ → ℂ}
    (hF : TwoValuedFamilySpec twoValuedFamily) (hf : IsConformalBijection f U V) (Z : Window) :
    Measurable (conformalSourceLayer hf Z) := by
  have hK : Measurable (conformalAmbientField hf Z) :=
    (measurable_distPullback (conformalPullWindow_bijection hf inf_le_left)).comp
      (Lib.N2_3R.measurable_restrictField inf_le_right)
  exact (P202.measurable_firstLayer hF _).comp
    (((measurable_conformalPullWindow hf).comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk (hK.comp measurable_snd.snd)))

theorem conformalTargetLayer_of_le {U V Z : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {p : Window × ℝ × Fld Z} (hp : p.1 ≤ Z) :
    conformalTargetLayer hf Z p = conformalPullLayer (conformalPullWindow hf p.1) p.1 f
      (rootLayer p.1 p.2.1 (restrictField p.1 p.2.2)) := by
  unfold conformalTargetLayer
  rw [P202.firstLayer_of_le hp]

theorem conformalSourceLayer_of_le {U V Z : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {p : Window × ℝ × Fld Z}
    (hpZ : p.1 ≤ Z) (hpV : p.1 ≤ V) :
    conformalSourceLayer hf Z p = rootLayer (conformalPullWindow hf p.1) p.2.1
      (distPullback (conformalPullWindow_bijection hf hpV) (restrictField p.1 p.2.2)) := by
  unfold conformalSourceLayer
  rw [P202.firstLayer_of_le (conformalPullWindow_mono hf (le_inf hpV hpZ))]
  change rootLayer _ _ (restrictField _ (conformalAmbientField hf Z p.2.2)) = _
  unfold conformalAmbientField
  rw [restrict_conformal_subdomain hf hpV hpZ]

theorem measurableSet_conformal_labels {U V : Window} {f : ℂ → ℂ}
    (hF : TwoValuedFamilySpec twoValuedFamily) (hf : IsConformalBijection f U V) (Z : Window) :
    MeasurableSet {p : Window × ℝ × Fld Z |
      ∀ i, CellIndex (conformalPullWindow hf p.1) (conformalTargetLayer hf Z p) i →
        (conformalSourceLayer hf Z p).label i = (conformalTargetLayer hf Z p).label i} := by
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hA := measurable_conformalTargetLayer hF hf Z
  have hB := measurable_conformalSourceLayer hF hf Z
  exact ((((measurable_conformalPullWindow hf).comp measurable_fst).prodMk hA)
    (P202.measurableSet_cellIndex i)).imp
      (measurableSet_eq_fun ((P201.meas_lab i).comp hB) ((P201.meas_lab i).comp hA))

theorem measurable_conformalCompatible {U V : Window} {f : ℂ → ℂ}
    (hF : TwoValuedFamilySpec twoValuedFamily) (hf : IsConformalBijection f U V) :
    MeasurableLocalProperty (ConformalCompatible hf) := by
  intro Z
  let A := conformalTargetLayer hf Z
  let B := conformalSourceLayer hf Z
  have hA : Measurable A := measurable_conformalTargetLayer hF hf Z
  have hB : Measurable B := measurable_conformalSourceLayer hF hf Z
  have ht := measurableSet_layer_trace_eq hB hA
  have hl := measurableSet_conformal_labels hF hf Z
  have hZ : MeasurableSet {p : Window × ℝ × Fld Z | p.1 ≤ Z} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window Z)
  have hV : MeasurableSet {p : Window × ℝ × Fld Z | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  convert hZ.inter (hV.imp (ht.inter hl)) using 1
  ext p
  change (p.1 ≤ Z ∧ ConformalCompatible hf p.1 p.2.1 (restrictField p.1 p.2.2)) ↔
    p.1 ≤ Z ∧ (p.1 ≤ V → (B p).trace = (A p).trace ∧
      ∀ i, CellIndex (conformalPullWindow hf p.1) (A p) i →
        (B p).label i = (A p).label i)
  by_cases hpZ : p.1 ≤ Z
  · by_cases hpV : p.1 ≤ V
    · have heA : A p = conformalPullLayer (conformalPullWindow hf p.1) p.1 f
          (rootLayer p.1 p.2.1 (restrictField p.1 p.2.2)) :=
        conformalTargetLayer_of_le hf hpZ
      have heB : B p = rootLayer (conformalPullWindow hf p.1) p.2.1
          (distPullback (conformalPullWindow_bijection hf hpV) (restrictField p.1 p.2.2)) :=
        conformalSourceLayer_of_le hf hpZ hpV
      rw [heA, heB]
      exact ⟨fun q => ⟨q.1, fun _ => q.2 hpV⟩,
        fun q => ⟨q.1, fun _ => q.2 hpV⟩⟩
    · exact ⟨fun q => ⟨q.1, fun hp => (hpV hp).elim⟩,
        fun q => ⟨q.1, fun hp => (hpV hp).elim⟩⟩
  · exact ⟨fun q => (hpZ q.1).elim, fun q => (hpZ q.1).elim⟩

theorem s43_ae_conformalCompatible (h : S43.U6_1a)
    {U V : Window} (hU : Bornology.IsBounded (points U))
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V))
    (W : Window) (hW : S43.BoundedDisk W) (c : ℝ) :
    ∀ᵐ k ∂gffLaw W (fun _ => c), ConformalCompatible (conformal_localCoord hf) W c k := by
  by_cases hWV : W ≤ V
  · have hD := conformalPullWindow_boundedDisk hU (conformal_localCoord hf) hWV hW
    have hfw := conformalPullWindow_uniformization hU f hf hWV hW
    have hgap : 0 < heightGap := by unfold heightGap; positivity
    filter_upwards [s43_twoValued_conformal h hD hW f hfw c
      (2 * heightGap) (2 * heightGap) (by positivity) (by positivity) (by linarith)] with k hk
    intro _
    exact hk
  · exact ae_of_all _ fun _ hWV' => (hWV hWV').elim

theorem s43_ae_node_conformalCompatible (h : S43.U6_1a)
    {U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V)) (c : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => c), ∀ s, ActiveNode V c k s →
      ConformalCompatible (conformal_localCoord hf)
        (nodeState V c k s).1 (nodeState V c k s).2
        (restrictField (nodeState V c k s).1 k) :=
  ae_all_node_properties h.1 (measurable_conformalCompatible h.1 (conformal_localCoord hf))
    (s43_ae_conformalCompatible h hU.2 f hf) hV c

#print axioms measurable_conformalCompatible
#print axioms s43_ae_conformalCompatible
#print axioms s43_ae_node_conformalCompatible

end CriticalFK.P38
