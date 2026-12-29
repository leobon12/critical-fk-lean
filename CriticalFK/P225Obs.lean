import CriticalFK.P225Adm
import CriticalFK.P225Abs
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N34_4OfChordMeas
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# P225: the observed field

`obs U W T g`: the field `g` of the window `U`, read in the chart of the code `T` in the region `W`. `exists_obs`: a measurable form.
`obs_plane`: it does not depend on the window. `back`: the field of the window from the field of the half-plane. `obs_move`: the field of
the window read in the chart of the code is the field after the cut read through the coordinate change.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The field read in the chart. -/
def obs (U : Window) (W : Set ℂ) (T : ProtectionCode) (g : Fld U) : Fld (win W) :=
  pullAdd (win W) (localCoord T.chart) (fun _ => -T.mean * S10.heightGap) g

/-- The codes whose chart sends the region into the window. -/
structure Sees (U : Window) (W : Set ℂ) (T : ProtectionCode) : Prop where
  diff : DifferentiableOn ℂ (localCoord T.chart) W
  inj : InjOn (localCoord T.chart) W
  maps : MapsTo (localCoord T.chart) W (points U)

theorem exists_obs (U : Window) {W : Set ℂ} (hW : IsOpen W) :
    ∃ m : ProtectionCode × Fld U → Fld (win W), Measurable m ∧ ∀ T g, Sees U W T → m (T, g) = obs U W T g := by
  have e : points (win W) = W := win_eq hW
  let Ω := {T : ProtectionCode // Sees U W T}
  have h1 : Measurable fun p : Fld U × Ω => pullAdd (win W) (localCoord p.2.1.chart) (fun _ => -p.2.1.mean * S10.heightGap) p.1 := by
    refine N29_2.measurable_pullAdd_chartFamily (Ω := Ω) (fun T => localCoord T.1.chart) (fun T _ => -T.1.mean * S10.heightGap)
      (fun T => ?_) (fun T => ?_) (fun T => ?_) (fun z _ => ?_) (fun T => continuousOn_const) (fun z _ => ?_)
    · rw [e]; exact T.2.diff
    · rw [e]; exact T.2.inj
    · rw [e]; exact T.2.maps
    · exact IGBlueprint.Lib.N34_4.OfChordMeas.measurable_value.comp ((measurable_chart (pt z)).comp measurable_subtype_coe)
    · exact ((measurable_mean.comp measurable_subtype_coe).neg).mul_const _
  have h2 : Measurable fun p : {p : ProtectionCode × Fld U // Sees U W p.1} => obs U W p.1.1 p.1.2 :=
    h1.comp (g := fun p : Fld U × Ω => obs U W p.2.1 p.1) (f := fun p : {p : ProtectionCode × Fld U // Sees U W p.1} => (p.1.2, (⟨p.1.1, p.2⟩ : Ω)))
      ((measurable_snd.comp measurable_subtype_coe).prodMk (Measurable.subtype_mk (measurable_fst.comp measurable_subtype_coe)))
  obtain ⟨m, hm, h3⟩ := extend h2
  exact ⟨m, hm, fun T g h => h3 ⟨(T, g), h⟩⟩

variable {U V : Window} {W : Set ℂ} {T : ProtectionCode}

theorem obs_plane (hW : IsOpen W) (h : Sees V W T) (k : PlaneField) :
    obs V W T (restrictField V k) = pullAdd (win W) (localCoord T.chart) (fun _ => -T.mean * S10.heightGap) k := by
  have e : points (win W) = W := win_eq hW
  unfold obs
  rw [← N21_2.pullAdd_id_restrict le_top, N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (mapsTo_univ _ _) continuousOn_const
    (by rw [e]; exact h.diff) (by rw [e]; exact h.inj) (by rw [e]; exact h.maps) continuousOn_const]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z _ => rfl) (fun z _ => ?_)
  exact zero_add _

theorem obs_pull (hW : IsOpen W) (hWH : W ⊆ H) (hT : IsConformalBijection (localCoord T.chart) H (points T.domain)) (k : PlaneField) :
    restrictField (win W) (pullAdd hWin (localCoord T.chart) (fun _ => -T.mean * S10.heightGap) k) =
      pullAdd (win W) (localCoord T.chart) (fun _ => -T.mean * S10.heightGap) k := by
  have e : points (win W) = W := win_eq hW
  have hle : win W ≤ hWin := fun z hz => hWH (e.subset hz)
  exact N21_2.restrictField_pullAdd hle hT.1 hT.2.injOn (mapsTo_univ _ _) continuousOn_const k

theorem inv_conf {f₀ : SphereMap} {U : Window} (hf : IsConformalBijection (localCoord f₀) H (points U)) :
    IsConformalBijection (Function.invFunOn (localCoord f₀) H) (points U) H :=
  InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hf

/-- The field of the window from the field of the half-plane. -/
def back (U : Window) (f₀ : SphereMap) (c : ℝ) (h : HField) : Fld U :=
  pullAdd U (Function.invFunOn (localCoord f₀) H) (fun _ => c * S10.heightGap) h

variable {f₀ : SphereMap} {c : ℝ}

theorem measurable_back (hf : IsConformalBijection (localCoord f₀) H (points U)) : Measurable (back U f₀ c) := by
  have h := inv_conf hf
  exact P226.measurable_pullAdd (U := hWin) (V := U) h.1 h.2.injOn h.2.mapsTo continuousOn_const

theorem back_eq (hf : IsConformalBijection (localCoord f₀) H (points U)) (g : Fld U) :
    back U f₀ c (pullAdd hWin (localCoord f₀) (fun _ => -(c * S10.heightGap)) g) = g := by
  have h := inv_conf hf
  unfold back
  rw [N4_6FieldCompose.pullAdd_comp (V := hWin) hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const h.1 h.2.injOn h.2.mapsTo continuousOn_const]
  have h1 : pullAdd U id (fun _ => 0) g = g := by rw [N21_2.pullAdd_id_restrict le_rfl, N21_2.restrictField_self]
  conv_rhs => rw [← h1]
  refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => ?_) (fun z _ => ?_)
  · exact Function.invFunOn_eq (hf.2.surjOn hz)
  · exact neg_add_cancel _

/-- **The field after the cut.** -/
theorem obs_move (hf : IsConformalBijection (localCoord f₀) H (points U)) {φ ψ : SphereMap} (hφ : T.chart = φ) {D R : Region} {O O' : Set ℂ}
    (hO : IsOpen O) (hsub : Wr O ⊆ Wr O') (C : Chg φ ψ D R (Wr O') (Jr O')) (hS : Sees U (Wr O) T) (hc : T.mean = c) {e : ℂ → ℂ}
    (he : DifferentiableOn ℂ e H) (hei : InjOn e H) (hem : MapsTo e H H) (heq : ∀ z ∈ H, ψ (pt z) = f₀ (pt (e z))) (h : HField) :
    obs U (Wr O) T (back U f₀ c h) = pullAdd (win (Wr O)) (mv φ ψ (Wr O')) (fun _ => 0) (pullAdd hWin e (fun _ => 0) h) := by
  subst hφ hc
  have hi := inv_conf hf
  have e2 : points (win (Wr O)) = Wr O := win_eq (Wr_open hO)
  have hm : MapsTo (mv T.chart ψ (Wr O')) (Wr O) H := C.mv_maps.mono_left hsub
  unfold obs back
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := U) hi.1 hi.2.injOn hi.2.mapsTo continuousOn_const (by rw [e2]; exact hS.diff) (by rw [e2]; exact hS.inj)
      (by rw [e2]; exact hS.maps) continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) he hei hem continuousOn_const (by rw [e2]; exact C.mv_diff.mono hsub)
      (by rw [e2]; exact C.mv_inj.mono hsub) (by rw [e2]; exact hm) continuousOn_const]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) (fun z _ => ?_)
  · rw [e2] at hz
    have h1 := hm hz
    have h2 : localCoord f₀ (e (mv T.chart ψ (Wr O') z)) = localCoord T.chart z := by
      show value (f₀ (pt _)) = value (T.chart (pt z))
      rw [← heq _ h1, (C.pt_mv (hsub hz)).1, (C.pre_mem (hsub hz)).2]
    show Function.invFunOn (localCoord f₀) H (localCoord T.chart z) = e (mv T.chart ψ (Wr O') z)
    rw [← h2]
    exact hf.2.injOn.leftInvOn_invFunOn (hem h1)
  · show T.mean * S10.heightGap + -T.mean * S10.heightGap = 0 + 0
    ring

end CriticalFK.P225
