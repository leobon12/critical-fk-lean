import CriticalFK.P466Two
import CriticalFK.P466FillRest
import CriticalFK.P231Mean
import CriticalFK.P202Dirichlet

/-!
# The two-valued set of a window, read in a chart from the disk

`chart_loops`: if the field of the window `V`, read in the chart `χ` of the disk, is a free field with constant `c`, then the two-valued set of `V`
is the image of the two-valued set of the field read in the chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10 P25
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal

theorem dirichlet_of {V : Window} {χ : ℂ → ℂ} (hχ : IsConformalBijection χ (points dWin) (points V)) (hb : Bornology.IsBounded (points V)) :
    IsDirichletDomain V := by
  have hc : IsSimplyConnected (points V) :=
    InteractingSLE.isSimplyConnected_of_isConformalBijection dWin.isOpen hχ
      (show IsSimplyConnected (points dWin) by rw [ptsD]; exact InteractingSLE.isSimplyConnected_ball 0 one_pos)
  have hco : IsConnected (points V) := by
    rw [← hχ.2.image_eq, ptsD]
    refine ((Metric.isPreconnected_ball).image _ ?_) |> fun h => ⟨⟨χ 0, 0, Metric.mem_ball_self one_pos, rfl⟩, h⟩
    rw [show Metric.ball (0 : ℂ) 1 = points dWin from ptsD.symm]; exact hχ.1.continuousOn
  obtain ⟨f, hf⟩ := P202.uniformization_of V.isOpen hco hc (fun h => by
    have h' : points V = univ := h
    rw [h'] at hb; exact NormedSpace.unbounded_univ ℝ ℂ hb) (Homeomorph.refl _) fun w _ _ => by
      show DifferentiableAt ℂ (fun z => z) w
      exact differentiableAt_id
  rw [show ((Homeomorph.refl Sph : Sph → Sph) '' (pt '' (V : Set ℂ))) = onSphere V from image_id _] at hf
  exact Or.inl ⟨⟨f, hf⟩, hb⟩

/-- The field in a chart depends on the field in the image only. -/
theorem pull_res' {V : Window} (hV : V ≤ dWin) {f : ℂ → ℂ} (hf : IsConformalBijection f (points dWin) (points V)) (T : Fld dWin) :
    pullAdd dWin f (fun _ => 0) (restrictField V T) = pullAdd dWin f (fun _ => 0) T := by
  rw [← Lib.N21_2.pullAdd_id_restrict hV, Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hV continuousOn_const
    hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const]
  simp

variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] {c : ℝ}

theorem chart_loops (h1 : P201.TV) {V : Window} (hV : V ≤ dWin) {χ : ℂ → ℂ} (hχ : IsConformalBijection χ (points dWin) (points V))
    {J : Ω → Fld dWin} (hJ : Measurable J) (hl : κ.map (fun ω => pullAdd dWin χ (fun _ => 0) (J ω)) = levelLaw c) :
    ∀ᵐ ω ∂κ, ∀ z ∈ points dWin,
      (χ z ∈ (TW V c (restrictField V (J ω))).trace ↔ z ∈ (TW dWin c (pullAdd dWin χ (fun _ => 0) (J ω))).trace) ∧
      (z ∉ (TW dWin c (pullAdd dWin χ (fun _ => 0) (J ω))).trace →
        layerMean V (TW V c (restrictField V (J ω))) (χ z) = layerMean dWin (TW dWin c (pullAdd dWin χ (fun _ => 0) (J ω))) z) := by
  have hg := P201.gap_pos
  have i1 : 0 < 2 * heightGap := by linarith
  have i2 : 2 * heightGap ≤ 2 * heightGap + 2 * heightGap := by linarith
  have bd : Bornology.IsBounded (points dWin) := round_isJordanWindow.2
  have bV : Bornology.IsBounded (points V) := bd.subset hV
  have hc1 := P231.conf_cayley_bij
  set φ₁ := S04.cayley with hφ₁
  have hc2 : IsConformalBijection (χ ∘ φ₁) (points hWin) (points V) := ⟨hχ.1.comp hc1.1 hc1.2.mapsTo, hχ.2.comp hc1.2⟩
  set X₁ : Ω → Fld dWin := fun ω => pullAdd dWin χ (fun _ => 0) (J ω) with hX₁
  set X₂ : Ω → Fld V := fun ω => restrictField V (J ω) with hX₂
  have m₂ : Measurable X₂ := (P201.res_meas hV).comp hJ
  have e12 : ∀ ω, X₁ ω = P212.pull hχ (X₂ ω) := fun ω => by
    show pullAdd dWin χ (fun _ => 0) (J ω) = _
    rw [← pull_res' hV hχ]
    refine DFunLike.ext _ _ fun ψ => ?_
    rw [pullAdd_conf hχ]; simp; rfl
  have m₁ : Measurable X₁ := by
    rw [show X₁ = fun ω => P212.pull hχ (X₂ ω) from funext e12]; exact (P212.measurable_pull hχ).comp m₂
  have hi := SupercriticalConformalCovariance.Reversal.inverse_conformal hχ
  have e21 : ∀ ω, X₂ ω = P212.pull hi (X₁ ω) := fun ω => by
    rw [e12, P212.pull_pull hi hχ fun z hz => hχ.2.invOn_invFunOn.2 hz]
  have hadm : LQGMetric.ZBAdmissible dWin := LQGMetric.zbAdmissible_of_isBounded bd
  have l₂ : κ.map X₂ = gffLaw V fun _ => c := by
    rw [show X₂ = P212.pull hi ∘ X₁ from funext e21, ← Measure.map_map (P212.measurable_pull hi) m₁, hl]
    exact P212.pull_law hi hadm c
  have hf : ∀ ω, fieldH hc1 c (X₁ ω) = fieldH hc2 c (X₂ ω) := fun ω => by
    rw [fieldH_pull, fieldH_pull, e12, show P212.pull hχ (X₂ ω) = pullAdd dWin χ (fun _ => 0) (X₂ ω) from ?_]
    · rw [Lib.N4_6FieldCompose.pullAdd_comp hχ.1 hχ.2.injOn hχ.2.mapsTo continuousOn_const hc1.1 hc1.2.injOn hc1.2.mapsTo continuousOn_const]
      simp
    · refine DFunLike.ext _ _ fun ψ => ?_
      rw [pullAdd_conf hχ]; simp; rfl
  have F₁ := (h1.2 dWin round_isDirichletDomain c (2 * heightGap) (2 * heightGap) i1 i1 i2).1
  have F₂ := (h1.2 V (dirichlet_of hχ bV) c (2 * heightGap) (2 * heightGap) i1 i1 i2).1
  have q₁ : TwoValuedCoupling dWin c (2 * heightGap) (2 * heightGap) (κ.map fun ω => (X₁ ω, TW dWin c (X₁ ω))) := by
    have := F₁.2
    rwa [show gffLaw dWin (fun _ => c) = κ.map X₁ from hl.symm, Measure.map_map (show Measurable fun h => (h, TW dWin c h) from measurable_id.prodMk F₁.1) m₁] at this
  have q₂ : TwoValuedCoupling V c (2 * heightGap) (2 * heightGap) (κ.map fun ω => (X₂ ω, TW V c (X₂ ω))) := by
    have := F₂.2
    rwa [← l₂, Measure.map_map (show Measurable fun h => (h, TW V c h) from measurable_id.prodMk F₂.1) m₂] at this
  have key := two_charts hc1 hc2 bd bV m₁ m₂ hl hf (F₁.1.comp m₁) (F₂.1.comp m₂) i1 i1
    (measurable_iff_comap_le.1 (F₂.1.comp (comap_measurable X₂))) q₁ q₂
  filter_upwards [key] with ω hω z hz
  obtain ⟨w, hw, rfl⟩ := hc1.2.surjOn hz
  have hw' : w ∈ IGBlueprint.H := hw
  have k : ∀ S : Set ℂ, ∀ φ : ℂ → ℂ, w ∈ setH φ S ↔ φ w ∈ S := fun S φ => ⟨fun h => h.2, fun h => ⟨hw', h⟩⟩
  have k1 := (k _ φ₁).symm.trans ((Set.ext_iff.1 hω.1 w).trans (k _ (χ ∘ φ₁)))
  exact ⟨k1.symm, fun hn => (hω.2 w ⟨hw', fun h => hn ((k _ φ₁).1 h)⟩).symm⟩

end CriticalFK.P466
