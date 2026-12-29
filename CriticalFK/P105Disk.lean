import CriticalFK.P105Probe
import CriticalFK.P105Norm

/-! P105: the disks cut off by the run of a branch in a new scale: the same up to automorphisms. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H cayley
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05
open QuantumZipper (H)
open P106 (Gen)
open S04 (DiskAut autMap cayley uncayley diskState)
open P88 (moved act autI)
open MoT.Anc6 (ofStrip)
open P112 (Cht)

variable {γ : ℝ}

section State
variable (h : S04.Subcritical γ) {f f' : S04.StripField} {θ : DiskAut} (e : ofStrip γ f' = moved γ θ (ofStrip γ f)) (H : ofStrip γ f ∈ fineSet h)
include h e H

theorem state_fine : ofStrip γ f' ∈ fineSet h := e ▸ fineSet_moved h θ H

theorem state_perimeter : ((diskState γ f').2.2 : Measure ℂ) univ = ((diskState γ f).2.2 : Measure ℂ) univ := by
  rw [P104.state_len h (fineSet_fine h H), P104.state_len h (fineSet_fine h (state_fine h e H)), e,
    ← P104.LM_cov h (fineSet_fine h H) θ, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]

omit H in
theorem state_unit : S05.unitField γ (diskState γ f') = chg γ dWin (autMap θ) (S05.unitField γ (diskState γ f)) := by
  rw [P104.unit_eq rfl, P104.unit_eq rfl, e, chg_comp γ P88.conf_uncayley (P88.conf_aut θ)]
  unfold moved
  rw [chg_comp γ (P88.conf_act θ) P88.conf_uncayley]
  refine S03S2.chg_congr' γ (fun w hw => ?_) _
  have hw1 : w ≠ 1 := P88.ne_one_of (P88.mem_disk.1 hw)
  show uncayley (autMap θ (S04.cayley (uncayley w))) = uncayley (autMap θ w)
  rw [P88.cayley_uncayley hw1]

/-- Invariant observations do not see the automorphism. -/
theorem state_root {F : S05.D → ℝ≥0∞} (hF : RootInvariant γ F) {p : ℂ} (hp : ‖p‖ = 1) :
    F (diskState γ f, autMap θ p) = F (diskState γ f', p) := by
  have H0 := fineSet_fine h H
  have H1 := fineSet_fine h (state_fine h e H)
  refine hF _ _ (autMap θ) (P104.supported h H0) (P104.supported h H1) (P104.aut_onto θ)
    (fun w hw => (P104.cont_autMap θ (mem_closedBall_zero_iff.1 hw)).continuousWithinAt) ?_ ?_ ?_
  · unfold rootSurface Srf.pull
    simp only
    rw [state_unit h e, ← P104.mark_aut θ hp.le]
  · show ((diskState γ f).2.1 : Measure ℂ) = ((diskState γ f').2.1 : Measure ℂ).map _
    rw [P104.state_area h H0, P104.state_area h H1, e, P104.AM_cov h H0 θ]
  · show ((diskState γ f).2.2 : Measure ℂ) = ((diskState γ f').2.2 : Measure ℂ).map _
    rw [P104.state_len h H0, P104.state_len h H1, e, P104.LM_cov h H0 θ]

end State

/-! ### Charts -/

/-- A conformal map of the disk onto itself is an automorphism on the disk. -/
theorem aut_of {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (Metric.ball 0 1)) (hb : BijOn f (Metric.ball 0 1) (Metric.ball 0 1)) :
    ∃ g : DiskAut, EqOn f (autMap g) (Metric.ball 0 1) := by
  obtain ⟨a, ha, ha0⟩ := hb.surjOn (Metric.mem_ball_self one_pos)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  obtain ⟨l, hl, K⟩ := Lib.N36_3.disk_automorphism (N := f) hd hb ha ha0
  refine ⟨⟨(a, l), ha1, hl⟩, fun z hz => ?_⟩
  rw [K z hz, P88.autMap_def]; unfold Lib.N36_3.diskMob; rw [mul_div_assoc]

/-- Two charts of the same region differ by an automorphism, up to the boundary. -/
theorem charts {U V : Set ℂ} {f f' : ℂ → ℂ} (c : Cht U f) (c' : Cht V f') (g : DiskAut) (hV : V ⊆ IGBlueprint.D) (hUV : autMap g '' V = U) :
    ∃ θ : DiskAut, ∀ z, ‖z‖ ≤ 1 → autMap g (f' z) = f (autMap θ z) := by
  have hle : ∀ z, ‖z‖ ≤ 1 → ‖f' z‖ ≤ 1 := fun z hz => by
    have h1 : f' z ∈ closure V := c'.img ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz)
    have h2 := closure_mono hV h1
    rw [P112.closureD] at h2
    exact mem_closedBall_zero_iff.1 h2
  have hinj : InjOn (autMap g) V := fun x hx y hy k => P88.aut_inj g (mem_ball_zero_iff.1 (hV hx)).le (mem_ball_zero_iff.1 (hV hy)).le k
  have hb : BijOn (autMap g ∘ f') (Metric.ball 0 1) U := BijOn.comp (hUV ▸ hinj.bijOn_image) c'.bij
  set k := Function.invFunOn f (Metric.ball 0 1)
  have hk : ∀ w ∈ U, k w ∈ Metric.ball (0 : ℂ) 1 ∧ f (k w) = w := fun w hw => by
    obtain ⟨z, hz, e⟩ := c.bij.surjOn hw
    exact ⟨Function.invFunOn_mem ⟨z, hz, e⟩, Function.invFunOn_eq ⟨z, hz, e⟩⟩
  have hkd : DifferentiableOn ℂ k U := by
    have := Lib.N28_2.differentiableOn_invFunOn_ball c.diff c.bij.injOn
    rwa [c.bij.image_eq] at this
  have hd1 : DifferentiableOn ℂ (autMap g ∘ f') (Metric.ball 0 1) :=
    (P88.autMap_diff g).comp c'.diff fun z hz => hV (c'.bij.mapsTo hz)
  have hkb : BijOn k U (Metric.ball 0 1) := by
    refine ⟨fun w hw => (hk w hw).1, fun x hx y hy e => ?_, fun z hz => ⟨f z, c.bij.mapsTo hz, ?_⟩⟩
    · rw [← (hk x hx).2, e, (hk y hy).2]
    · exact c.bij.injOn (hk _ (c.bij.mapsTo hz)).1 hz (hk _ (c.bij.mapsTo hz)).2
  obtain ⟨θ, hθ⟩ := aut_of (hkd.comp hd1 hb.mapsTo) (hkb.comp hb)
  have h1 : EqOn (autMap g ∘ f') (f ∘ autMap θ) (Metric.ball 0 1) := fun z hz => by
    show autMap g (f' z) = f (autMap θ z)
    rw [← hθ hz]
    exact ((hk _ (hb.mapsTo hz)).2).symm
  have hcl : ∀ k : DiskAut, MapsTo (autMap k) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun k z hz =>
    mem_closedBall_zero_iff.2 (P88.autMap_le k (mem_closedBall_zero_iff.1 hz))
  have h2 : ContinuousOn (autMap g ∘ f') (Metric.closedBall 0 1) :=
    (P88.autMap_cont g).comp c'.cont fun z hz => mem_closedBall_zero_iff.2 (hle z (mem_closedBall_zero_iff.1 hz))
  have h3 : ContinuousOn (f ∘ autMap θ) (Metric.closedBall 0 1) := c.cont.comp (P88.autMap_cont θ) (hcl θ)
  exact ⟨θ, fun z hz => h1.of_subset_closure h2 h3 Metric.ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
    (mem_closedBall_zero_iff.2 hz)⟩

/-! ### The fields of the cuts -/

/-- The strip field in the coordinate moved by `u`. -/
def slideF (γ u : ℝ) (h : S04.StripField) : S04.StripField := chg γ quantumStrip (fun z => z + u) h

/-- The strip field of a region. -/
def cutField (γ : ℝ) (h : S04.StripField) (f : ℂ → ℂ) : S04.StripField :=
  chg γ quantumStrip (f ∘ S04.compactify) (unitField γ (fieldParent h).1.1)

theorem conf_cht {U : Set ℂ} {f : ℂ → ℂ} (c : Cht U f) (hU : U ⊆ IGBlueprint.D) : Conf f dWin dWin := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [P104.ptsD]; exact c.diff
  · rw [P104.ptsD]; exact c.bij.injOn
  · rw [P104.ptsD] at hz ⊢; exact hU (c.bij.mapsTo hz)

theorem compactify_eq : S04.compactify = cayley ∘ Complex.exp := rfl

theorem conf_compactify : Conf S04.compactify quantumStrip dWin := P88.conf_cayley.comp S06O2.conf_exp

theorem unit_slide {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : Real.exp u = a) (h : S04.StripField) :
    unitField γ (fieldParent (slideF γ u h)).1.1 = chg γ dWin (autMap (sg a ha)) (unitField γ (fieldParent h).1.1) := by
  have hL : Conf (fun z => Complex.log (uncayley z)) dWin quantumStrip := S06P9.conf_log.comp P88.conf_uncayley
  show chg γ dWin (fun z => Complex.log (uncayley z)) (chg γ quantumStrip (fun z => z + (u : ℂ)) h) = chg γ dWin _ (chg γ dWin _ h)
  rw [chg_comp γ (S06P9.conf_add u) hL, chg_comp γ hL (P88.conf_aut _)]
  refine S03S2.chg_congr' γ (fun z hz => ?_) _
  obtain ⟨w, hw, rfl⟩ := mem_ball_im (show z ∈ IGBlueprint.D from by rw [P104.ptsD] at hz; exact hz)
  have hw0 : (0 : ℝ) < w.im := hw
  show Complex.log (uncayley (cayley w)) + (u : ℂ) = Complex.log (uncayley (autMap (sg a ha) (cayley w)))
  rw [sg_cayley ha hw0.le, uncayley_cayley' hw0.le, uncayley_cayley' (by simpa using mul_nonneg ha.le hw0.le)]
  have hw1 : w ≠ 0 := fun k => by rw [k] at hw0; simp at hw0
  rw [Complex.log_ofReal_mul ha hw1, ← hu, Real.log_exp, add_comm]

/-- The half-plane field of a region. -/
theorem ofStrip_cut {f : ℂ → ℂ} (hf : Conf f dWin dWin) (h : S04.StripField) :
    ofStrip γ (cutField γ h f) = chg γ hWin (f ∘ cayley) (unitField γ (fieldParent h).1.1) := by
  show chg γ hWin Complex.log (chg γ quantumStrip _ _) = _
  rw [chg_comp γ (hf.comp conf_compactify) S06P9.conf_log]
  refine S03S2.chg_congr' γ (fun w hw => ?_) _
  have hw0 : (0 : ℝ) < w.im := hw
  have hw1 : w ≠ 0 := fun k => by rw [k] at hw0; simp at hw0
  show f (cayley (Complex.exp (Complex.log w))) = f (cayley w)
  rw [Complex.exp_log hw1]

/-- **The field of a region of the new run is the moved field of the region of the old run.** -/
theorem cut_moved {U V : Set ℂ} {f f' : ℂ → ℂ} (c : Cht U f) (c' : Cht V f') (hU : U ⊆ IGBlueprint.D) (hV : V ⊆ IGBlueprint.D)
    {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : Real.exp u = a) (h : S04.StripField) {θ : DiskAut}
    (hθ : ∀ z, ‖z‖ ≤ 1 → autMap (sg a ha) (f' z) = f (autMap θ z)) :
    ofStrip γ (cutField γ (slideF γ u h) f') = moved γ θ (ofStrip γ (cutField γ h f)) := by
  rw [ofStrip_cut (conf_cht c' hV), ofStrip_cut (conf_cht c hU), unit_slide ha hu]
  unfold moved
  rw [chg_comp γ (P88.conf_aut _) ((conf_cht c' hV).comp P88.conf_cayley), chg_comp γ ((conf_cht c hU).comp P88.conf_cayley) (P88.conf_act θ)]
  refine S03S2.chg_congr' γ (fun w hw => ?_) _
  show autMap (sg a ha) (f' (cayley w)) = f (cayley (act θ w))
  rw [P88.cayley_act hw]
  exact hθ _ (cayley_le (show 0 < w.im from hw).le)

end CriticalFK.P105
