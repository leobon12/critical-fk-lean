import CriticalFK.P100Flip
import CriticalFK.P100Good

/-! The disk of a cut region in two parents which differ by an automorphism: the two selected charts
differ by an automorphism of the unit disk, so the root-invariant data agree. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open S04 (DiskAut autMap uncayley)
open P88 (moved)
open P112 (Cht)

theorem exists_aut_ball {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : BijOn f (Metric.ball 0 1) (Metric.ball 0 1)) : ∃ g : DiskAut, EqOn f (autMap g) (Metric.ball 0 1) := by
  obtain ⟨a, ha, ha0⟩ := hb.surjOn (Metric.mem_ball_self one_pos)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  obtain ⟨l, hl, H⟩ := Lib.N36_3.disk_automorphism (N := f) (by rwa [P104.ball_eq]) (by rwa [P104.ball_eq])
    (by rwa [P104.ball_eq]) ha0
  refine ⟨⟨(a, l), ha1, hl⟩, fun z hz => ?_⟩
  rw [H z (by rwa [P104.ball_eq]), P88.autMap_def]; unfold Lib.N36_3.diskMob; rw [mul_div_assoc]

variable {U U' : Set ℂ} {F F' : ℂ → ℂ}

theorem Cht.closed (h : Cht U F) (hU : U ⊆ IGBlueprint.D) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖F z‖ ≤ 1 := by
  have h1 : F z ∈ closure U := h.img ▸ mem_image_of_mem F (mem_closedBall_zero_iff.2 hz)
  have h2 := closure_mono hU h1
  rw [P112.closureD] at h2
  exact mem_closedBall_zero_iff.1 h2

/-- **Two charts of corresponding regions.** -/
theorem chart_aut (A : DiskAut) (h : Cht U F) (h' : Cht U' F') (hU' : U' ⊆ IGBlueprint.D) (e : autMap A '' U' = U) :
    ∃ θ : DiskAut, ∀ z : ℂ, ‖z‖ ≤ 1 → F (autMap θ z) = autMap A (F' z) := by
  have hF : IsComponentChart U F := ⟨h.diff, h.bij⟩
  have hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, autMap A (F' z) ∈ U := fun z hz => e ▸ mem_image_of_mem _ (h'.bij.mapsTo hz)
  have hdA : ∀ w ∈ IGBlueprint.D, DifferentiableAt ℂ (autMap A) w := fun w hw =>
    ((P88.conf_aut A).diff.differentiableAt (dWin.isOpen.mem_nhds (P88.mem_disk.2 (mem_D.1 hw))))
  have hd : DifferentiableOn ℂ (fun z => inverseChart F (autMap A (F' z))) (Metric.ball 0 1) := by
    refine (P104.inverse_diff hF).comp (fun z hz => ?_) hin
    exact (hdA _ (hU' (h'.bij.mapsTo hz))).comp_differentiableWithinAt z (h'.diff z hz)
  have hb : BijOn (fun z => inverseChart F (autMap A (F' z))) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun z hz => (P112.inv_spec hF (hin z hz)).1, fun z hz w hw he => ?_, fun y hy => ?_⟩
    · have h1 := congrArg F he
      simp only at h1
      rw [(P112.inv_spec hF (hin z hz)).2, (P112.inv_spec hF (hin w hw)).2] at h1
      exact h'.bij.injOn hz hw (aut_inj A (mem_D.1 (hU' (h'.bij.mapsTo hz))).le (mem_D.1 (hU' (h'.bij.mapsTo hw))).le h1)
    · have h1 := h.bij.mapsTo hy
      rw [← e] at h1
      obtain ⟨u, hu, eu⟩ := h1
      obtain ⟨z, hz, rfl⟩ := h'.bij.surjOn hu
      refine ⟨z, hz, h.bij.injOn (P112.inv_spec hF (hin z hz)).1 hy ?_⟩
      rw [(P112.inv_spec hF (hin z hz)).2, eu]
  obtain ⟨θ, hθ⟩ := exists_aut_ball hd hb
  have h1 : EqOn (fun z => F (autMap θ z)) (fun z => autMap A (F' z)) (Metric.ball 0 1) := fun z hz => by
    show F (autMap θ z) = _
    rw [← hθ hz]; exact (P112.inv_spec hF (hin z hz)).2
  have c1 : ContinuousOn (fun z => F (autMap θ z)) (Metric.closedBall 0 1) :=
    h.cont.comp (aut_cont θ) fun z hz => mem_closedBall_zero_iff.2 (aut_le θ (mem_closedBall_zero_iff.1 hz))
  have c2 : ContinuousOn (fun z => autMap A (F' z)) (Metric.closedBall 0 1) :=
    (aut_cont A).comp h'.cont fun z hz => mem_closedBall_zero_iff.2 (Cht.closed h' hU' (mem_closedBall_zero_iff.1 hz))
  have h2 := h1.of_subset_closure c1 c2 Metric.ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  exact ⟨θ, fun z hz => h2 (mem_closedBall_zero_iff.2 hz)⟩

theorem Cht.conf (h : Cht U F) (hU : U ⊆ IGBlueprint.D) : Conf F dWin dWin := by
  refine ⟨by rw [P104.ptsD]; exact h.diff, by rw [P104.ptsD]; exact h.bij.injOn, fun z hz => ?_⟩
  rw [P104.ptsD] at hz ⊢; exact hU (h.bij.mapsTo hz)

/-- the fields of the two disks -/
theorem child_unit {γ : ℝ} {A θ : DiskAut} {d d' : S04.DiskState} (h : Cht U F) (hU : U ⊆ IGBlueprint.D) (h' : Cht U' F')
    (hU' : U' ⊆ IGBlueprint.D) (hf : unitField γ d' = chg γ dWin (autMap A) (unitField γ d))
    (hθ : ∀ z : ℂ, ‖z‖ ≤ 1 → F (autMap θ z) = autMap A (F' z)) :
    unitField γ (pulledDisk γ d' F') = chg γ dWin (autMap θ) (unitField γ (pulledDisk γ d F)) := by
  rw [P104.unit_pulled γ d' (Cht.conf h' hU'), P104.unit_pulled γ d (Cht.conf h hU), hf,
    chg_comp γ (P88.conf_aut A) (Cht.conf h' hU'), chg_comp γ (Cht.conf h hU) (P88.conf_aut θ)]
  exact S03S2.chg_congr' γ (fun z hz => (hθ z (P88.mem_disk.1 hz).le).symm) _

variable {γ : ℝ} {B : Set HField}

/-- **Two good disks with equivalent fields**: also the measures are carried. -/
theorem state_corr (h : Subcritical γ) (hB : Nice γ B) {θ : DiskAut} {f f' : S04.StripField} (hf : ofStrip γ f ∈ B)
    (hu : unitField γ (S04.diskState γ f') = chg γ dWin (autMap θ) (unitField γ (S04.diskState γ f))) :
    ofStrip γ f' ∈ B ∧ DiskDataSupported (S04.diskState γ f) ∧ DiskDataSupported (S04.diskState γ f') ∧
      ((S04.diskState γ f).2.1 : Measure ℂ) = ((S04.diskState γ f').2.1 : Measure ℂ).map (autMap θ) ∧
      ((S04.diskState γ f).2.2 : Measure ℂ) = ((S04.diskState γ f').2.2 : Measure ℂ).map (autMap θ) := by
  have h4 := P107.sub4 h
  have e : ofStrip γ f' = moved γ θ (ofStrip γ f) := moved_unit γ θ hu
  have hf' : ofStrip γ f' ∈ B := by rw [e]; exact hB.inv _ _ hf
  have H := hB.fine _ hf
  have H' := hB.fine _ hf'
  refine ⟨hf', P104.supported h4 H, P104.supported h4 H', ?_, ?_⟩
  · rw [P104.state_area h4 H, P104.state_area h4 H', e, P104.AM_cov h4 H]
  · rw [P104.state_len h4 H, P104.state_len h4 H', e, P104.LM_cov h4 H]

theorem len_corr (h : Subcritical γ) (hB : Nice γ B) {θ : DiskAut} {f f' : S04.StripField} (hf : ofStrip γ f ∈ B)
    (hu : unitField γ (S04.diskState γ f') = chg γ dWin (autMap θ) (unitField γ (S04.diskState γ f))) :
    ((S04.diskState γ f).2.2 : Measure ℂ) univ = ((S04.diskState γ f').2.2 : Measure ℂ) univ := by
  rw [(state_corr h hB hf hu).2.2.2.2, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]

theorem root_corr (h : Subcritical γ) (hB : Nice γ B) {θ : DiskAut} {f f' : S04.StripField} (hf : ofStrip γ f ∈ B)
    (hu : unitField γ (S04.diskState γ f') = chg γ dWin (autMap θ) (unitField γ (S04.diskState γ f))) {p p' : ℂ} (hp' : ‖p'‖ ≤ 1)
    (hp : autMap θ p' = p) {V : Type} {G : S05.D → V} (hG : RootInvariant γ G) :
    G (S04.diskState γ f, p) = G (S04.diskState γ f', p') := by
  obtain ⟨-, a, b, c1, c2⟩ := state_corr h hB hf hu
  refine hG _ _ (autMap θ) a b (P107.aut_onto θ) (P107.cont_aut θ) ?_ c1 c2
  unfold rootSurface Srf.pull
  have e2 : bdryMark dWin p' = (bdryMark dWin p).comap (autMap θ) ⊓ 𝓟 (points dWin) := by
    rw [← hp]; exact P107.mark_aut θ hp'
  simp only
  rw [hu, e2]

theorem mark_corr (h : Subcritical γ) (hB : Nice γ B) {θ : DiskAut} {f f' : S04.StripField} (hf : ofStrip γ f ∈ B)
    (hu : unitField γ (S04.diskState γ f') = chg γ dWin (autMap θ) (unitField γ (S04.diskState γ f))) {p p' q q' : ℂ} (hp' : ‖p'‖ ≤ 1)
    (hp : autMap θ p' = p) (hq' : ‖q'‖ ≤ 1) (hq : autMap θ q' = q) {V : Type} {G : MarkedD → V} (hG : MarkInvariant γ G) :
    G ((S04.diskState γ f, p), q) = G ((S04.diskState γ f', p'), q') := by
  obtain ⟨-, a, b, c1, c2⟩ := state_corr h hB hf hu
  refine hG _ _ (autMap θ) a b (P107.aut_onto θ) (P107.cont_aut θ) ?_ c1 c2
  unfold markedSurface Srf.pull
  have e2 : (![bdryMark dWin p', bdryMark dWin q'] : Fin 2 → Filter ℂ) =
      fun i => (![bdryMark dWin p, bdryMark dWin q] i).comap (autMap θ) ⊓ 𝓟 (points dWin) := by
    funext i; fin_cases i
    · show bdryMark dWin p' = _; rw [← hp]; exact P107.mark_aut θ hp'
    · show bdryMark dWin q' = _; rw [← hq]; exact P107.mark_aut θ hq'
  simp only
  rw [hu, e2]

end CriticalFK.P100
#print axioms CriticalFK.P100.chart_aut
#print axioms CriticalFK.P100.mark_corr
