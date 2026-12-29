import CriticalFK.P53SmoothClass
import CriticalFK.P53Chart
import IGBlueprint.Lib.N21_2PullRestrict

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.S03F1 MoT.S03S2

theorem comp_shift {U V : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U)
    (h : Fld U) (c : ℝ) : comp V f (shift h c) = shift (comp V f h) c :=
  Lib.N21_2.pullAdd_shift_window hf.diff hf.inj hf.maps continuousOn_const h c

theorem pin_comp_pin {U V : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U)
    (ρ : Test U) (σ : Test V) (hσ : (∫ z, σ z) = 1) (h : Fld U) :
    pin σ (comp V f (pin ρ h)) = pin σ (comp V f h) := by
  change pin σ (comp V f (shift h (-(h ρ)))) = _
  rw [comp_shift hf]
  exact P02.centered_shift σ hσ _ _

theorem rest_comp {U V W : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U)
    (hWV : W ≤ V) (h : Fld U) : restrictField W (comp V f h) = comp W f h :=
  Lib.N21_2.restrictField_pullAdd hWV hf.diff hf.inj hf.maps continuousOn_const h

theorem reference_comp_ac {D E B W : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f D E) (hD : Greenian D) (hE : Greenian E)
    (hBD : insideCompactly B D) (hWE : insideCompactly W E)
    (hB : (points B).Nonempty) (hBW : MoT.ConfOnto f B W)
    (ρ : Test W) (hρ : (∫ z, ρ z) = 1) (σ : Test B) (hσ : (∫ z, σ z) = 1) :
    (pinnedReference W ρ).map (fun h => pin σ (comp B f h)) ≪ pinnedReference B σ := by
  have hsubBD : B ≤ D := subset_closure.trans hBD.2
  have hsubWE : W ≤ E := subset_closure.trans hWE.2
  have hW := hB.image f
  rw [hBW.2.image_eq] at hW
  have he := pinned_gff_equivalent hE hWE hW ρ hρ
  have hb := pinned_gff_equivalent hD hBD hB σ hσ
  have hm : Measurable (fun h : Fld W => pin σ (comp B f h)) :=
    (measurable_pin σ).comp (measurable_comp hBW.conf)
  have ha := he.2.map hm
  have hg := MoT.S03S2.comp_zb hf.conf hf.2.image_eq
    (Lib.N25_2.gff_gffLaw hE.2 locallyIntegrableOn_zero)
  have hl : (gffLaw E 0).map (comp D f) = gffLaw D 0 :=
    Lib.N25_2.map_eq_gffLaw_zero hD.2 (gff_iff_zb.mp hg).2
  have heq : (((gffLaw E 0).map (fun h => pin ρ (restrictField W h))).map
      (fun h => pin σ (comp B f h))) = (gffLaw D 0).map (fun h => pin σ (restrictField B h)) := by
    rw [Measure.map_map hm (P40.measurable_pin_restrict hsubWE ρ), ← hl,
      Measure.map_map (P40.measurable_pin_restrict hsubBD σ) (measurable_comp hf.conf)]
    congr 1
    funext h
    simp only [Function.comp_apply, pin_comp_pin hBW.conf ρ σ hσ,
      comp_rest hBW.conf hsubWE, rest_comp hf.conf hsubBD]
  rw [heq] at ha
  exact ha.trans hb.1

theorem localAC_comp_patch {U V D E B W : Window} {P : Measure (Fld U)}
    {f : ℂ → ℂ} (hf : MoT.Conf f V U) (hDV : D ≤ V)
    (hDE : MoT.ConfOnto f D E) (hD : Greenian D) (hE : Greenian E)
    (hBD : insideCompactly B D) (hWE : insideCompactly W E)
    (hB : (points B).Nonempty) (hBW : MoT.ConfOnto f B W)
    {ρ : Test W} (H : PinnedAC P W ρ) (σ : Test B) (hσ : (∫ z, σ z) = 1) :
    PinnedAC (P.map (comp V f)) B σ := by
  have hBD' : B ≤ D := subset_closure.trans hBD.2
  have hBV := hBD'.trans hDV
  have ht := (measurable_pin σ).comp (measurable_comp hBW.conf)
  have ha := (H.2.2.map ht).trans
    (reference_comp_ac hDE hD hE hBD hWE hB hBW ρ H.2.1 σ hσ)
  rw [Measure.map_map ht (P40.measurable_pin_restrict H.1 ρ)] at ha
  refine ⟨hBV, hσ, ?_⟩
  rw [Measure.map_map (P40.measurable_pin_restrict hBV σ) (measurable_comp hf)]
  simpa only [Function.comp_def, pin_comp_pin hBW.conf ρ σ hσ,
    comp_rest hBW.conf H.1, rest_comp hf hBV] using ha

theorem localAC_comp {U V : Window} {P : Measure (Fld U)} (H : LocalAC U P)
    {f : ℂ → ℂ} (hf : MoT.ConfOnto f V U) : LocalAC V (P.map (comp V f)) := by
  apply (P40.D2_1_of V _).mpr
  intro x hx
  obtain ⟨A, ρA, hxA, hA, -⟩ := (P40.D2_1_of U P).mp H (f x) (hf.2.mapsTo hx)
  have hn : points V ∩ f ⁻¹' points A ∈ 𝓝 x :=
    inter_mem (V.isOpen.mem_nhds hx)
      ((hf.1.continuousOn.continuousAt (V.isOpen.mem_nhds hx)).preimage_mem_nhds
        (A.isOpen.mem_nhds hxA))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let D := diskWindow x (r / 2)
  let B := diskWindow x (r / 4)
  have hDcl : closure (points D) ⊆ points V ∩ f ⁻¹' points A :=
    (disk_inside (show r / 2 < r by linarith)).2.trans hball
  have hDV : D ≤ V := subset_closure.trans (hDcl.trans inter_subset_left)
  have hBD : insideCompactly B D := disk_inside (by linarith)
  have hBV : B ≤ V := (subset_closure.trans hBD.2).trans hDV
  let E : Window := ⟨f '' points D, MoT.S03A4.conf_opn hf.conf _ hDV D.isOpen⟩
  let W : Window := ⟨f '' points B, MoT.S03A4.conf_opn hf.conf _ hBV B.isOpen⟩
  have hDE : MoT.ConfOnto f D E :=
    ⟨hf.1.mono hDV, (hf.2.injOn.mono hDV).bijOn_image⟩
  have hBW : MoT.ConfOnto f B W :=
    ⟨hf.1.mono hBV, (hf.2.injOn.mono hBV).bijOn_image⟩
  have hDc : IsCompact (closure (points D)) := Metric.isBounded_ball.isCompact_closure
  have hEc : IsCompact (f '' closure (points D)) :=
    hDc.image_of_continuousOn (hf.1.continuousOn.mono (hDcl.trans inter_subset_left))
  have hEb : Bornology.IsBounded (points E) := hEc.isBounded.subset (image_mono subset_closure)
  have hB : (points B).Nonempty := ⟨x, Metric.mem_ball_self (by linarith)⟩
  have hD : Greenian D := disk_greenian x (by linarith)
  have hE : Greenian E :=
    ⟨⟨f x, mem_image_of_mem f (Metric.mem_ball_self (by linarith))⟩,
      LQGMetric.zbAdmissible_of_isBounded hEb⟩
  have hBc : IsCompact (f '' closure (points B)) :=
    hBD.1.image_of_continuousOn (hf.1.continuousOn.mono (hBD.2.trans hDV))
  have hWcl : closure (points W) ⊆ f '' closure (points B) :=
    closure_minimal (image_mono subset_closure) hBc.isClosed
  have hWE : insideCompactly W E :=
    ⟨hBc.of_isClosed_subset isClosed_closure hWcl, hWcl.trans (image_mono hBD.2)⟩
  have hWA : W ≤ A := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hDcl (subset_closure ((subset_closure.trans hBD.2) hz))).2
  have hW : (points W).Nonempty := hB.image f
  have hρ := Lib.N25_2Pin.mass_unitTest hW
  have hσ := Lib.N25_2Pin.mass_unitTest hB
  have hp := P54.pinnedAC_mono hA hWA (unitTest W) hρ
  refine ⟨B, unitTest B, Metric.mem_ball_self (by linarith),
    localAC_comp_patch hf.conf hDV hDE hD hE hBD hWE hB hBW hp _ hσ,
    P40.measurable_pin_restrict hBV _⟩

theorem corr_contDiff {U V : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U) (γ : ℝ) :
    ContDiffOn ℝ 1 (MoT.corr γ f) (points V) := by
  have hh : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖deriv f z‖) (points V) :=
    fun z hz => ((hf.diff.deriv V.isOpen).analyticOnNhd V.isOpen z hz).harmonicAt_log_norm
      (hf.deriv_ne hz)
  exact contDiffOn_const.mul (hh.contDiffOn.of_le (by norm_num))

theorem localAC_chg {U V : Window} {P : Measure (Fld U)} (H : LocalAC U P)
    {f : ℂ → ℂ} (hf : MoT.ConfOnto f V U) (γ : ℝ) :
    LocalAC V (P.map (MoT.chg γ V f)) := by
  have ht := localAC_add (localAC_comp H hf) (corr_contDiff hf.conf γ)
  rw [Measure.map_map (Lib.N25_2.measurable_add_fld _) (measurable_comp hf.conf)] at ht
  simpa only [Function.comp_def, ← chg_eq γ hf.conf] using ht

end CriticalFK.P53
