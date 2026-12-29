import CriticalFK.P53Tested
import CriticalFK.P47LocalGood

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.S03F1

theorem disk_tested (hE : E2_1) (hSH : U2_1_SHZero) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (φ : C(ℂ, ℝ)) (hφ : TestIn (diskWindow z r) φ) :
    TestedLimits (diskLaw z r) id φ :=
  ⟨((hE.2 z r hr).2.2.1 φ hφ).2.2, ((hE.2 z r hr).2.2.2 φ hφ).2.2,
    (hSH z r hr φ hφ).1, (hSH z r hr φ hφ).2⟩

theorem TestedLimits.restrict (hE : E2_1) {U V : Window} {P : Measure (Fld U)}
    [IsProbabilityMeasure P] (HAC : LocalAC U P) (hVU : V ≤ U) {φ : C(ℂ, ℝ)}
    (hφ : TestIn V φ) (H : TestedLimits P id φ) :
    TestedLimits P (restrictField V) φ := by
  have hr : ∀ᵐ h ∂P, critPair φ h = critPair φ (restrictField V h) := by
    filter_upwards [localAC_criticalChaos_restrict hE HAC hVU] with h hh
    dsimp only [critPair]
    rw [hh, MoT.S03A2.integral_restrict_tsupport hφ.2]
  have hp := pair_restrict hVU φ hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply H.near.congr' _ hr
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 2 by norm_num)), self_mem_nhdsWithin] with γ hg hγ
    filter_upwards [localAC_areaGood HAC ⟨hg, hγ⟩] with h hh
    dsimp only [nearPair, id_eq]
    rw [normalizedChaos_restrict hVU hh, MoT.S03A2.integral_restrict_tsupport hφ.2]
  · exact H.derivative.congr' (hp.mono fun ε he => ae_of_all _ fun h => (he h).2.symm) hr
  · exact H.sh.congr' (hp.mono fun ε he => ae_of_all _ fun h => by
      dsimp only [shPair, id_eq]
      rw [(he h).1]) (hr.mono fun _ he => congrArg (Real.sqrt (2 / Real.pi) * ·) he)
  · exact H.zero.congr' (hp.mono fun ε he => ae_of_all _ fun h => (he h).1.symm) EventuallyEq.rfl

theorem enclosing_disk {V : Window} (hV : Bornology.IsBounded (points V)) :
    ∃ r : ℝ, 0 < r ∧ insideCompactly V (diskWindow 0 r) := by
  obtain ⟨r, hr, hb⟩ := hV.closure.subset_ball_lt 0 (0 : ℂ)
  exact ⟨r, hr, hV.isCompact_closure, hb⟩

theorem reference_circleGood {V : Window} (hV : Bornology.IsBounded (points V))
    (hne : (points V).Nonempty) (ρ : Test V) (hρ : (∫ z, ρ z) = 1) :
    ∀ᵐ h ∂pinnedReference V ρ, Lib.N76_1Fin.CircleGood h := by
  obtain ⟨r, hr, hVD⟩ := enclosing_disk hV
  have hsub : V ≤ diskWindow 0 r := subset_closure.trans hVD.2
  haveI := disk_probability 0 hr
  haveI : IsProbabilityMeasure (gffLaw (diskWindow 0 r) 0) := disk_probability 0 hr
  have hd : ∀ᵐ h ∂diskLaw 0 r,
      Lib.N76_1Fin.CircleGood (pin ρ (restrictField V h)) :=
    (disk_circleGood 0 hr).mono fun h hh => circleGood_shift (circleGood_restrict hsub hh) _
  have hl := MoT.S03F2.ae_law (P40.measurable_pin_restrict hsub ρ) hd
  exact (pinned_gff_equivalent (disk_greenian 0 hr) hVD hne ρ hρ).2.ae_le hl

theorem reference_tested (hE : E2_1) (hSH : U2_1_SHZero) {V : Window}
    (hV : Bornology.IsBounded (points V)) (hne : (points V).Nonempty)
    (ρ : Test V) (hρ : (∫ z, ρ z) = 1) (φ : C(ℂ, ℝ)) (hφ : TestIn V φ) :
    TestedLimits (pinnedReference V ρ) id φ := by
  obtain ⟨r, hr, hVD⟩ := enclosing_disk hV
  have hsub : V ≤ diskWindow 0 r := subset_closure.trans hVD.2
  haveI := disk_probability 0 hr
  haveI : IsProbabilityMeasure (gffLaw (diskWindow 0 r) 0) := disk_probability 0 hr
  haveI := wholePlane_probability
  haveI : IsProbabilityMeasure (pinnedReference V ρ) := by
    unfold pinnedReference
    infer_instance
  have hm := Lib.N2_3R.measurable_restrictField hsub
  have H := (disk_tested hE hSH 0 hr φ ⟨hφ.1, hφ.2.trans hsub⟩).restrict
    hE (disk_localAC 0 hr) hsub hφ
  have H' := H.shift hm hφ
    ((disk_circleGood 0 hr).mono fun h hh => circleGood_patch (circleGood_restrict hsub hh))
    (((measurable_eval ρ).comp hm).neg)
  have H'' := H'.map (P40.measurable_pin_restrict hsub ρ) hφ
  exact H''.ac hφ (pinned_gff_equivalent (disk_greenian 0 hr) hVD hne ρ hρ).2

theorem pinnedAC_tested (hE : E2_1) (hSH : U2_1_SHZero) {U V : Window}
    {P : Measure (Fld U)} [IsProbabilityMeasure P] {ρ : Test V}
    (H : PinnedAC P V ρ) (hV : Bornology.IsBounded (points V))
    (hne : (points V).Nonempty) (φ : C(ℂ, ℝ)) (hφ : TestIn V φ) :
    TestedLimits P (restrictField V) φ := by
  haveI := wholePlane_probability
  haveI : IsProbabilityMeasure (pinnedReference V ρ) := by
    unfold pinnedReference
    infer_instance
  have hm := P40.measurable_pin_restrict H.1 ρ
  have ht := ((reference_tested hE hSH hV hne ρ H.2.1 φ hφ).ac hφ H.2.2).of_map hm hφ
  have hg : ∀ᵐ h ∂P, Lib.N76_1Fin.CircleGood (pin ρ (restrictField V h)) :=
    ae_of_ae_map hm.aemeasurable
      (H.2.2.ae_le (reference_circleGood hV hne ρ H.2.1))
  have hs := ht.shift hm hφ (hg.mono fun _ hh => circleGood_patch hh)
    ((measurable_eval ρ).comp (Lib.N2_3R.measurable_restrictField H.1))
  simpa only [Function.comp_apply, shift_pin] using hs

theorem pinnedAC_circleGood {U V : Window} {P : Measure (Fld U)} {ρ : Test V}
    (H : PinnedAC P V ρ) (hV : Bornology.IsBounded (points V))
    (hne : (points V).Nonempty) :
    ∀ᵐ h ∂P, Lib.N76_1Fin.CircleGood (restrictField V h) := by
  have hm := P40.measurable_pin_restrict H.1 ρ
  have hg : ∀ᵐ h ∂P, Lib.N76_1Fin.CircleGood (pin ρ (restrictField V h)) :=
    ae_of_ae_map hm.aemeasurable
      (H.2.2.ae_le (reference_circleGood hV hne ρ H.2.1))
  filter_upwards [hg] with h hh
  simpa only [shift_pin] using circleGood_shift hh ((restrictField V h) ρ)

theorem localAC_goodChaos (hE : E2_1) {U : Window} {P : Measure (Fld U)}
    [IsProbabilityMeasure P] (H : LocalAC U P) :
    ∀ᵐ h ∂P, GoodChaos U (criticalChaos h) :=
  (P47.criticalGood_locGFF hE (localAC_locGFF H)).mono fun _ hh => hh.2.1

end CriticalFK.P53
