import CriticalFK.P213Germ
import IGBlueprint.Lib.N37_4FinLawLcl

/-! P213: whether a chord avoids an open set `W` of the half-plane is read from the field off a
closed part of `W`, also when `W` touches the real line. The proof is that of
`IGBlueprint.Lib.N37_4Fin.chord_local` (there `W` has a compact subset of `ℍ` in its place), with the
germ lemma of `P213Germ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField LQGMetric SupercriticalConformalCovariance.GM24 in
/-- **Whether the chord avoids `W` is read from the field on `O`**, when a smooth compactly supported
cutoff of the plane lives on `W` inside `ℍ` and is `1` in `ℍ` off a closed subset of `O`. -/
theorem chord_local {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) {W : Set ℂ} (hW : IsOpen W) (hWH : W ⊆ H)
    {χ : ℂ → ℝ} (hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hχc : HasCompactSupport χ)
    (hχW : tsupport χ ∩ H ⊆ W) {O : Window} (hOH : O ≤ hWin) (hχO : tsupport (fun z => 1 - χ z) ∩ H ⊆ points O) :
    ∃ Γ : Set (Fld O), MeasurableSet Γ ∧ ∀ᵐ x ∂paired k w, restrictField O x.2 ∈ Γ ↔ Disjoint x.1.finiteTrace W := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk.1 hw.1 e.law F X B h hC
  obtain ⟨R, hR, hRae⟩ := hann hw
  set S := N4_5L.runMax R with hSdef
  have hS := N4_5L.runMax_stop hR
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, S n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact N4_5L.runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    rw [show (fun n => S n ω) = fun n => R n ω from funext (N4_5L.runMax_eq hω.1)]
    exact hω.2.2
  have hres : Measurable fun g : HField => restrictField O g := N2_3R.measurable_restrictField hOH
  -- the path is a function of the field
  have hpair : e.law.map (fun ω => ((X ω).path, h ω)) = paired k w := by
    have ha := N4_5K.aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    rfl
  have hpm : AEMeasurable (fun ω => ((X ω).path, h ω)) e.law := by
    have ha := N4_5K.aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    exact ha.comp_aemeasurable (hXm.prodMk hhm).aemeasurable
  have hgr := N15_6.fieldGraph_graphPath hk.1 hw.1
  have hpath : ∀ᵐ ω ∂e.law, graphPath k w (h ω) = (X ω).path := ae_of_ae_map hpm (hpair ▸ hgr.2)
  -- the centred field and the local sets
  have hu₀ := N2_2Integrand.mean_ext w k
  have hT := isHarmonicDistOn_smoothDist hu₀.1
  set c : e.space → HField := centredField h (w.mean k) with hc
  have hcm : Measurable c := measurable_centredField hhm (w.mean k)
  have hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens c e.law := isZeroBoundaryGFF_centredField hC.2.1 hu₀
  have hloc : ∀ n, ∃ A : e.space → Set ℂ, Measurable[_, hittingSigma] A ∧
      (A =ᵐ[e.law] fun ω => H ∩ (X ω).track (S n ω).toNNReal) ∧ IsAvoidanceLocal A c e.law := fun n => by
    have h1 := (hstop (S n) (hS n) (hSl n)).1.1
    obtain ⟨A, hA, hAK, hlocA⟩ := IsLocalSet.exists_measurable_version h1 hhm
    have hl0 : IsLocalSet A c e.law := IsLocalSet.sub_dist hlocA hT
    exact ⟨A, hA, hAK, ((isLocalSet_tfae hh0 hA hl0.2.1).out 1 4).2 hl0⟩
  choose A hAm hAe hAl using hloc
  let Wo : Opens ℂ := ⟨W, hW⟩
  obtain ⟨G, hG, hGd⟩ := exists_markovMap Wo hWH
  have hd := hGd hh0
  choose g hg hge using fun n => hAl n Wo G hWH hG hd
  -- the outer part of the field is read off `K`
  have hmc : Measurable[aeSigma (MeasurableSpace.comap (fun ω => restrictField O (h ω)) inferInstance) e.law] fun ω => markovCompl G (c ω) := by
    refine (@measurable_distOn_iff _ _ (aeSigma (MeasurableSpace.comap (fun ω => restrictField O (h ω)) inferInstance) e.law) _).2
      fun Φ => ?_
    obtain ⟨Z, hZ, hZe⟩ := measurable_markovCompl_germ hh0 (W := Wo) hWH hd (O := (O : Set ℂ)) hχs hχ01 hχc hχW hχO Φ
    have hle : fieldSigmaOn c (O : Set ℂ) ≤ MeasurableSpace.comap (fun ω => restrictField O (h ω)) inferInstance := iSup₂_le fun ψ hψ => by
      have h1 : (fun ω => c ω ψ) = (fun T : Fld O => T (asTest O ψ) - smoothDist upperHalfPlaneOpens (w.mean k) ψ) ∘
          fun ω => restrictField O (h ω) := funext fun ω => by
        have h2 : asTest hWin (asTest O ψ) = ψ := TestFunction.ext fun x => by
          have h3 : (asTest O ψ : ℂ → ℝ) = ψ := N2_3.coe_asTest ψ hψ
          rw [N2_3.coe_asTest _ ((asTest O ψ).tsupport_subset.trans hOH), h3]
        show h ω ψ - _ = restrictField O (h ω) (asTest O ψ) - _
        rw [N2_3R.restrictField_apply hOH, h2]
        rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (((measurable_distOn_apply _).sub measurable_const).comap_le)
    intro D hD
    exact ⟨Z ⁻¹' D, hle _ (hZ hD), by
      filter_upwards [hZe] with ω hω
      show (markovCompl G (c ω) Φ ∈ D) = (Z ω ∈ D)
      rw [← hω]⟩
  -- the event and its limit
  let D : Set Curve := {b | Disjoint b.finiteTrace W}
  have hDm : MeasurableSet D := by
    have h1 := (N4_5ZR.measurableSet_meet hW).compl
    convert h1 using 1
    ext b
    simp only [D, mem_ofPred_eq, mem_compl_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  let E : Set e.space := (fun ω => graphPath k w (h ω)) ⁻¹' D
  have hE : MeasurableSet[MeasurableSpace.comap c inferInstance] E := by
    refine ⟨(fun T : HField => graphPath k w (T - (-smoothDist upperHalfPlaneOpens (w.mean k)))) ⁻¹' D,
      (hgr.1.comp (measurable_sub_dist _)) hDm, ?_⟩
    ext ω
    show graphPath k w (h ω - _ - -_) ∈ D ↔ graphPath k w (h ω) ∈ D
    rw [sub_neg_eq_add, sub_add_cancel]
  have hF : ∀ n, MeasurableSet {ω | Disjoint (A n ω) W} := fun n => by
    have h1 := (hAm n (MeasurableSpace.measurableSet_generateFrom ⟨W, hW, hWH, rfl⟩)).compl
    convert h1 using 1
    ext ω
    show Disjoint (A n ω) W ↔ ¬ (A n ω ∩ W).Nonempty
    rw [not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  have hAD : ∀ᵐ ω ∂e.law, ∀ n, Disjoint (A n ω) W ↔ Disjoint ((X ω).track (S n ω).toNNReal) W := by
    filter_upwards [ae_all_iff.2 hAe] with ω h1 n
    rw [h1 n]
    refine ⟨fun h2 => disjoint_left.2 fun z hz hzW => disjoint_left.1 h2 ⟨hWH hzW, hz⟩ hzW, fun h2 => h2.mono_left inter_subset_right⟩
  have hlim := N37_4Fin.event_lim (P := e.law) hcm.comap_le hE hF (fun n => by
      filter_upwards [hAD, hpath, hfg] with ω h1 h2 h3 h4
      refine (h1 n).2 (Disjoint.mono_left ?_ (h2 ▸ h4 : Disjoint (X ω).path.finiteTrace W))
      rintro _ ⟨s, -, rfl⟩; exact N4_5Q.mem_finiteTrace h3.2 s)
    (fun n => by
      filter_upwards [hAD, hSl (n + 1)] with ω h1 h2 h4
      refine (h1 n).2 (((h1 (n + 1)).1 h4).mono_left (image_mono (Icc_subset_Icc_right ?_)))
      exact ENNReal.toNNReal_mono h2.ne_top (N4_5L.runMax_le_succ R n ω))
    (by
      filter_upwards [hAD, hpath, hfg, ae_all_iff.2 hSl, hSt] with ω h1 h2 h3 h4 h5 h6
      show Disjoint (graphPath k w (h ω)).finiteTrace W
      rw [h2]
      by_contra h7
      obtain ⟨n, hn⟩ := N37_4Fin.meets_early h3.2 h4 h5 hW (not_disjoint_iff_nonempty_inter.1 h7)
      exact not_disjoint_iff_nonempty_inter.2 hn ((h1 n).1 (h6 n)))
  -- the event as an event of the field off `K`
  obtain ⟨E', ⟨Γ, hΓ, rfl⟩, hE'⟩ := hmc (measurableSet_tendsto (l := atTop) (𝓝 (1 : ℝ)) hg)
  refine ⟨Γ, hΓ, ?_⟩
  rw [← hpair]
  have hset : MeasurableSet {x : Curve × HField | restrictField O x.2 ∈ Γ ↔ x.1 ∈ D} := by
    have h1 : MeasurableSet {x : Curve × HField | restrictField O x.2 ∈ Γ} := (hres.comp measurable_snd) hΓ
    have h2 : MeasurableSet {x : Curve × HField | x.1 ∈ D} := measurable_fst hDm
    exact h1.iff h2
  refine (ae_map_iff hpm hset).2 ?_
  filter_upwards [hlim, hE'.mem_iff, ae_all_iff.2 hge, hpath] with ω h1 h2 h3 h4
  show restrictField O (h ω) ∈ Γ ↔ (X ω).path ∈ D
  rw [← h4]
  refine (Iff.trans h1 ?_ : graphPath k w (h ω) ∈ D ↔ _).symm
  refine Iff.trans ?_ h2
  show _ ↔ Tendsto (fun n => g n (markovCompl G (c ω))) atTop (𝓝 1)
  simp only [← h3]
  rfl

end CriticalFK.P213
