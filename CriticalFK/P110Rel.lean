import CriticalFK.P110Hull

/-! P110: small Loewner hulls give relative charts close to the identity. -/
noncomputable section
open Set Filter Topology Complex Metric
namespace CriticalFK.P110
open IGBlueprint.Lib.N36_3 (mem_D_iff)
open QuantumZipper (H fwdHull fwdMapInv)
open QuantumZipper.RS (shiftDrive)

theorem inv_facts {U V : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f U)
    (hb : BijOn f U V) : DifferentiableOn ℂ (Function.invFunOn f U) V ∧
      BijOn (Function.invFunOn f U) V U ∧ (∀ z ∈ U, Function.invFunOn f U (f z) = z) ∧
      ∀ w ∈ V, f (Function.invFunOn f U w) = w := by
  have h1 := IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hU hd hb.injOn
  rw [hb.image_eq] at h1
  exact ⟨h1, hb.symm hb.invOn_invFunOn.symm, fun z hz => hb.invOn_invFunOn.1 hz,
    fun w hw => hb.invOn_invFunOn.2 hw⟩

theorem relative_small {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s)
    {P : ℂ → ℂ} (hPd : DifferentiableOn ℂ P H) (hPb : BijOn P H IGBlueprint.D)
    {fa : ℂ → ℂ} (had : DifferentiableOn ℂ fa IGBlueprint.D)
    (hab : BijOn fa IGBlueprint.D (P '' (H \ fwdHull W s)))
    (hai : (deriv fa 0).im = 0) (har : 0 < (deriv fa 0).re) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : ℝ, 0 ≤ u → ∀ fb : ℂ → ℂ, DifferentiableOn ℂ fb IGBlueprint.D →
      BijOn fb IGBlueprint.D (P '' (H \ fwdHull W (s + u))) → fb 0 = fa 0 →
      (deriv fb 0).im = 0 → 0 < (deriv fb 0).re → ∀ κ : ℝ,
      (∀ r ∈ Icc (0 : ℝ) u, |shiftDrive W s r| ≤ κ) →
      L * (24 * κ + 8 * Real.sqrt u) ≤ 1 / 2 →
      ∀ z ∈ IGBlueprint.D, ‖Function.invFunOn fa IGBlueprint.D (fb z) - z‖ ≤
        25 * (L * (24 * κ + 8 * Real.sqrt u)) := by
  have hH : IsOpen H := QuantumZipper.isOpen_H
  have hD : IsOpen IGBlueprint.D := isOpen_ball
  have h00 : (0 : ℂ) ∈ IGBlueprint.D := mem_D_iff.2 (by simp)
  obtain ⟨hF1, hF2⟩ := InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hs
  have hPsub : ∀ t, BijOn P (H \ fwdHull W t) (P '' (H \ fwdHull W t)) := fun t =>
    (hPb.injOn.mono diff_subset).bijOn_image
  obtain ⟨ia1, ia2, ia3, ia4⟩ := inv_facts hD had hab
  set ga := Function.invFunOn fa IGBlueprint.D
  set m : ℂ → ℂ := ga ∘ P ∘ fwdMapInv W s
  have hPF : DifferentiableOn ℂ (P ∘ fwdMapInv W s) H :=
    hPd.comp hF1 fun z hz => (hF2.mapsTo hz).1
  have hPFb : BijOn (P ∘ fwdMapInv W s) H (P '' (H \ fwdHull W s)) := (hPsub s).comp hF2
  have hmd : DifferentiableOn ℂ m H := ia1.comp hPF hPFb.mapsTo
  have hmb : BijOn m H IGBlueprint.D := ia2.comp hPFb
  obtain ⟨L, hL, hlip⟩ := lip_of_bij hmd hmb
  obtain ⟨im1, im2, im3, im4⟩ := inv_facts hH hmd hmb
  refine ⟨L, hL, fun u hu fb hbd hbb h0 hbi hbr κ hκ hsmall => ?_⟩
  have hV := QuantumZipper.RS.continuous_shiftDrive hW s
  have hV0 : shiftDrive W s 0 = 0 := QuantumZipper.RS.shiftDrive_zero W s
  have hsu : 0 ≤ s + u := add_nonneg hs hu
  obtain ⟨hJ1, hJ2⟩ := InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hsu
  obtain ⟨ib1, ib2, ib3, ib4⟩ := inv_facts hD hbd hbb
  set gb := Function.invFunOn fb IGBlueprint.D
  set mb : ℂ → ℂ := gb ∘ P ∘ fwdMapInv W (s + u)
  have hQb : BijOn (P ∘ fwdMapInv W (s + u)) H (P '' (H \ fwdHull W (s + u))) :=
    (hPsub (s + u)).comp hJ2
  have hbmd : DifferentiableOn ℂ mb H :=
    ib1.comp (hPd.comp hJ1 fun z hz => (hJ2.mapsTo hz).1) hQb.mapsTo
  have hbmb : BijOn mb H IGBlueprint.D := ib2.comp hQb
  obtain ⟨jb1, jb2, jb3, jb4⟩ := inv_facts hH hbmd hbmb
  set h := fwdMapInv (shiftDrive W s) u
  have hhm : MapsTo h H H := fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hV hV0 hu hz
  have hsub : P '' (H \ fwdHull W (s + u)) ⊆ P '' (H \ fwdHull W s) :=
    image_mono (diff_subset_diff_right (QuantumZipper.fwdHull_mono.1 (by linarith)))
  have hφd : DifferentiableOn ℂ (fun z => ga (fb z)) IGBlueprint.D :=
    ia1.comp hbd fun z hz => hsub (hbb.mapsTo hz)
  have hder : HasDerivAt (fun z => ga (fb z)) (deriv ga (fa 0) * deriv fb 0) 0 := by
    have h1 : HasDerivAt ga (deriv ga (fa 0)) (fb 0) := by
      rw [h0]
      have hmem : P '' (H \ fwdHull W s) ∈ 𝓝 (fa 0) := by
        have ho : IsOpen (fa '' IGBlueprint.D) := by
          have := (had.analyticOnNhd hD).is_constant_or_isOpen
            (convex_ball (0 : ℂ) 1).isPreconnected
          rcases this with ⟨w, hw⟩ | hop
          · exact absurd (hab.injOn h00 (show (1 / 2 : ℂ) ∈ IGBlueprint.D from
              mem_D_iff.2 (by norm_num)) ((hw 0 h00).trans (hw _ (mem_D_iff.2 (by norm_num))).symm))
              (by norm_num)
          · exact hop _ subset_rfl hD
        rw [hab.image_eq] at ho
        exact ho.mem_nhds (hab.mapsTo h00)
      exact (ia1.differentiableAt hmem).hasDerivAt
    exact h1.comp 0 (hbd.differentiableAt (hD.mem_nhds h00)).hasDerivAt
  have hinv : deriv ga (fa 0) * deriv fa 0 = 1 := by
    have h1 : HasDerivAt ga (deriv ga (fa 0)) (fa 0) := by
      have h2 := hder.differentiableAt
      by_contra hcon
      have h3 : ¬ DifferentiableAt ℂ ga (fa 0) := fun h => hcon h.hasDerivAt
      refine h3 (ia1.differentiableAt ?_)
      have ho : IsOpen (fa '' IGBlueprint.D) := by
        rcases (had.analyticOnNhd hD).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | hop
        · exact absurd (hab.injOn h00 (show (1 / 2 : ℂ) ∈ IGBlueprint.D from
            mem_D_iff.2 (by norm_num)) ((hw 0 h00).trans (hw _ (mem_D_iff.2 (by norm_num))).symm))
            (by norm_num)
        · exact hop _ subset_rfl hD
      rw [hab.image_eq] at ho
      exact ho.mem_nhds (hab.mapsTo h00)
    have h2 := h1.comp 0 (had.differentiableAt (hD.mem_nhds h00)).hasDerivAt
    have h3 : (ga ∘ fa) =ᶠ[𝓝 0] id := by
      filter_upwards [hD.mem_nhds h00] with z hz using ia3 z hz
    exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id 0)
  have hpos : (deriv (fun z => ga (fb z)) 0).im = 0 ∧ 0 < (deriv (fun z => ga (fb z)) 0).re := by
    have ea : deriv fa 0 = ((deriv fa 0).re : ℂ) := by apply Complex.ext <;> simp [hai]
    have eb : deriv fb 0 = ((deriv fb 0).re : ℂ) := by apply Complex.ext <;> simp [hbi]
    have hne : ((deriv fa 0).re : ℂ) ≠ 0 := by exact_mod_cast har.ne'
    have h1 : deriv ga (fa 0) = (((deriv fa 0).re)⁻¹ : ℝ) := by
      rw [ea] at hinv
      rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_left hinv
    rw [hder.deriv, h1, eb, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  set im := Function.invFunOn m H
  set jm := Function.invFunOn mb H
  refine near_id (A := m ∘ jm) (G := m ∘ h ∘ im) hsmall (hmd.comp jb1 jb2.mapsTo)
    (hmb.comp jb2) ?_ ?_ hφd ?_ hpos.1 hpos.2
  · intro z hz
    have h1 := im2.mapsTo hz
    have h2 := hlip _ (hhm h1) _ h1
    rw [im4 z hz] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hL)
    exact InteractingSLE.norm_fwdMapInv_sub_le hV hV0 hu hκ h1
  · intro z hz
    have hy := jb2.mapsTo hz
    have e1 : fb z = P (fwdMapInv W (s + u) (jm z)) := by
      conv_lhs => rw [← jb4 z hz]
      exact ib4 _ (hQb.mapsTo hy)
    show ga (fb z) = m (h (im (m (jm z))))
    rw [im3 _ hy, e1, QuantumZipper.RS.fwdMapInv_add_shift hW hW0 hs hu hy]
    rfl
  · show ga (fb 0) = 0
    rw [h0]; exact ia3 0 h00

end CriticalFK.P110
