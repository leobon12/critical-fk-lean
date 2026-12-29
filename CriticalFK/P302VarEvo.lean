import CriticalFK.P302VarBM
import InteractingSLE.Spec.Coupling.WholeField7Cover

/-!
# P302: the count along an evolution at 4

The localization of `InteractingSLE.WholeField`: near every visit of a compact set of the half-plane the trace is the
conformal image of a piece of an SLE_4 trace; finitely many windows cover the visits.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P302

open InteractingSLE InteractingSLE.WholeField InteractingSLE.Dimension QuantumZipper QuantumZipper.RS WangWu.TraceGlue

/-- A holomorphic map is Lipschitz on a compact set. -/
theorem lipschitz_of_diff {f : ℂ → ℂ} {U E : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hE : IsCompact E)
    (hEU : E ⊆ U) : ∃ L, LipschitzOnWith L f E := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hE fun x hx => ?_
  obtain ⟨L, t, ht, hL⟩ := (((hf.contDiffOn hU) x (hEU hx)).contDiffAt (hU.mem_nhds (hEU hx))).exists_lipschitzOnWith (𝕂 := ℂ)
  exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩

section Det

variable {nL nR : ℕ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}

/-- The count of one piece. -/
theorem cnt_tracePiece (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    {x : CPath} (hxs : IsSimpleRadialChain (drive 4 canonBM x))
    (hxc : ∀ N : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ H → Cnt (trace (drive 4 canonBM x) '' Icc 0 N ∩ K))
    {a : ℝ≥0} (ha : (a : ℝ≥0∞) < ζ) {ε m : ℝ} (hε : 0 < ε) : Cnt (tracePiece w a x ε m) := by
  obtain ⟨t₂, hat₂, ht₂ζ⟩ := exists_real_btwn_of_lt ha
  have ht₂ : 0 ≤ t₂ := (NNReal.coe_nonneg _).trans hat₂.le
  have hW' : Continuous (frozenDrive w t₂) := continuous_frozenDrive_of_lt hw ht₂ζ
  have hW'0 : frozenDrive w t₂ 0 = 0 := by rw [frozenDrive_zero ht₂, hw0]
  set E : Set ℂ := trace (drive 4 canonBM x) '' Icc ε m with hEdef
  have hsh := hxs (max m 0)
  have hEc : IsCompact E := by
    rcases le_or_gt ε m with hεm | hεm
    · exact isCompact_Icc.image_of_continuousOn (hsh.2.1.mono (Icc_subset_Icc hε.le (le_max_left _ _)))
    · rw [hEdef, Icc_eq_empty (not_le.2 hεm), image_empty]; exact isCompact_empty
  have hEH : E ⊆ H := by
    rintro _ ⟨u, hu, rfl⟩
    exact hsh.2.2.1 u ⟨hε.trans_le hu.1, hu.2.trans (le_max_left _ _)⟩
  obtain ⟨N, hN⟩ := exists_nat_ge m
  have hE : Cnt E := (hxc N E hEc hEH).mono fun z hz => by
    refine ⟨?_, hz⟩
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨u, ⟨hε.le.trans hu.1, hu.2.trans hN⟩, rfl⟩
  have hFd := differentiableOn_fwdMapInv hW' hW'0 a.coe_nonneg
  obtain ⟨L, hL⟩ := lipschitz_of_diff isOpen_H hFd hEc hEH
  have heq : tracePiece w a x ε m = fwdMapInv (frozenDrive w t₂) a '' E := by
    rw [tracePiece, fwdMapInv_eq_of_eqOn (W := fun s : ℝ => w s.toNNReal) (W' := frozenDrive w t₂)
      a.coe_nonneg hat₂ (fun r hr => (frozenDrive_eq hr).symm)]
  rw [heq]
  exact hE.image hEc hL ((injOn_fwdMapInv hW' hW'0 a.coe_nonneg).mono hEH)

/-- **The finite cover of the visits.** -/
theorem cnt_evolution (hη : IsGeneratingTrace w ζ η)
    (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    (hvL : ∀ i, ContinuousOn (vL i) {t | (t : ℝ≥0∞) < ζ}) (hvR : ∀ i, ContinuousOn (vR i) {t | (t : ℝ≥0∞) < ζ})
    (X : ℚ × ℚ × ℕ → CPath)
    (hXs : ∀ i, Continuous (drive 4 canonBM (X i)) ∧ drive 4 canonBM (X i) 0 = 0 ∧
      IsSimpleRadialChain (drive 4 canonBM (X i)))
    (hXc : ∀ i, ∀ N : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ H → Cnt (trace (drive 4 canonBM (X i)) '' Icc 0 N ∩ K))
    (hXl : ∀ i : ℚ × ℚ × ℕ, ∀ t : ℝ≥0, t ≤ (i.2.1 : ℝ).toNNReal →
      (((i.1 : ℝ).toNNReal + t : ℝ≥0) : ℝ≥0∞) < ζ →
      (∀ s : ℝ≥0, (i.1 : ℝ).toNNReal ≤ s → s ≤ (i.1 : ℝ).toNNReal + t →
        GapsGE (1 / ((i.2.2 : ℝ) + 1)) (w s) (fun k => vL k s) (fun k => vR k s)) →
      w ((i.1 : ℝ).toNNReal + t) - w (i.1 : ℝ).toNNReal = Real.sqrt 4 * (X i).1 t)
    (hgap : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → η t ∈ H → (∀ k, w t ≠ vL k t) ∧ ∀ k, w t ≠ vR k t)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) < ζ) (hinj : InjOn η (Icc 0 T)) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) :
    Cnt (η '' Icc 0 T ∩ K) := by
  classical
  set V : Set ℝ≥0 := Icc 0 T ∩ η ⁻¹' K with hVdef
  have hηc : ContinuousOn η (Icc 0 T) :=
    hη.2.1.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans hT.le
  have hVc : IsCompact V :=
    isCompact_Icc.of_isClosed_subset (hηc.preimage_isClosed_of_isClosed isClosed_Icc hK.isClosed)
      inter_subset_left
  have hwin : ∀ t₁ ∈ V, ∃ i : ℚ × ℚ × ℕ, ∃ ε : ℝ, 0 < ε ∧ ((i.1 : ℝ).toNNReal : ℝ) + ε < t₁ ∧
      (t₁ : ℝ) < (i.1 : ℝ).toNNReal + (i.2.1 : ℝ).toNNReal ∧
      ((((i.1 : ℝ).toNNReal + (i.2.1 : ℝ).toNNReal : ℝ≥0)) : ℝ≥0∞) < ζ ∧
      ∀ s : ℝ≥0, (i.1 : ℝ).toNNReal ≤ s → s ≤ (i.1 : ℝ).toNNReal + (i.2.1 : ℝ).toNNReal →
        GapsGE (1 / ((i.2.2 : ℝ) + 1)) (w s) (fun k => vL k s) (fun k => vR k s) := by
    intro t₁ ht₁
    have ht₁ζ : (t₁ : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht₁.1.2) hT
    have hH : η t₁ ∈ H := hKH ht₁.2
    have hpos : 0 < t₁ := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, hη.1] at hH
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hH)
    obtain ⟨hgL, hgR⟩ := hgap t₁ ht₁ζ hH
    exact exists_window hw hvL hvR hpos ht₁ζ hgL hgR
  choose! iW εW hεW hlo hhi hζW hgW using hwin
  -- the windows as sets of real times
  set O : ℝ≥0 → Set ℝ := fun t₁ => Ioo (((iW t₁).1 : ℝ).toNNReal + εW t₁) (((iW t₁).1 : ℝ).toNNReal + ((iW t₁).2.1 : ℝ).toNNReal) with hOdef
  set V' : Set ℝ := NNReal.toReal '' V with hV'
  have hV'c : IsCompact V' := hVc.image NNReal.continuous_coe
  obtain ⟨F, hFV, hFfin, hFcov⟩ := hV'c.elim_finite_subcover_image (b := V) (c := O) (fun _ _ => isOpen_Ioo) (by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_iUnion₂.2 ⟨t, ht, hlo t ht, hhi t ht⟩)
  set γ : ℝ → ℂ := fun t => η t.toNNReal with hγ
  have hγV : γ '' V' = η '' Icc 0 T ∩ K := by
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simp only [hγ, Real.toNNReal_coe]
      exact ⟨⟨t, ht.1, rfl⟩, ht.2⟩
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩
      exact ⟨t, ⟨t, ⟨ht, hz⟩, rfl⟩, by simp only [hγ, Real.toNNReal_coe]⟩
  have hmaps : MapsTo Real.toNNReal V' (Icc 0 T) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Real.toNNReal_coe]; exact ht.1
  rw [← hγV]
  refine cnt_of_cover (T := (T : ℝ)) hV'c ?_ (hηc.comp continuous_real_toNNReal.continuousOn hmaps) ?_ hFfin.toFinset O
    (fun t₁ => tracePiece w ((iW t₁).1 : ℝ).toNNReal (X (iW t₁)) (εW t₁) ((iW t₁).2.1 : ℝ).toNNReal)
    (fun _ _ => isOpen_Ioo) (fun t ht => ?_) (fun t₁ ht₁ => ?_) (fun t₁ ht₁ => ?_)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht.1.2⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ h
    simp only [hγ, Real.toNNReal_coe] at h
    rw [hinj ht.1 hs.1 h]
  · obtain ⟨t₁, h1, h2⟩ := mem_iUnion₂.1 (hFcov ht)
    exact mem_iUnion₂.2 ⟨t₁, hFfin.mem_toFinset.2 h1, h2⟩
  · have hV1 := hFV (hFfin.mem_toFinset.1 ht₁)
    rintro _ ⟨_, ⟨⟨t, ht, rfl⟩, htO⟩, rfl⟩
    simp only [hγ, Real.toNNReal_coe]
    obtain ⟨hc, h0, hs⟩ := hXs (iW t₁)
    refine mem_tracePiece hη hw hw0 hc h0 hs (hζW t₁ hV1) (fun s hs1 => ?_) (hεW t₁ hV1) htO.1.le htO.2.le
    refine hXl (iW t₁) s hs1 (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (add_le_add_right hs1 _)) (hζW t₁ hV1))
      fun r hr1 hr2 => hgW t₁ hV1 r hr1 (hr2.trans (add_le_add_right hs1 _))
  · have hV1 := hFV (hFfin.mem_toFinset.1 ht₁)
    exact cnt_tracePiece hw hw0 (hXs (iW t₁)).2.2 (hXc (iW t₁))
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 le_self_add) (hζW t₁ hV1)) (hεW t₁ hV1)

end Det

section Evo

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- **The count along an evolution at 4**, for every trace which is injective before the time considered. -/
theorem ae_cnt_evolution [IsProbabilityMeasure P]
    (hE : IsIntegratedSLEEvolution 4 xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η → ∀ T : ℝ≥0, (T : ℝ≥0∞) < ζ ω →
      InjOn η (Icc 0 T) → ∀ K : Set ℂ, IsCompact K → K ⊆ QuantumZipper.H → Cnt (η '' Icc 0 T ∩ K) := by
  have hloc := fun i : ℚ × ℚ × ℕ => Dimension.exists_brownian_localization four_pos hE
    ((i.1 : ℝ).toNNReal) ((i.2.1 : ℝ).toNNReal) (show (0 : ℝ) < 1 / ((i.2.2 : ℝ) + 1) by positivity)
  choose X hXm μ hμprob hμBM hac hXeq using hloc
  have hgood : ∀ i, ∀ᵐ ω ∂P, Continuous (drive 4 canonBM (X i ω)) ∧
      drive 4 canonBM (X i ω) 0 = 0 ∧
      IsSimpleRadialChain (drive 4 canonBM (X i ω)) := fun i => by
    have := hμprob i
    exact ae_of_ae_map (hXm i).aemeasurable ((hac i).ae_le (WangWu.ae_isSimpleRadialChain_drive_four (hμBM i)))
  have hcnt : ∀ i, ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ H →
      Cnt (trace (drive 4 canonBM (X i ω)) '' Icc 0 N ∩ K) := fun i => by
    have := hμprob i
    exact ae_of_ae_map (hXm i).aemeasurable ((hac i).ae_le (ae_cnt (hμBM i)))
  filter_upwards [ae_all_iff.2 hgood, ae_all_iff.2 hcnt, ae_all_iff.2 hXeq, hE.ae_forall_ne_of_mem_H,
    hE.2.2.2.2] with ω hg hd hx hgap hp η hη T hT hinj K hK hKH
  exact cnt_evolution hη hp.2.2.2.1 hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    (fun i => X i ω) hg hd (fun i t ht htζ hgp => hx i t ht htζ hgp) (hgap η hη) hT hinj hK hKH

end Evo

end CriticalFK.P302
