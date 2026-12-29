import CriticalFK.P860Count
import CriticalFK.P860Det
import CriticalFK.P860Path
import CriticalFK.P25Push
import IGBlueprint.Lib.N4_7Dim
import InteractingSLE.Spec.Dimension.TraceBridge

/-!
# P860: the count of the image of one chord in a chart, path by path
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric IGBlueprint InteractingSLE InteractingSLE.Ito CriticalFK.P302 CriticalFK.P25
open scoped NNReal ENNReal

namespace CriticalFK.P860

/-- The points of the source whose images are near `X` are far from `0` and from `∞`. -/
def Far (f : SphereMap) (X : ℂ) (R : ℝ) (k : ℕ) : Prop := ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ IGBlueprint.H →
  dist (localCoord f (TopologicalSpace.denseSeq ℂ n)) X ≤ 4 * R →
    1 / ((k : ℝ) + 1) ≤ ‖TopologicalSpace.denseSeq ℂ n‖ ∧ ‖TopologicalSpace.denseSeq ℂ n‖ ≤ k + 1

theorem Far.all {f : SphereMap} (hf : Gd f) {X : ℂ} {R : ℝ} {k : ℕ} (h : Far f X R k) {w : ℂ} (hw : w ∈ IGBlueprint.H)
    (hd : dist (localCoord f w) X < 4 * R) : 1 / ((k : ℝ) + 1) ≤ ‖w‖ ∧ ‖w‖ ≤ k + 1 := by
  have hO : IsOpen (IGBlueprint.H ∩ localCoord f ⁻¹' ball X (4 * R)) :=
    hf.diff.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H isOpen_ball
  have hC : IsClosed {w : ℂ | 1 / ((k : ℝ) + 1) ≤ ‖w‖ ∧ ‖w‖ ≤ k + 1} :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  by_contra hne
  obtain ⟨_, ⟨h1, h2⟩, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ (hO.inter hC.isOpen_compl) ⟨w, ⟨hw, hd⟩, hne⟩
  exact h2 (h n h1.1 (le_of_lt h1.2))

/-- The part of the source with images near `X`. -/
def Rg (f : SphereMap) (X : ℂ) (R : ℝ) (k : ℕ) : Set ℂ :=
  {w | w ∈ IGBlueprint.H ∧ dist (localCoord f w) X ≤ 3 * R ∧ 1 / ((k : ℝ) + 1) ≤ ‖w‖ ∧ ‖w‖ ≤ k + 1}

/-- The ring in the sphere. -/
def Ann (k : ℕ) : Set Sph := pt '' {w | 1 / ((k : ℝ) + 1) ≤ ‖w‖ ∧ ‖w‖ ≤ k + 1}

theorem isClosed_Ann (k : ℕ) : IsClosed (Ann k) := by
  refine isClosed_pt ((isCompact_closedBall (0 : ℂ) ((k : ℝ) + 1)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => ?_)
  rw [mem_closedBall_zero_iff]; exact hw.2

/-- Boundary points with images near `X` are in the ring. -/
theorem Far.ann {f : SphereMap} (hf : Gd f) {X : ℂ} {R : ℝ} (hR : 0 < R) {k : ℕ} (h : Far f X R k) {s : Sph} (hs : s ∈ closure half)
    (hd : f s ∈ pt '' closedBall X R) : s ∈ Ann k := by
  have hO : IsOpen (pt '' ball X (2 * R)) := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ isOpen_ball
  have h1 : f s ∈ pt '' ball X (2 * R) := image_mono (closedBall_subset_ball (by linarith)) hd
  have h2 : ∀ᶠ y in 𝓝[half] s, f y ∈ pt '' ball X (2 * R) :=
    ((hf.cont s hs).mono_left (nhdsWithin_mono _ subset_closure)).eventually (hO.mem_nhds h1)
  have h3 : (𝓝[half] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hs
  refine (isClosed_Ann k).closure_subset_iff.2 (subset_refl _) ?_
  refine mem_closure_of_tendsto (f := id) (b := 𝓝[half] s) nhdsWithin_le_nhds ?_
  filter_upwards [h2, self_mem_nhdsWithin] with y h4 h5
  obtain ⟨w, hw, rfl⟩ := h5
  obtain ⟨v, hv, hv'⟩ := h4
  have h6 : localCoord f w = v := congrArg value hv'.symm
  refine ⟨w, h.all hf hw ?_, rfl⟩
  rw [h6]
  have : dist v X < 2 * R := hv
  linarith

/-- The points of the path of a generated stage of infinite life. -/
theorem run_cases {a : Stage} (h : a.generated) (hl : a.life = ⊤) (t : ℝ) : a.path.run t = pole ∨ ∃ s : ℝ≥0, a.path.run t = pt (a.η s) := by
  have hg := Lib.PathMeasurable.good_of_generated h
  have hz := Lib.N10_9Fin.run_mem a.path t
  rw [Lib.PathMeasurable.path_eq_raw hg, Lib.N4_7Dim.trace_ofRaw] at hz
  rw [Lib.PathMeasurable.path_eq_raw hg]
  obtain ⟨u, hu⟩ := hz
  rw [Lib.PathMeasurable.raw_apply, ite_eq_left hg] at hu
  rw [← hu]
  unfold Stage.fromTime Stage.endPoint
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem tcq_path {f : SphereMap} (hf : Gd f) {a : Stage} (hg : a.generated) (hlife : a.life = ⊤) (hi : InjOn a.η univ)
    (hs : a.path.Simple) (hch : halfChord a.path) {ρL ρR : Fin 1 → ℝ} (hL : Wt ρL) (hR : Wt ρR) {vL vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath 4 (fun _ => 0) (fun _ => 0) ρL ρR a.W vL vR b ⊤) (hB : ∀ N : ℕ, Hol (rpath b) N)
    {X : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀) {k : ℕ} (hfar : Far f X R₀ k) {T : ℂ → ℝ≥0∞}
    (hT : ∀ z : ℂ, 0 < z.im → ∀ s : ℝ≥0, (∃ u, QuantumZipper.IsForwardSol (rpath a.W) z s u) →
      ENNReal.ofReal (obs ρL ρR (coordAt 4 z a.W vL vR b s, b s)) ≤ T z)
    (hI : ∫⁻ w in Rg f X R₀ k, (1 + ‖deriv (localCoord f) w‖ₑ ^ 2) * T w ^ (1 / 2 : ℝ) ≠ ⊤) :
    TCq (fun q => f (a.path.run q)) X R₀ := by
  have hrp := rp_of_path hp
  set G := localCoord f with hG
  set c₀ : ℝ := 1 / ((k : ℝ) + 1) with hc₀
  have hc0 : 0 < c₀ := by positivity
  have hηc : Continuous a.η := by
    have := hg.1.2.1
    rwa [hlife, eq_univ_of_forall (s := {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ⊤}) fun t => (le_top : (t : ℝ≥0∞) ≤ ⊤), continuousOn_univ] at this
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((hg.2.2.2 hlife).eventually ((isClosed_Ann k).isOpen_compl.mem_nhds (by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz)))
  obtain ⟨N, hN⟩ := exists_nat_ge (T₀ : ℝ)
  set g : ℝ → Sph := fun t => pt (a.η t.toNNReal) with hgd
  have hgc : Continuous g := OnePoint.continuous_coe.comp (hηc.comp continuous_real_toNNReal)
  have hgi : InjOn g (Icc 0 N) := fun s hs' t ht h => by
    have h1 := hi (mem_univ _) (mem_univ _) (OnePoint.coe_injective h)
    rw [← Real.coe_toNNReal s hs'.1, ← Real.coe_toNNReal t ht.1, h1]
  have hgcl : ∀ t, g t ∈ closure half := fun t => by
    have h1 : 0 ≤ (a.η t.toNNReal).im := hg.2.1 _ (by rw [hlife]; exact le_top)
    have h2 : a.η t.toNNReal ∈ closure IGBlueprint.H := by
      have : closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [this]; exact h1
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h2, rfl⟩
  have hrc := Lib.N17_2Window.continuous_run a.path
  have hrcl : ∀ s, a.path.run s ∈ closure half := fun s => hch.2.2 (Lib.N10_9Fin.run_mem _ _)
  set φ : ℝ → ℂ := fun t => by classical exact if f (g t) = pole then X + ((2 * R₀ : ℝ) : ℂ) else value (f (g t)) with hφ
  have hφ1 : ∀ {t z}, f (g t) = pt z → φ t = z := fun {t z} h => by
    simp only [hφ]
    rw [ite_eq_right (by rw [h]; exact OnePoint.coe_ne_infty z), h]; rfl
  have hφ2 : ∀ {t}, dist (φ t) X ≤ R₀ → f (g t) = pt (φ t) := fun {t} h => by
    rcases eq_or_ne (f (g t)) pole with h1 | h1
    · simp only [hφ] at h
      rw [ite_eq_left h1, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
      linarith
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
      rw [hφ1 hz.symm]; exact hz.symm
  obtain ⟨C, hC, hvis⟩ := visit_weight hL hR hc0
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (tendsto_ym.eventually_lt_const (show 0 < min 1 (c₀ / 4) from lt_min one_pos (by positivity)))
  obtain ⟨C', D₀, hD₀, hcnt⟩ := cnt_det (φ := φ) (X := X) hrp.wc hrp.w0 (hrp.hol hL hR (hB N)) hf.diff hf.injOn (fun z hz => (hf.coe hz).1) hR₀
    (fun t ht hd => by
      have h1 := hφ2 hd
      have h2 := (IsGeneratingTrace.tendsto_fwdMapInv_mul_I hg.1 (by rw [hlife]; exact hp.2.2.2.1) hp.1 (t := t.toNNReal) (by rw [hlife]; exact ENNReal.coe_lt_top))
      rw [Real.coe_toNNReal t ht.1] at h2
      have h3 : Tendsto (fun m => QuantumZipper.fwdMapInv (rpath a.W) t (ym m * Complex.I)) atTop (𝓝 (a.η t.toNNReal)) :=
        h2.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_ym, Eventually.of_forall ym_pos⟩)
      have hm : ∀ m, QuantumZipper.fwdMapInv (rpath a.W) t (ym m * Complex.I) ∈ IGBlueprint.H := fun m =>
        QuantumZipper.RS.fwdMapInv_mem_H hrp.wc hrp.w0 ht.1 (by show 0 < ((ym m : ℂ) * Complex.I).im; simpa using ym_pos m)
      have h4 : Tendsto (fun m => pt (QuantumZipper.fwdMapInv (rpath a.W) t (ym m * Complex.I))) atTop (𝓝[closure half] (g t)) :=
        tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp h3, Eventually.of_forall fun m => subset_closure ⟨_, hm m, rfl⟩⟩
      have h5 := (hf.cont (g t) (hgcl t)).tendsto.comp h4
      rw [h1] at h5
      refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 (h5.congr fun m => ?_)
      exact (hf.coe (hm m)).2)
    (R := Rg f X R₀ k) (fun w hw hd => ⟨hw, hd, hfar.all hf hw (by linarith)⟩) (S := fun w => T w ^ (1 / 2 : ℝ)) (m₁ := m₁) (C₁ := C) hC
    (fun m hm w hw hwi s hs' hsol hv => by
      have h1 := hm₁ m hm
      have h2 := hvis a.W vL vR b hp (ym m) (ym_pos m) (h1.le.trans (min_le_left _ _)) (h1.le.trans (min_le_right _ _)) w hwi hw.2.2.1 s.toNNReal
      have h3 := hT w hwi s.toNNReal
      rw [Real.coe_toNNReal s hs'.1] at h2 h3
      refine (ENNReal.ofReal_le_ofReal (h2 hsol hv)).trans ?_
      have hy := ym_pos m
      rw [ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_right ?_ _
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ obs ρL ρR _ from (Real.exp_pos _).le) (by norm_num)]
      exact ENNReal.rpow_le_rpow (h3 hsol) (by norm_num)) hI
  refine tcq_of_times (F := f) (g := g) (N := N) hD₀ hrc.continuousOn hs (hf.cont.comp hrc.continuousOn fun s _ => hrcl s) hgc.continuousOn hgi
    (fun s hs' hd => ?_) (C := C') fun n α β D hD hD' hdis hab => ?_
  · have h1 := hfar.ann hf hR₀ (hrcl s) hd
    rcases run_cases hg hlife s with h2 | ⟨t, ht⟩
    · rw [h2] at h1
      obtain ⟨z, -, hz⟩ := h1
      exact absurd hz (OnePoint.coe_ne_infty z)
    · rw [ht] at h1 ⊢
      refine ⟨t, ⟨t.coe_nonneg, ?_⟩, by simp only [hgd, Real.toNNReal_coe]⟩
      by_contra hlt
      refine hT₀ t ?_ h1
      have : (T₀ : ℝ) ≤ t := hN.trans (not_le.1 hlt).le
      exact_mod_cast this
  · have hv : ∀ {t}, f (g t) ∈ pt '' closedBall X R₀ → dist (φ t) X ≤ R₀ ∧ value (f (g t)) = φ t := by
      rintro t ⟨z, hz, hz'⟩
      rw [hφ1 hz'.symm, ← hz']; exact ⟨hz, rfl⟩
    refine hcnt n α β D hD hD' hdis fun i => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := hab i
    refine ⟨h1, h2, h3, fun t ht => (hv (h4 t ht)).1, ?_⟩
    rwa [← (hv (h4 _ (left_mem_Icc.2 h2))).2, ← (hv (h4 _ (right_mem_Icc.2 h2))).2]

end CriticalFK.P860
