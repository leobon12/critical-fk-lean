import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowBoundary
import InteractingSLE.Spec.Supplement.RLCG8DetRelBoundary
import InteractingSLE.Spec.ZhanGT4.A2TipSepGeom
import InteractingSLE.Foundations.Loewner.RealPoints

/-! P114: the real Loewner flow on either side of the driver. A point which is swallowed at time `σ`
has points behind it which are alive at time `σ` and as close to the driver as we like. -/
noncomputable section
open Complex Set Filter Topology
namespace CriticalFK.P114
open QuantumZipper (H fwdHull fwdMap IsForwardSol)
open InteractingSLE (RealSwallowAt)

/-- The sign of a side: the side `false` is the positive half-line. -/
def sg (i : Bool) : ℝ := if i then -1 else 1

theorem sg_cases (i : Bool) : (i = false ∧ sg i = 1) ∨ (i = true ∧ sg i = -1) := by cases i <;> simp [sg]
theorem sg_ne (i : Bool) : sg i ≠ 0 := by cases i <;> simp [sg]
theorem sg_sq (i : Bool) (y : ℝ) : sg i * (sg i * y) = y := by cases i <;> simp [sg]

/-- The real point `x` is not swallowed up to time `t`. -/
def Alv (W : ℝ → ℝ) (x t : ℝ) : Prop := ∃ v, IsForwardSol W (x : ℂ) t v

variable {W : ℝ → ℝ}

theorem alv_neg {x t : ℝ} : Alv (fun s => -W s) (-x) t ↔ Alv W x t := InteractingSLE.exists_isForwardSol_neg_iff

theorem Alv.le {x s t : ℝ} (h : Alv W x t) (hs : 0 ≤ s) (hst : s ≤ t) : Alv W x s :=
  h.imp fun _ hv => QuantumZipper.isForwardSol_restrict hv hs hst

theorem alv_iff (hW : Continuous W) (hW0 : W 0 = 0) {x t : ℝ} (hx : x ≠ 0) (ht : 0 ≤ t) :
    Alv W x t ↔ (x : ℂ) ∉ closure (fwdHull W t) :=
  ⟨fun ⟨_, hv⟩ => InteractingSLE.ZhanGT4.A2TipSep.not_mem_closure_fwdHull_of_isForwardSol hW ht hv,
    fun h => InteractingSLE.RLC.G8Det.alive_of_notMem_closure hW (by rwa [hW0]) ht h⟩

theorem alv_limit (hW : Continuous W) {x t : ℝ} (ht : 0 ≤ t) (h : Alv W x t) :
    Tendsto (fwdMap W t) (𝓝[H] (x : ℂ)) (𝓝 (fwdMap W t x)) := by
  obtain ⟨v, hv⟩ := h
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨ht, le_rfl⟩]
  exact InteractingSLE.tendsto_fwdMap_of_isForwardSol hW ht hv

/-! ### The positive side -/

theorem alv_mono_pos (hW : Continuous W) (hW0 : W 0 = 0) {x y t : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hxy : x ≤ y)
    (h : Alv W x t) : Alv W y t := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact h
  · obtain ⟨v, hv⟩ := h
    exact QuantumZipper.RS.exists_isForwardSol_of_lt hW ht (by rw [hW0]; exact hx) hlt hv

theorem far_alv (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) : ∃ M > 0, ∀ x : ℝ, M < |x| → Alv W x t := by
  obtain ⟨R, hR⟩ := (InteractingSLE.isBounded_fwdHull hW t).closure.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  have h1 : 1 < |x| := (le_max_right _ _).trans_lt hx
  refine (alv_iff hW hW0 (fun h => by rw [h, abs_zero] at h1; linarith) ht).2 fun h => ?_
  have h2 := mem_closedBall_zero_iff.1 (hR h)
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith [(le_max_left R 1).trans_lt hx]

/-- The distance of two lines of the flow decreases. -/
theorem gap_le (hW : Continuous W) (hW0 : W 0 = 0) {x y t : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hxy : x < y)
    (h : Alv W x t) (h' : Alv W y t) : (fwdMap W t y).re - (fwdMap W t x).re ≤ y - x := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := h'
  obtain ⟨c, hc, hcv⟩ := InteractingSLE.exists_pos_le_re_of_isForwardSol hW hW0 hx ht hv
  have hlt := InteractingSLE.re_lt_of_isForwardSol hW hW0 hx hxy hv hw
  have hcw : ∀ s ∈ Icc 0 t, c ≤ (w s).re := fun s hs => (hcv s hs).trans (hlt s hs).le
  have d1 := fun s hs => InteractingSLE.hasDerivWithinAt_re_add_of_isForwardSol hW hv hcv (t := s) hs
  have d2 := fun s hs => InteractingSLE.hasDerivWithinAt_re_add_of_isForwardSol hW hw hcw (t := s) hs
  have hr : ∀ s ∈ Icc 0 t, ∀ u : ℝ, c ≤ u → QuantumZipper.RS.realVf W c s (u + W s) = 2 / u := fun s _ u hu => by
    rw [QuantumZipper.RS.realVf, add_sub_cancel_right, QuantumZipper.RS.realDrift_of_le hu]
  have hanti : AntitoneOn (fun s => ((w s).re + W s) - ((v s).re + W s)) (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs => ((d2 s hs).sub (d1 s hs)).continuousWithinAt)
      (fun s hs => ((d2 s (interior_subset hs)).sub (d1 s (interior_subset hs))).mono interior_subset) fun s hs => ?_
    have hs := interior_subset hs
    rw [hr s hs _ (hcw s hs), hr s hs _ (hcv s hs)]
    have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) (hc.trans_le (hcv s hs)) (hlt s hs).le
    linarith
  have h0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only at h0
  rw [QuantumZipper.FwdHolo.sol_zero hw ht, QuantumZipper.FwdHolo.sol_zero hv ht, hW0] at h0
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hw ⟨ht, le_rfl⟩, InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨ht, le_rfl⟩]
  simp at h0
  linarith

theorem swallow_max (hW : Continuous W) (hW0 : W 0 = 0) {y σ : ℝ} (hy : 0 < y) (h : RealSwallowAt W y σ) :
    ∃ Y ≥ y, RealSwallowAt W Y σ ∧ ∀ y' > Y, Alv W y' σ := by
  have hσ := h.1.le
  obtain ⟨M, hM, hfar⟩ := far_alv hW hW0 hσ
  set S : Set ℝ := {x | y ≤ x ∧ (x : ℂ) ∈ closure (fwdHull W σ)} with hS
  have hmem : ∀ x, y ≤ x → (x ∈ S ↔ ¬ Alv W x σ) := fun x hx => by
    rw [alv_iff hW hW0 (hy.trans_le hx).ne' hσ, not_not]; exact ⟨fun k => k.2, fun k => ⟨hx, k⟩⟩
  have hSc : IsClosed S := isClosed_Ici.inter (isClosed_closure.preimage Complex.continuous_ofReal)
  have hSy : y ∈ S := (hmem y le_rfl).2 h.2.2
  have hSb : BddAbove S := ⟨M, fun x hx => by
    by_contra k
    push Not at k
    exact (hmem x hx.1).1 hx (hfar x (k.trans_le (le_abs_self x)))⟩
  have hYS := hSc.csSup_mem ⟨y, hSy⟩ hSb
  refine ⟨sSup S, hYS.1, ⟨h.1, fun s hs => alv_mono_pos hW hW0 hs.1 hy hYS.1 (h.2.1 s hs), (hmem _ hYS.1).1 hYS⟩, fun y' hy' => ?_⟩
  by_contra k
  exact absurd (le_csSup hSb ((hmem y' (hYS.1.trans hy'.le)).2 k)) (not_le.2 hy')

theorem near_pos (hW : Continuous W) (hW0 : W 0 = 0) {y σ : ℝ} (hy : 0 < y) (h : RealSwallowAt W y σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' > y, Alv W y' σ ∧ (fwdMap W σ y').re < ε := by
  obtain ⟨Y, hyY, hY, hbeyond⟩ := swallow_max hW hW0 hy h
  have hσ := h.1
  set y' := Y + ε / 2 with hy'
  have hlt : Y < y' := by rw [hy']; linarith
  have hY0 := hy.trans_le hyY
  obtain ⟨w, hw⟩ := hbeyond y' hlt
  refine ⟨y', hyY.trans_lt hlt, ⟨w, hw⟩, ?_⟩
  have h1 : Tendsto (fun s => (fwdMap W s y').re) (𝓝[<] σ) (𝓝 (fwdMap W σ y').re) := by
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hw ⟨hσ.le, le_rfl⟩]
    have h2 : Tendsto w (𝓝[<] σ) (𝓝 (w σ)) := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hσ]
      exact (hw.1 σ ⟨hσ.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
    refine ((Complex.continuous_re.tendsto _).comp h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hσ] with s hs
    exact congrArg Complex.re (InteractingSLE.fwdMap_eq_of_isForwardSol hW hw ⟨hs.1.le, hs.2.le⟩).symm
  have h2 : Tendsto (fun s => (fwdMap W s Y).re) (𝓝[<] σ) (𝓝 0) := by
    have := (Complex.continuous_re.tendsto _).comp (InteractingSLE.tendsto_fwdMap_of_realSwallowAt hW hW0 hY0 hY)
    rwa [Complex.zero_re] at this
  have h3 : (fwdMap W σ y').re - 0 ≤ y' - Y := by
    refine le_of_tendsto (h1.sub h2) ?_
    filter_upwards [Ioo_mem_nhdsLT hσ] with s hs
    exact gap_le hW hW0 hs.1.le hY0 hlt (hY.2.1 s ⟨hs.1.le, hs.2⟩) (Alv.le ⟨w, hw⟩ hs.1.le hs.2.le)
  rw [hy'] at h3 ⊢
  linarith

/-! ### Both sides -/

/-- The position on the side `i` of the image of the point `sg i * y`. -/
def rl (W : ℝ → ℝ) (i : Bool) (t y : ℝ) : ℝ := sg i * (fwdMap W t ((sg i * y : ℝ) : ℂ)).re

theorem flip (i : Bool) (hW : Continuous W) (hW0 : W 0 = 0) : ∃ V : ℝ → ℝ, Continuous V ∧ V 0 = 0 ∧
    (∀ y t, Alv W (sg i * y) t ↔ Alv V y t) ∧ (∀ y σ, RealSwallowAt W (sg i * y) σ ↔ RealSwallowAt V y σ) ∧
    ∀ y t, 0 ≤ t → Alv V y t → rl W i t y = (fwdMap V t (y : ℂ)).re := by
  cases i
  · exact ⟨W, hW, hW0, fun y t => by simp [sg], fun y t => by simp [sg], fun y t _ _ => by simp [rl, sg]⟩
  · refine ⟨fun t => -W t, hW.neg, by simp [hW0], fun y t => ?_, fun y t => ?_, fun y t ht hy => ?_⟩
    · have := alv_neg (W := W) (x := -y) (t := t)
      rw [neg_neg] at this
      simpa [sg] using this.symm
    · have := InteractingSLE.realSwallowAt_neg_iff (W := W) (x := -y) (σ := t)
      rw [neg_neg] at this
      simpa [sg] using this.symm
    · have h1 : Alv W (-y) t := by rw [← alv_neg, neg_neg]; exact hy
      obtain ⟨v, hv⟩ := h1
      have := InteractingSLE.fwdMap_neg_real hW hv (t := t) ⟨ht, le_rfl⟩
      rw [neg_neg] at this
      rw [this]; simp [rl, sg]

theorem alv_mono (hW : Continuous W) (hW0 : W 0 = 0) (i : Bool) {x y t : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hxy : x ≤ y)
    (h : Alv W (sg i * x) t) : Alv W (sg i * y) t := by
  obtain ⟨V, h1, h2, h3, -, -⟩ := flip i hW hW0
  rw [h3] at h ⊢; exact alv_mono_pos h1 h2 ht hx hxy h

theorem exists_swallow (hW : Continuous W) (hW0 : W 0 = 0) (i : Bool) {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t)
    (h : ¬ Alv W (sg i * y) t) : ∃ σ ∈ Ioc 0 t, RealSwallowAt W (sg i * y) σ := by
  obtain ⟨V, h1, h2, h3, h4, -⟩ := flip i hW hW0
  rw [h3] at h
  obtain ⟨σ, hσ, h5⟩ := InteractingSLE.exists_realSwallowAt h1 h2 hy ht h
  exact ⟨σ, hσ, (h4 _ _).2 h5⟩

theorem near (hW : Continuous W) (hW0 : W 0 = 0) (i : Bool) {y σ : ℝ} (hy : 0 < y) (h : RealSwallowAt W (sg i * y) σ)
    {ε : ℝ} (hε : 0 < ε) : ∃ y' > y, Alv W (sg i * y') σ ∧ rl W i σ y' < ε := by
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := flip i hW hW0
  obtain ⟨y', a, b, c⟩ := near_pos h1 h2 hy ((h4 _ _).1 h) hε
  exact ⟨y', a, (h3 _ _).2 b, by rw [h5 _ _ h.1.le b]; exact c⟩

theorem rl_pos (hW : Continuous W) (hW0 : W 0 = 0) (i : Bool) {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t)
    (h : Alv W (sg i * y) t) : 0 < rl W i t y := by
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := flip i hW hW0
  rw [h3] at h
  rw [h5 _ _ ht h]
  obtain ⟨v, hv⟩ := h
  exact InteractingSLE.re_fwdMap_pos h1 h2 hy hv ⟨ht, le_rfl⟩

theorem rl_eq (hW : Continuous W) (i : Bool) {y t : ℝ} (ht : 0 ≤ t) (h : Alv W (sg i * y) t) :
    fwdMap W t ((sg i * y : ℝ) : ℂ) = ((sg i * rl W i t y : ℝ) : ℂ) := by
  obtain ⟨v, hv⟩ := h
  rw [rl, sg_sq]
  exact InteractingSLE.fwdMap_eq_ofReal_re hW hv ⟨ht, le_rfl⟩

theorem rl_lt (hW : Continuous W) (hW0 : W 0 = 0) (i : Bool) {x y t : ℝ} (hx : 0 < x) (hxy : x < y) (ht : 0 ≤ t)
    (h : Alv W (sg i * x) t) : rl W i t x < rl W i t y := by
  have h' := alv_mono hW hW0 i ht hx hxy.le h
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := flip i hW hW0
  rw [h3] at h h'
  rw [h5 _ _ ht h, h5 _ _ ht h']
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := h'
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol h1 hv ⟨ht, le_rfl⟩, InteractingSLE.fwdMap_eq_of_isForwardSol h1 hw ⟨ht, le_rfl⟩]
  exact InteractingSLE.re_lt_of_isForwardSol h1 h2 hx hxy hv hw t ⟨ht, le_rfl⟩

theorem swallow_last (hW : Continuous W) (hW0 : W 0 = 0) (i : Bool) {y σ : ℝ} (hy : 0 < y) (h : RealSwallowAt W (sg i * y) σ) :
    ∃ Y ≥ y, RealSwallowAt W (sg i * Y) σ ∧ ∀ y' > Y, Alv W (sg i * y') σ := by
  obtain ⟨V, h1, h2, h3, h4, -⟩ := flip i hW hW0
  obtain ⟨Y, a, b, c⟩ := swallow_max h1 h2 hy ((h4 _ _).1 h)
  exact ⟨Y, a, (h4 _ _).2 b, fun y' hy' => (h3 _ _).2 (c y' hy')⟩

end CriticalFK.P114
