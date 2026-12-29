import CriticalFK.P25Cell
import LQGMetric.Complex.HarmonicComp

/-! P25: the deterministic inequality for the mean of the union of two closed sets, at one point. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P25
open Disc

/-- The mean value property for the positive part, against the weighted disc. -/
theorem mean_pos {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (ball 0 1)) (b : ℝ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1) :
    ENNReal.ofReal (g 0 - b) * mass (ball 0 ρ) ≤
      ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (g x - b) := by
  obtain ⟨r, hr, hr1⟩ := exists_between hρ
  have hcl : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hgc : ContinuousOn g (closedBall 0 r) := fun x hx =>
    (hg x (hcl hx)).1.continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hgc
  set M : ℝ := max M₀ |b| with hM
  have hMb : 0 ≤ b + M := by
    have := (neg_abs_le b).trans' (neg_le_neg (le_max_right M₀ |b|)); linarith
  have hMg : ∀ x ∈ closedBall (0 : ℂ) r, 0 ≤ g x + M := fun x hx => by
    have h1 := hM₀ x hx
    rw [Real.norm_eq_abs] at h1
    have h2 := neg_abs_le (g x)
    have h3 := le_max_left M₀ |b|
    linarith
  have hf : InnerProductSpace.HarmonicOnNhd (fun x => g x + M) (ball 0 r) := fun x hx =>
    (hg x (hcl (ball_subset_closedBall hx))).add (InnerProductSpace.harmonicAt_const M)
  have hrad := lintegral_radial hr.le hf (fun x hx => hMg x (ball_subset_closedBall hx))
    (wt_cont hr1.le) fun t ht => wt_nonneg hr1.le ht
  have hw : ∀ x ∈ ball (0 : ℂ) ρ, 0 ≤ wt ‖x‖ := fun x hx =>
    wt_nonneg hr1.le ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx).trans hr⟩
  have hwm : Measurable fun x : ℂ => ENNReal.ofReal (wt ‖x‖) := by unfold wt; fun_prop
  have hL : ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖ * (g 0 + M)) =
      ENNReal.ofReal (g 0 + M) * mass (ball 0 ρ) := by
    rw [mass, ← lintegral_const_mul _ hwm]
    refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [ENNReal.ofReal_mul (hw x hx), mul_comm]
  have hR : ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖ * (g x + M)) ≤
      (∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (g x - b)) +
        ENNReal.ofReal (b + M) * mass (ball 0 ρ) := by
    rw [mass, ← lintegral_const_mul _ hwm, ← lintegral_add_right _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
    rw [ENNReal.ofReal_mul (hw x hx), mul_comm (ENNReal.ofReal (b + M)), ← mul_add]
    gcongr
    calc ENNReal.ofReal (g x + M) = ENNReal.ofReal ((g x - b) + (b + M)) := by congr 1; ring
      _ ≤ _ := ENNReal.ofReal_add_le
  have hfin : ENNReal.ofReal (b + M) * mass (ball 0 ρ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mass_lt_top hρ).ne
  rcases le_total (g 0) b with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]; exact zero_le
  · have h1 := hL.symm.trans_le (hrad.symm.trans_le hR)
    have h2 : ENNReal.ofReal (g 0 + M) =
        ENNReal.ofReal (g 0 - b) + ENNReal.ofReal (b + M) := by
      rw [← ENNReal.ofReal_add (by linarith) hMb]; congr 1; ring
    rw [h2, add_mul] at h1
    exact (ENNReal.add_le_add_iff_right hfin).1 h1

variable {O V VA VB : Set ℂ} {z : ℂ} {φ f φ' f' φA fA φB fB : ℂ → ℂ}

/-- The two parts of the bound: where the radii are close, and where they are comparable. -/
def part (O : Set ℂ) (φ φ' : ℂ → ℂ) (c η T : ℝ) (w : ℂ → ℝ) (y : ℂ) : ℝ≥0∞ :=
  (O ∩ {y | (1 - η) * cr φ' y ≤ cr φ y}).indicator (fun y => ENNReal.ofReal |w y|) y +
    (O ∩ {y | c * cr φ' y ≤ cr φ y}).indicator (fun y => ENNReal.ofReal (w y ^ 2 / T)) y

theorem one_side (hO : Cell O z φ f) (hV : Cell V z φ' f') (hOV : O ⊆ V) (w : ℂ → ℝ)
    {c η T ε : ℝ} (hc : 0 < c) (hη : 0 < η) (hT : 0 < T) (hε : 0 < ε) :
    ∃ R < 1, ∀ ρ, R < ρ → ρ < 1 →
      ∫⁻ x in ball 0 ρ ∩ {x | c * cr φ' (f x) ≤ cr φ (f x)},
          ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal |w (f x)| ≤
        ENNReal.ofReal ε * mass (ball 0 ρ) +
          ENNReal.ofReal ((c ^ 2)⁻¹) * ∫⁻ y, dens V φ' ρ y * part O φ φ' c η T w y := by
  obtain ⟨hd, hi, hm, h0, hh⟩ := hO.trans_props hV hOV
  set ψ : ℂ → ℂ := fun x => φ' (f x) with hψ
  obtain ⟨R, hR, hdet⟩ := det hd hi hm hc hη (show 0 < ε / T by positivity)
  refine ⟨R, hR, fun ρ hρ hρ1 => ?_⟩
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ1.le
  have hq : ∀ x ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t * cr φ' (f x) ≤ cr φ (f x) ↔ t ≤ hyp ψ x :=
    fun x hx t => by rw [hh x hx, le_div_iff₀ (hV.cr_pos (hOV (hO.mf hx)))]
  set S : Set ℂ := ball 0 ρ ∩ {x | c ≤ hyp ψ x} with hS
  have hSe : ball 0 ρ ∩ {x | c * cr φ' (f x) ≤ cr φ (f x)} = S := by
    ext x; exact and_congr_right fun hx => hq x (hsub hx) c
  set Φ : ℂ → ℝ≥0∞ := part O φ φ' c η T w with hΦ
  set Bd : Set ℂ := ball 0 ρ ∩ {x | c ≤ hyp ψ x ∧ hyp ψ x ≤ 1 - η} with hBd
  have hhm : ContinuousOn (hyp ψ) (ball 0 1) := hyp_cont hd hm
  have hBm : MeasurableSet Bd := by
    have e : Bd = ball 0 ρ ∩ (ball 0 1 \ ((ball 0 1 ∩ hyp ψ ⁻¹' Iio c) ∪
        (ball 0 1 ∩ hyp ψ ⁻¹' Ioi (1 - η)))) := by
      ext x
      constructor
      · rintro ⟨hx, h1, h2⟩
        refine ⟨hx, hsub hx, ?_⟩
        rintro (h | h)
        · exact not_lt.2 h1 h.2
        · exact not_lt.2 h2 h.2
      · rintro ⟨hx, hx1, h⟩
        exact ⟨hx, not_lt.1 fun h' => h (Or.inl ⟨hx1, h'⟩), not_lt.1 fun h' => h (Or.inr ⟨hx1, h'⟩)⟩
    rw [e]
    exact measurableSet_ball.inter (measurableSet_ball.diff
      ((hhm.isOpen_inter_preimage isOpen_ball isOpen_Iio).measurableSet.union
        (hhm.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet))
  have hSm : MeasurableSet S := by
    have e : S = ball 0 ρ \ (ball 0 1 ∩ hyp ψ ⁻¹' Iio c) := by
      ext x
      constructor
      · exact fun hx => ⟨hx.1, fun h => not_lt.2 (show c ≤ hyp ψ x from hx.2) h.2⟩
      · exact fun hx => ⟨hx.1, show c ≤ hyp ψ x from not_lt.1 fun h => hx.2 ⟨hsub hx.1, h⟩⟩
    rw [e]
    exact measurableSet_ball.diff
      (hhm.isOpen_inter_preimage isOpen_ball isOpen_Iio).measurableSet
  have hwm : Measurable fun x : ℂ => ENNReal.ofReal (wt ‖x‖) := by unfold wt; fun_prop
  rw [hSe]
  calc _ ≤ ∫⁻ x in S, (Bd.indicator (fun x => ENNReal.ofReal T * ENNReal.ofReal (wt ‖x‖)) x +
        ENNReal.ofReal (wt ‖x‖) * Φ (f' (ψ x))) := by
        refine setLIntegral_mono' hSm fun x hx => ?_
        have hx1 := hsub hx.1
        have hfx := hO.mf hx1
        have hcx : c ≤ hyp ψ x := hx.2
        rw [show f' (ψ x) = f x from hV.right _ (hOV hfx)]
        have h2 : (O ∩ {y | c * cr φ' y ≤ cr φ y}).indicator
            (fun y => ENNReal.ofReal (w y ^ 2 / T)) (f x) = ENNReal.ofReal (w (f x) ^ 2 / T) :=
          indicator_of_mem (show f x ∈ O ∩ {y | c * cr φ' y ≤ cr φ y} from
            ⟨hfx, (hq x hx1 c).2 hcx⟩) _
        by_cases hη1 : 1 - η ≤ hyp ψ x
        · have h1 : (O ∩ {y | (1 - η) * cr φ' y ≤ cr φ y}).indicator
              (fun y => ENNReal.ofReal |w y|) (f x) = ENNReal.ofReal |w (f x)| :=
            indicator_of_mem (show f x ∈ O ∩ {y | (1 - η) * cr φ' y ≤ cr φ y} from
              ⟨hfx, (hq x hx1 _).2 hη1⟩) _
          refine le_add_left ?_
          rw [hΦ, part, h1]
          gcongr
          exact le_self_add
        · have h3 : x ∈ Bd := ⟨hx.1, hcx, (not_le.1 hη1).le⟩
          rw [indicator_of_mem h3, mul_comm (ENNReal.ofReal T), ← mul_add]
          gcongr
          rw [hΦ, part, h2]
          calc ENNReal.ofReal |w (f x)| ≤ ENNReal.ofReal (T + w (f x) ^ 2 / T) := by
                apply ENNReal.ofReal_le_ofReal
                have h4 := sq_abs (w (f x))
                have h5 := abs_nonneg (w (f x))
                rw [← h4, ← sub_nonneg]
                have h6 : T + |w (f x)| ^ 2 / T - |w (f x)| =
                    ((|w (f x)| - T / 2) ^ 2 + 3 * T ^ 2 / 4) / T := by field_simp; ring
                rw [h6]; positivity
            _ = ENNReal.ofReal T + ENNReal.ofReal (w (f x) ^ 2 / T) :=
                ENNReal.ofReal_add hT.le (by positivity)
            _ ≤ _ := by gcongr; exact le_add_self
    _ = (∫⁻ x in S, Bd.indicator (fun x => ENNReal.ofReal T * ENNReal.ofReal (wt ‖x‖)) x) +
        ∫⁻ x in S, ENNReal.ofReal (wt ‖x‖) * Φ (f' (ψ x)) :=
        lintegral_add_left ((hwm.const_mul _).indicator hBm) _
    _ ≤ ENNReal.ofReal T * mass Bd + ENNReal.ofReal ((c ^ 2)⁻¹) *
        ∫⁻ y in ball 0 ρ, ENNReal.ofReal (wt ‖y‖) * Φ (f' y) := by
        refine add_le_add ?_ (push hd hi hm h0 hc hρ1.le fun y => Φ (f' y))
        calc _ ≤ ∫⁻ x, Bd.indicator (fun x => ENNReal.ofReal T * ENNReal.ofReal (wt ‖x‖)) x :=
              setLIntegral_le_lintegral _ _
          _ = _ := by rw [lintegral_indicator hBm, lintegral_const_mul _ hwm, mass]
    _ ≤ _ := by
        rw [hV.lintegral_dens hρ1.le]
        refine add_le_add ?_ le_rfl
        calc ENNReal.ofReal T * mass Bd ≤ ENNReal.ofReal T *
              (ENNReal.ofReal (ε / T) * mass (ball 0 ρ)) := by gcongr; exact hdet ρ hρ hρ1
          _ = _ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hT.le, mul_div_cancel₀ _ hT.ne']

/-- The bound for the mean of the union, at one point. -/
theorem two_sides (hO : Cell O z φ f) (hA : Cell VA z φA fA) (hB : Cell VB z φB fB)
    (hOA : O ⊆ VA) (hOB : O ⊆ VB)
    (hcov : ∀ y ∈ O, infDist y VAᶜ ≤ infDist y Oᶜ ∨ infDist y VBᶜ ≤ infDist y Oᶜ)
    {u wA wB : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u O) {b : ℝ}
    (huA : ∀ y ∈ O, u y - b ≤ |wA y|) (huB : ∀ y ∈ O, u y - b ≤ |wB y|)
    {η T ε : ℝ} (hη : 0 < η) (hT : 0 < T) (hε : 0 < ε) :
    ∃ R < 1, ∀ ρ, R < ρ → ρ < 1 →
      ENNReal.ofReal (u z - b) * mass (ball 0 ρ) ≤ ENNReal.ofReal ε * mass (ball 0 ρ) +
        ENNReal.ofReal (48 ^ 2) * ((∫⁻ y, dens VA φA ρ y * part O φ φA (1 / 48) η T wA y) +
          ∫⁻ y, dens VB φB ρ y * part O φ φB (1 / 48) η T wB y) := by
  obtain ⟨RA, hRA, h1⟩ := one_side hO hA hOA wA (show (0 : ℝ) < 1 / 48 by norm_num) hη hT
    (half_pos hε)
  obtain ⟨RB, hRB, h2⟩ := one_side hO hB hOB wB (show (0 : ℝ) < 1 / 48 by norm_num) hη hT
    (half_pos hε)
  refine ⟨max 0 (max RA RB), max_lt one_pos (max_lt hRA hRB), fun ρ hρ hρ1 => ?_⟩
  have hρ0 : 0 < ρ := (le_max_left _ _).trans_lt hρ
  have hρA : RA < ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hρ
  have hρB : RB < ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hρ
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ1.le
  have hg : InnerProductSpace.HarmonicOnNhd (fun x => u (f x)) (ball 0 1) :=
    LQGMetric.harmonicOnNhd_comp_holo hO.isOpen isOpen_ball hu hO.df hO.mf
  have h0 := mean_pos hg b hρ0 hρ1
  rw [hO.zero] at h0
  have e : ((1 / 48 : ℝ) ^ 2)⁻¹ = 48 ^ 2 := by norm_num
  rw [e] at h1 h2
  set SA : Set ℂ := ball 0 ρ ∩ {x | 1 / 48 * cr φA (f x) ≤ cr φ (f x)} with hSA
  set SB : Set ℂ := ball 0 ρ ∩ {x | 1 / 48 * cr φB (f x) ≤ cr φ (f x)} with hSB
  have hcovS : ball (0 : ℂ) ρ ⊆ SA ∪ SB := fun x hx => by
    have hfx := hO.mf (hsub hx)
    have k := (hO.cr_koebe hfx).1
    rcases hcov _ hfx with h | h
    · exact Or.inl ⟨hx, show 1 / 48 * cr φA (f x) ≤ cr φ (f x) by
        have := (hA.cr_koebe (hOA hfx)).2; linarith⟩
    · exact Or.inr ⟨hx, show 1 / 48 * cr φB (f x) ≤ cr φ (f x) by
        have := (hB.cr_koebe (hOB hfx)).2; linarith⟩
  have key : ∀ (w : ℂ → ℝ), (∀ y ∈ O, u y - b ≤ |w y|) → ∀ s ⊆ ball (0 : ℂ) ρ,
      ∫⁻ x in s, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (u (f x) - b) ≤
        ∫⁻ x in s, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal |w (f x)| := by
    intro w hw s hs
    refine lintegral_mono_ae ?_
    have : ∀ᵐ x ∂volume.restrict s, x ∈ ball (0 : ℂ) ρ :=
      ae_mono (Measure.restrict_mono hs le_rfl) (ae_restrict_mem measurableSet_ball)
    filter_upwards [this] with x hx
    gcongr
    exact hw _ (hO.mf (hsub hx))
  calc _ ≤ _ := h0
    _ ≤ ∫⁻ x in SA ∪ SB, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (u (f x) - b) :=
        lintegral_mono_set hcovS
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add ((key wA huA SA inter_subset_left).trans (h1 ρ hρA hρ1))
        ((key wB huB SB inter_subset_left).trans (h2 ρ hρB hρ1))
    _ = _ := by
        have : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        rw [this]; ring

end CriticalFK.P25
