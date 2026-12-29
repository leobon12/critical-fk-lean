import CriticalFK.P575Plan
import CriticalFK.P576Core
import CriticalFK.P576Far

/-! P1391 (Gap3 of the plan P575): the exterior margin of the selected aperture is multiplied
by the shell ratio when the scale is shifted by one. Before the limit both scales read the same
aperture, and cutoff `K` at the larger scale is EXACTLY cutoff `R (K+1) - 1` at the smaller one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1391
open I01 S08 P574 P576

lemma continuous_margin {d : ℕ} (K : ℕ) : Continuous fun g : ApertureReading d => g.margin K :=
  (continuous_apply K).comp (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (apertureHomeo d).continuous)))

/-- The same aperture read at the scales `r'` and `r = r'/R`. -/
lemma margin_scale {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) {r r' P P' : ℝ} {R : ℕ}
    (hR : 0 < R) (hr : r' = R * r) (hP : 0 < P) (hP' : 0 < P') (a : Fin d) (i : Fin 2)
    (past : Bool) (hk : (apertureReading z t r P a i past).kind ≠ .none)
    (h : z.trace.aperture (z.trace.label (t a).toNat i) past (startAt past (t a).toNat r') =
      z.trace.aperture (z.trace.label (t a).toNat i) past (startAt past (t a).toNat r)) (K : ℕ) :
    (apertureReading z t r P a i past).margin (R*(K+1)-1) =
      ENNReal.ofReal (P'/P) * (apertureReading z t r' P' a i past).margin K := by
  have hcut : (((R*(K+1)-1 : ℕ) : ℝ) + 1) * r = ((K:ℝ)+1) * r' := by
    rw [Nat.cast_sub (Nat.mul_pos hR (Nat.succ_pos K)), hr]; push_cast; ring
  have h0 : ENNReal.ofReal (P'/P) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hv : ∀ x : ℝ, ENNReal.ofReal (x/P) = ENNReal.ofReal (P'/P) * ENNReal.ofReal (x/P') := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  unfold startAt at h
  unfold apertureReading at hk ⊢
  dsimp only at hk ⊢
  rw [h, ite_eq_right hk, ite_eq_right hk]
  rw [hcut, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine iInf_congr fun u => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  exact iInf_congr fun _ => hv _

lemma margin_mono {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) {r P : ℝ} (hr : 0 ≤ r)
    (a : Fin d) (i : Fin 2) (past : Bool) : Monotone (apertureReading z t r P a i past).margin := by
  intro K K' hK
  have hc : ((K:ℝ)+1)*r ≤ ((K':ℝ)+1)*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hK) hr
  unfold apertureReading
  dsimp only
  by_cases hk : (z.trace.aperture (z.trace.label (t a).toNat i) past
      (if past = true then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).kind = .none
  · rw [ite_eq_left hk, ite_eq_left hk]
  rw [ite_eq_right hk, ite_eq_right hk]
  refine le_iInf₂ fun u hu => iInf₂_le u ⟨hu.1,?_⟩
  have h2 := hu.2
  cases past
  · simp only [Bool.false_eq_true, ite_false] at h2 ⊢
    exact ⟨by linarith [h2.1],h2.2⟩
  · simp only [ite_true] at h2 ⊢
    exact ⟨h2.1,by linarith [h2.2]⟩

variable {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters} {φ : ℕ → ℕ}
  {w : PassageArray c.moment} {L : Filter (ℕ × Sample c)}

lemma point_margin (hw : IsPoint c s φ w L) (h : ℤ) (a : Fin c.moment) (i : Fin 2) (b : Bool)
    (K : ℕ) : Tendsto (fun q => (apertureOf c s φ h a i b q).margin K) L
      (𝓝 (((w h a).aperture i b).margin K)) :=
  ((continuous_margin K).tendsto _).comp (point_aperture hw h a i b)

lemma point_mono [L.NeBot] (hw : IsPoint c s φ w L) (h : ℤ) (a : Fin c.moment) (i : Fin 2)
    (b : Bool) : Monotone ((w h a).aperture i b).margin := by
  intro K K' hK
  refine le_of_tendsto_of_tendsto (point_margin hw h a i b K) (point_margin hw h a i b K') ?_
  filter_upwards [(hw.2 h).eventually_ge_atTop 0] with q hq
  exact margin_mono _ _ hq a i b hK

theorem point_margin_dilation [L.NeBot] (hw : IsPoint c s φ w L) (hR : 2 ≤ c.shellRatio)
    (a : Fin c.moment) (i : Fin 2) (b : Bool)
    (hkind : ((w 1 a).aperture i b).kind ≠ .none) (hcr : ((w 1 a).aperture i b).crossing = ∞)
    (K : ℕ) : ((w 1 a).aperture i b).margin (c.shellRatio*(K+1)-1) =
      (c.shellRatio : ℝ≥0∞) * ((w 0 a).aperture i b).margin K := by
  have hR0 : (0:ℝ) < c.shellRatio := by exact_mod_cast (show 0 < c.shellRatio by omega)
  have hrat : Tendsto (fun q => ENNReal.ofReal (perAt (unitOf c s φ 0 q) /
      perAt (unitOf c s φ 0 q / c.shellRatio))) L (𝓝 (c.shellRatio : ℝ≥0∞)) := by
    have := ENNReal.tendsto_ofReal ((perAt_ratio hR0).comp (hw.2 0))
    rwa [ENNReal.ofReal_natCast] at this
  refine tendsto_nhds_unique (point_margin hw 1 a i b _) ((ENNReal.Tendsto.mul hrat
    (Or.inl (by exact_mod_cast hR0.ne')) (point_margin hw 0 a i b K)
    (Or.inr (ENNReal.natCast_ne_top _))).congr' ?_)
  have h1 := ((continuous_kind.tendsto _).comp (point_aperture hw 1 a i b)).eventually
    ((isOpen_discrete ({.none}ᶜ : Set S20.TransferKind)).mem_nhds hkind)
  have h2 := ((continuous_crossing.tendsto _).comp (point_aperture hw 1 a i b)).eventually
    (lt_mem_nhds (hcr ▸ ENNReal.ofReal_lt_top (r := (c.shellRatio:ℝ)+1)))
  filter_upwards [h1, h2, (hw.2 1).eventually_ge_atTop 100] with q h1 h2 h3
  have hu : unitOf c s φ 1 q = unitOf c s φ 0 q / c.shellRatio := unit_succ (by omega) _ _
  have hr1 : 100 ≤ unitOf c s φ 1 q := h3
  have hu' : unitOf c s φ 0 q = c.shellRatio * unitOf c s φ 1 q := by rw [hu]; field_simp
  have hR1 : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hR
  have hle : unitOf c s φ 1 q ≤ unitOf c s φ 0 q := by rw [hu']; nlinarith
  have hap := aperture_stable q.2.1.1.trace
    (q.2.1.1.trace.label (q.2.1.2 a).toNat i) b (q.2.1.2 a).toNat hle h1 (by
      have h4 : ENNReal.ofReal ((c.shellRatio:ℝ)+1) <
          ENNReal.ofReal |((q.2.1.2 a).toNat : ℝ) - (q.2.1.1.trace.aperture
            (q.2.1.1.trace.label (q.2.1.2 a).toNat i) b
              (startAt b (q.2.1.2 a).toNat (unitOf c s φ 1 q))).step| /
            ENNReal.ofReal (unitOf c s φ 1 q) := h2
      rw [← ENNReal.ofReal_div_of_pos (by linarith),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), lt_div_iff₀ (by linarith)] at h4
      rw [hu']; linarith)
  rw [← hu]
  exact (margin_scale q.2.1.1 q.2.1.2 (by omega) hu' (perAt_pos hr1) (perAt_pos (hr1.trans hle))
    a i b h1 hap K).symm

/-- The least distances grow to the exterior margin, which is multiplied by the ratio. -/
lemma sup_dilation {R : ℕ} (hR : 0 < R) {m m' : ℕ → ℝ≥0∞} (hm : Monotone m')
    (h : ∀ K, m' (R*(K+1)-1) = (R : ℝ≥0∞) * m K) : ⨆ K, m' K = (R : ℝ≥0∞) * ⨆ K, m K := by
  rw [ENNReal.mul_iSup]
  simp only [← h]
  refine le_antisymm (iSup_le fun K => le_iSup_of_le K (hm ?_))
    (iSup_le fun K => le_iSup m' _)
  have := Nat.le_mul_of_pos_left (K+1) hR
  omega

theorem Gap3_of : CriticalFK.P575.Gap3 := by
  intro hMain _ c buffers s interval hb hs hf φ ν hν a
  have hP := hν.2.1
  have hR : 2 ≤ c.shellRatio := hs.1.2.2.2.2.2.2.2
  have hl := P574.liftFacts c buffers s interval hs hf
  obtain ⟨-,hst,hco⟩ := hMain c buffers s interval hb hs hf φ ν hν a
  have hinv := shift_invariant hs hl hν
  have hm : Measurable fun w : PassageArray c.moment => passageOf (w 0 a) :=
    measurable_passageOf.comp (P575.measurable_base 0 a)
  have hm' : Measurable fun (w : PassageArray c.moment) h a => (w h a).main :=
    continuous_mainArray.measurable
  have hc0 : ∀ᵐ w ∂ν, P576.CoreFacts (w 0 a).main := ae_of_ae_map hm.aemeasurable hco.2
  have hd : ∀ᵐ w ∂ν, ∀ a, S20.DilationCoherent c.shellRatio fun h => (w h a).main :=
    ae_of_ae_map hm'.aemeasurable hst.2.2.2
  have hc1 : ∀ᵐ w ∂ν, P576.CoreFacts (w 1 a).main := ae_shift hinv hc0
  have ha1 : ∀ᵐ w ∂ν, S20.ExactlyOnePositive (w 1 a).main →
      (P575.selected (w 1 a)).crossing = ∞ ∧ (P575.selected (w 1 a)).kind ≠ .none :=
    ae_shift hinv (aperture_far hb hs hl hf hν a)
  filter_upwards [hc0, hd, hc1, ha1, ae_isPoint hs hl hν] with w h0 hd h1 ha1 ⟨L,hL,hw⟩
  obtain ⟨hiff,hhalf⟩ : (S20.ExactlyOnePositive (w 1 a).main ↔ S20.ExactlyOnePositive (w 0 a).main) ∧
      (S20.ExactlyOnePositive (w 0 a).main →
        positiveHalf (w 1 a).main = positiveHalf (w 0 a).main) := half_dilate (R := c.shellRatio) (by omega) h0 h1
    (fun j => (hd a).1 0 j) (fun t b ht => (hd a).2 0 t b false ht)
  unfold P575.marginScore
  by_cases he : S20.ExactlyOnePositive (w 0 a).main
  · have he1 := hiff.mpr he
    obtain ⟨hcr,hk⟩ := ha1 he1
    rw [ite_eq_left he, ite_eq_left he1]
    unfold P575.selected at hcr hk ⊢
    rw [hhalf he] at hcr hk ⊢
    exact sup_dilation (by omega) (point_mono hw 1 a _ _)
      (point_margin_dilation hw hR a _ _ hk hcr)
  · rw [ite_eq_right he, ite_eq_right fun h => he (hiff.mp h), mul_zero]

end CriticalFK.P1391
