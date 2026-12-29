import CriticalFK.P576Facts

/-! One helper run read at two neighbouring scales. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

variable {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters} {φ : ℕ → ℕ}
  {w : PassageArray c.moment} {L : Filter (ℕ × Sample c)}

lemma unit_succ (hR : 0 < c.shellRatio) (s : S20.LargeParameters) (i : ℤ) :
    unitAt c s 1 i = unitAt c s 0 i / c.shellRatio := by
  have hR0 : (0:ℝ) < c.shellRatio := by exact_mod_cast hR
  unfold unitAt S20.tangentTime
  have h1 : -(Real.log c.shellRatio * ((i+1 : ℤ) : ℝ)) =
      -(Real.log c.shellRatio * ((i+0 : ℤ) : ℝ)) - Real.log c.shellRatio := by push_cast; ring
  rw [h1, Real.exp_sub, Real.exp_log hR0, mul_div_assoc]

lemma perAt_ratio {R : ℝ} (hR : 0 < R) :
    Tendsto (fun r => perAt r / perAt (r/R)) atTop (𝓝 R) := by
  have h1 : Tendsto (fun r => R * (1 - Real.log R / Real.log r)⁻¹) atTop (𝓝 R) := by
    have h2 : Tendsto (fun r => Real.log R / Real.log r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using ((h2.const_sub 1).inv₀ (by simp)).const_mul R
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop R] with r hr hrR
  have hr0 : 0 < r := by linarith
  have h3 : 0 < Real.log r := Real.log_pos hr
  have h4 : 0 < Real.log r - Real.log R := sub_pos.mpr (Real.log_lt_log hR hrR)
  have hpi := Real.pi_pos
  unfold perAt
  rw [Real.log_div hr0.ne' hR.ne']
  have h5 : 1 - Real.log R / Real.log r = (Real.log r - Real.log R) / Real.log r := by
    field_simp
  rw [h5]
  field_simp

theorem point_dilation [L.NeBot] (hw : IsPoint c s φ w L) (hR : 2 ≤ c.shellRatio)
    (a : Fin c.moment) (i : Fin 2) (b : Bool) (k : Fin (2*c.moment))
    (hkind : ((w 1 a).aperture i b).kind ≠ .none) (hcr : ((w 1 a).aperture i b).crossing = ∞)
    (j : ℕ) : (helperAt a i b k 1 w).record.oscillation j = (c.shellRatio : ℝ≥0∞) *
      (helperAt a i b k 0 w).record.oscillation (c.shellRatio*(j+1)-1) := by
  have hR0 : (0:ℝ) < c.shellRatio := by exact_mod_cast (show 0 < c.shellRatio by omega)
  have hlim : ∀ h m, Tendsto (fun q => (readingOf c s φ h a i b k q).record.oscillation m) L
      (𝓝 ((helperAt a i b k h w).record.oscillation m)) := fun h m =>
    ((continuous_oscillation m).tendsto _).comp
      ((continuous_record.tendsto _).comp (point_helper hw h a i b k))
  have hrat : Tendsto (fun q => ENNReal.ofReal (perAt (unitOf c s φ 0 q) /
      perAt (unitOf c s φ 0 q / c.shellRatio))) L (𝓝 (c.shellRatio : ℝ≥0∞)) := by
    have := ENNReal.tendsto_ofReal ((perAt_ratio hR0).comp (hw.2 0))
    rwa [ENNReal.ofReal_natCast] at this
  refine tendsto_nhds_unique (hlim 1 j) ((ENNReal.Tendsto.mul hrat
    (Or.inl (by exact_mod_cast hR0.ne')) (hlim 0 _) (Or.inr (ENNReal.natCast_ne_top _))).congr' ?_)
  have h1 := ((continuous_kind.tendsto _).comp (point_aperture hw 1 a i b)).eventually
    ((isOpen_discrete ({.none}ᶜ : Set S20.TransferKind)).mem_nhds hkind)
  have h2 := ((continuous_crossing.tendsto _).comp (point_aperture hw 1 a i b)).eventually
    (lt_mem_nhds (hcr ▸ ENNReal.ofReal_lt_top (r := (c.shellRatio:ℝ)+1)))
  filter_upwards [h1, h2, (hw.2 1).eventually_ge_atTop 100] with q h1 h2 h3
  have hu : unitOf c s φ 1 q = unitOf c s φ 0 q / c.shellRatio :=
    unit_succ (by omega) _ _
  have hr1 : 100 ≤ unitOf c s φ 1 q := h3
  have hu' : unitOf c s φ 0 q = c.shellRatio * unitOf c s φ 1 q := by rw [hu]; field_simp
  have hR1 : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hR
  have hle : unitOf c s φ 1 q ≤ unitOf c s φ 0 q := by rw [hu']; nlinarith
  have hP1 := perAt_pos hr1
  have hP0 := perAt_pos (hr1.trans hle)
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
  have hst := reading_stable q.2.1.1 q.2.1.2 (r := unitOf c s φ 1 q) (r' := unitOf c s φ 0 q)
    (P := perAt (unitOf c s φ 1 q)) (P' := perAt (unitOf c s φ 0 q)) a i b k hap
  rcases hst with ⟨e1,e2⟩ | ⟨X,e1,e2⟩
  · simp only [readingOf, e1, e2, S20.zeroTangent, mul_zero]
  · simp only [readingOf, e1, e2]
    rw [hu, osc_scale X 0 (by omega) hP0 (by rw [← hu]; exact hP1) j]

end CriticalFK.P576
