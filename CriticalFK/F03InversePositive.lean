import CriticalFK.F03InverseEstimates
import CriticalFK.F03EllipticConjugation

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate

namespace CriticalFK.F03

lemma logarithmicCenter_ofReal_conj {x : ℝ} (hx : 0 < x) :
    conj (logarithmicCenter (x : ℂ)) = logarithmicCenter (x : ℂ) := by
  have he : Complex.log (1 / (x : ℂ)) = (Real.log (1 / x) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_log (by positivity)]
  simp only [logarithmicCenter, he, map_div₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal]

lemma singularInverse_real_of_spec {x : ℝ} (hx : 0 < x)
    (hs : InverseRoot (x : ℂ) (singularInverse (x : ℂ))) :
    (singularInverse (x : ℂ)).im = 0 ∧ 0 < (singularInverse (x : ℂ)).re := by
  have hb : conj (singularInverse (x : ℂ)) ∈
      ball (logarithmicCenter (x : ℂ)) (‖logarithmicCenter (x : ℂ)‖ / 2) := by
    have h := hs.mem_ball
    simp only [mem_ball, dist_eq_norm] at h ⊢
    rw [← logarithmicCenter_ofReal_conj hx, ← map_sub, RCLike.norm_conj]
    simpa only [RCLike.norm_conj] using h
  have he := hs.unique (conj (singularInverse (x : ℂ))) hb (by
    rw [deltaOfSigma_conj hs.mem_slit, hs.map_eq, Complex.conj_ofReal])
  have hi : (singularInverse (x : ℂ)).im = 0 := by
    have hh := congrArg Complex.im he
    simp only [Complex.conj_im] at hh
    linarith
  refine ⟨hi, ?_⟩
  exact hs.mem_slit.resolve_right (by simp only [hi, ne_eq, not_true_eq_false, not_false_eq_true])

lemma positiveReal_sector {ε x : ℝ} (hεπ : ε < π) (hx : 0 < x) :
    (x : ℂ) ∈ slitSector ε := by
  refine ⟨Complex.ofReal_ne_zero.mpr hx.ne', ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
  linarith

lemma singularInverse_positive : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, 0 < x → x < R →
    (singularInverse (x : ℂ)).im = 0 ∧ 0 < (singularInverse (x : ℂ)).re ∧
      (singularInverse (x : ℂ)).re < 1 := by
  have hε : 0 < π / 2 := half_pos pi_pos
  have hεπ : π / 2 < π := by linarith [pi_pos]
  have hn : ∀ᶠ z in sectorFilter (π / 2), ‖singularInverse z‖ < 1 := by
    have h := (singularInverse_punctured_tendsto hε hεπ).mono_right nhdsWithin_le_nhds
    filter_upwards [h.eventually (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1))] with z hz
    simpa only [mem_ball, dist_zero_right] using hz
  obtain ⟨R, hR, hspec⟩ := sector_eventually_radius
    ((singularInverse_eventually_spec hε hεπ).and hn)
  refine ⟨R, hR, fun x hx hxR => ?_⟩
  have hs : (x : ℂ) ∈ smallSector (π / 2) R := by
    refine ⟨positiveReal_sector hεπ hx, ?_⟩
    simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] using hxR
  have hh := hspec (x : ℂ) hs
  have hr := singularInverse_real_of_spec hx hh.1
  exact ⟨hr.1, hr.2, (Complex.re_le_norm _).trans_lt hh.2⟩

end CriticalFK.F03
