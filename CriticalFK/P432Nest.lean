import CriticalFK.S41DefsCut
import MoT.S13GD
import MoT.S28C1D
import MoT.S28C3B
import MoT.S16C3AD

/-! P432, part 1 (geometry): a chart `Φ` of the half-plane onto a component of the half-plane without the beginning of the chord `c`, and a chord `W`
which `Φ` carries to the rest of `c`. The pieces of `W` go to the pieces of `c`. No measures. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {W c : Curve} {s : Side} {p q : Piece}

theorem real_closed (t : ℝ) : realPt t ∈ closure half := Lib.N7_3Fin.realPt_mem t
theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Lib.N7_3Fin.realPt_inj h
theorem pole_closed : pole ∈ closure half := Lib.N17_2Chart.pole_mem
theorem real_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _
theorem real_zero : realPt 0 = pt 0 := by simp [realPt]
theorem real_not_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, e⟩
  have : z = (x : ℂ) := OnePoint.coe_injective e
  rw [this] at hz
  exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℝ) : ℂ).im from hz))

theorem tendsto_real_pole : Tendsto (fun t : ℝ => realPt t) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) atTop (cocompact ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact
  rw [← Filter.coclosedCompact_eq_cocompact] at h1
  exact OnePoint.tendsto_coe_infty.comp h1

/-- **Two charts of one domain with two common marks** `F 0 = G m`, `F ∞ = G ∞` differ by `z ↦ α z + m`. -/
theorem chart_marks {F G : SphereMap} {U : Region} {x₁ y₁ x₂ y₂ : Sph} {m : ℝ} (hF : ChordChart F U x₁ y₁) (hG : ChordChart G U x₂ y₂)
    (hU : pole ∉ U) (hi : InjOn G (closure half)) (h0 : F (pt 0) = G (realPt m)) (h1 : F pole = G pole) :
    ∃ α : ℝ, 0 < α ∧ (∀ z ∈ H, F (pt z) = G (pt (α * z + m))) ∧ ∀ t : ℝ, F (realPt t) = G (realPt (α * t + m)) := by
  obtain ⟨a, b, c, d, hdet, h2, h3⟩ := exists_mobius hF hG hU
  have hc : c = 0 := by
    by_contra hc
    have l1 : Tendsto (fun t : ℝ => F (realPt t)) atTop (𝓝 (F pole)) :=
      (hF.1.2 _ pole_closed).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_real_pole, Eventually.of_forall real_closed⟩)
    have l2 : Tendsto (fun t : ℝ => (a + b * t⁻¹) / (c + d * t⁻¹)) atTop (𝓝 (a / c)) := by
      have k := tendsto_inv_atTop_zero (𝕜 := ℝ)
      have := ((k.const_mul b).const_add a).div ((k.const_mul d).const_add c) (by simpa using hc)
      simp only [mul_zero, add_zero] at this
      exact this
    have l3 : Tendsto (fun t : ℝ => G (realPt ((a + b * t⁻¹) / (c + d * t⁻¹)))) atTop (𝓝 (G (realPt (a / c)))) := by
      refine (hG.1.2 _ (real_closed _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => real_closed _⟩)
      exact ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto _).comp l2
    have l4 : F pole = G (realPt (a / c)) := by
      refine tendsto_nhds_unique (l1.congr' ?_) l3
      have hne : ∀ᶠ t : ℝ in atTop, c * t + d ≠ 0 := by
        filter_upwards [eventually_gt_atTop (-d / c)] with t ht h
        exact ht.ne' (by field_simp; linarith)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hne] with t ht hn
      rw [h3 t hn]
      congr 2
      have h4 : a * t + b = t * (a + b * t⁻¹) := by field_simp
      have h5 : c * t + d = t * (c + d * t⁻¹) := by field_simp
      rw [h4, h5, mul_div_mul_left _ _ ht.ne']
    exact real_ne_pole _ (hi pole_closed (real_closed _) (h1.symm.trans l4)).symm
  subst hc
  have hd : d ≠ 0 := by rintro rfl; simp at hdet
  have hb : b / d = m := by
    have h4 := h3 0 (by simpa using hd)
    rw [real_zero, h0] at h4
    have := real_inj (hi (real_closed _) (real_closed _) h4)
    simpa using this.symm
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  refine ⟨a / d, ?_, fun z hz => ?_, fun t => ?_⟩
  · have : a / d = a * d / d ^ 2 := by field_simp
    rw [this]; exact div_pos (by linarith) (by positivity)
  · rw [h2 z hz, ← hb]; congr 2; push_cast; rw [zero_mul, zero_add, add_div]; ring
  · rw [h3 t (by simpa using hd), ← hb]; congr 2; rw [zero_mul, zero_add, add_div]; ring

/-- The chart of a piece is injective, banks included. -/
theorem piece_inj (hc : Good W) (hp : Pc W s p) : InjOn p.F (closure half) := by
  obtain ⟨q, hq, -, hU, -⟩ := piece_pocket_times hc hp
  refine S28C1.chart_inj (hp.2 .left).1.1 (hU ▸ hq.2.2.2.2.1) ?_
  obtain ⟨z, -, e⟩ := hp.1
  rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem piece_sub (hp : Pc W s p) : p.U ⊆ half \ W.trace := by
  have h := hp.1
  rw [half_walls] at h
  obtain ⟨z, -, e⟩ := h
  rw [e]; exact connectedComponentIn_subset _ _

theorem piece_comp (hp : Pc W s p) : IsComp (half \ W.trace) p.U := by
  have h := hp.1
  rwa [half_walls] at h

end CriticalFK.P432
