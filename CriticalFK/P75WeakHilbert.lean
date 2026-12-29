import CriticalFK.P75PVSymmetry

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75

lemma fullTruncatedHilbert_pair_integrable {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t => g t*fullTruncatedHilbert f t ε) := by
  have h := (truncated_bilinear_integrable hf hg hε).integral_prod_left
  apply h.congr
  exact ae_of_all _ fun t => by
    dsimp only
    rw [fullTruncatedHilbert, ← integral_const_mul]
    congr 1
    funext x
    ring

/-- An integrable symmetrized kernel permits passing a uniformly bounded
principal value through the outer integral. -/
theorem weakHilbert {f g H : ℝ → ℝ} {C : ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hb : ∀ t ε, g t ≠ 0 → 0 < ε → |fullTruncatedHilbert f t ε| ≤ C)
    (hl : ∀ᵐ t, g t ≠ 0 → Tendsto (fullTruncatedHilbert f t) (𝓝[>] 0) (𝓝 (H t)))
    (hi : Integrable (fun p : ℝ × ℝ => (g p.1*f p.2-f p.1*g p.2)/(p.2-p.1))
      (volume.prod volume)) :
    2*(∫ t : ℝ, g t*H t) =
      ∫ p : ℝ × ℝ, (g p.1*f p.2-f p.1*g p.2)/(p.2-p.1) ∂volume.prod volume := by
  have hleft : Tendsto (fun ε => ∫ t : ℝ, g t*fullTruncatedHilbert f t ε)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, g t*H t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖*C)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (fullTruncatedHilbert_pair_integrable hf hg hε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ae_of_all _ fun t => by
        by_cases ht : g t = 0
        · simp [ht]
        · rw [norm_mul, Real.norm_eq_abs (fullTruncatedHilbert f t ε)]
          exact mul_le_mul_of_nonneg_left (hb t ε ht hε) (norm_nonneg _)
    · exact hg.norm.mul_const C
    · filter_upwards [hl] with t ht
      by_cases hg0 : g t = 0
      · simpa [hg0] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0))
      · exact (ht hg0).const_mul (g t)
  let Q := fun p : ℝ × ℝ => (g p.1*f p.2-f p.1*g p.2)/(p.2-p.1)
  have he (ε : ℝ) (p : ℝ × ℝ) :
      cutReciprocal ε (p.2-p.1)*(g p.1*f p.2-f p.1*g p.2) =
        if ε ≤ |p.2-p.1| then Q p else 0 := by
    simp only [cutReciprocal]
    split_ifs <;> simp [Q,div_eq_mul_inv,mul_comm]
  have hright : Tendsto (fun ε => ∫ p : ℝ × ℝ,
      cutReciprocal ε (p.2-p.1)*(g p.1*f p.2-f p.1*g p.2) ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 (∫ p, Q p ∂volume.prod volume)) := by
    simp_rw [he]
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖Q p‖)
    · exact Eventually.of_forall fun ε => hi.aestronglyMeasurable.indicator
        (s := {p : ℝ × ℝ | ε ≤ |p.2-p.1|}) (by measurability)
    · exact Eventually.of_forall fun ε => ae_of_all _ fun p => by split_ifs <;> simp
    · exact hi.norm
    · exact ae_of_all _ fun p => by
        by_cases hp : p.2 = p.1
        · simp [Q,hp]
        · apply tendsto_const_nhds.congr'
          filter_upwards [(eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr hp))).filter_mono
            nhdsWithin_le_nhds] with ε hε
          simp [hε.le]
  have heq : (fun ε => 2*(∫ t : ℝ, g t*fullTruncatedHilbert f t ε)) =ᶠ[𝓝[>] 0]
      (fun ε => ∫ p : ℝ × ℝ,
        cutReciprocal ε (p.2-p.1)*(g p.1*f p.2-f p.1*g p.2) ∂volume.prod volume) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fullTruncatedHilbert_symmetrized hf hg hε
  exact tendsto_nhds_unique ((hleft.const_mul 2).congr' heq) hright

end CriticalFK.P75
