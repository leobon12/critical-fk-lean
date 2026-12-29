import CriticalFK.P156Moment

/-! The compensation formula for test functions, under the killed transform. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {P : Measure CadlagPath} {Q : Measure LifetimePath} {z : ℝ × ℝ} {a : Side} {ε C : ℝ}
  {F G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}

lemma coordinate_le_dist (a : Side) (x y : ℝ × ℝ) : |coordinate a (y - x)| ≤ dist x y := by
  rw [dist_comm, dist_eq_norm, Prod.norm_def]
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Sum over the jumps up to `T`. -/
def js (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (T : ℝ≥0) (w : CadlagPath) (h : 0 < ε) : ℝ :=
  ∑ s ∈ (bigTimes_finite w T (half_pos h)).toFinset, F (Function.leftLim w.val s, w.val s)

lemma Test.gs_tendsto (h : Test a ε C F G) {T : ℝ≥0} (hT : 0 < T) (w : CadlagPath) :
    Tendsto (fun n => gs F (mesh T n) (n + 1) w.val) atTop (𝓝 (ENNReal.ofReal (js F T w h.pos))) := by
  have := jump_sum hT w h.cF h.pos fun x y hxy => by
    rw [h.eq, h.near _ _ ((coordinate_le_dist a x y).trans_lt hxy), zero_mul]
  refine ((ENNReal.continuous_ofReal.tendsto _).comp this).congr fun n => ?_
  simp only [Function.comp_apply, gs]
  exact ENNReal.ofReal_sum_of_nonneg fun k _ => (h.F0 _ _).1

lemma Test.measurable_js (h : Test a ε C F G) {T : ℝ≥0} (hT : 0 < T) :
    Measurable fun v : LifetimePath => ENNReal.ofReal (js F T v.2 h.pos) :=
  measurable_of_tendsto_metrizable (fun n => (h.measurable_gs (mesh T n) (n + 1)).comp
    (measurable_subtype_coe.comp measurable_snd)) (tendsto_pi_nhds.2 fun v => h.gs_tendsto hT v.2)

lemma min_sq (x : ℝ≥0∞) (m : ℕ) : x ≤ min x (m + 1 : ℕ) + x ^ 2 / (m + 1 : ℕ) := by
  rcases le_total x (m + 1 : ℕ) with h | h
  · rw [min_eq_left h]; exact le_self_add
  · refine le_trans ?_ le_add_self
    rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), sq]
    gcongr

/-- **Compensation formula** for test functions. -/
theorem comp_test (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (h : Test a ε C F G) {T : ℝ≥0} (hT : 0 < T) :
    ∫⁻ v, ENNReal.ofReal (js F T v.2 h.pos) ∂Q =
      ENNReal.ofReal ((z.1 + z.2) ^ 2) * occ P z T (KG a G) := by
  have := hP.1
  have := hQ.1
  have mv : Measurable fun v : LifetimePath => v.2.val := measurable_subtype_coe.comp measurable_snd
  have mg : ∀ n, Measurable fun v : LifetimePath => gs F (mesh T n) (n + 1) v.2.val := fun n =>
    (h.measurable_gs _ _).comp mv
  -- the means converge
  have hm : Tendsto (fun n => ∫⁻ v, gs F (mesh T n) (n + 1) v.2.val ∂Q) atTop
      (𝓝 (ENNReal.ofReal ((z.1 + z.2) ^ 2) * occ P z T (KG a G))) := by
    refine (ENNReal.Tendsto.const_mul (riemann_right hP hz h hT)
      (.inr ENNReal.ofReal_ne_top)).congr fun n => ?_
    unfold gs
    have mk : ∀ k : ℕ, Measurable fun v : LifetimePath =>
        ENNReal.ofReal (F (v.2.val (k * mesh T n), v.2.val ((k + 1 : ℕ) * mesh T n))) := fun k =>
      (h.cF.measurable.comp (((measurable_pi_apply _).comp mv).prodMk
        ((measurable_pi_apply _).comp mv))).ennreal_ofReal
    rw [lintegral_finsetSum _ fun k _ => mk k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := corner_step hP hz hQ h (s := k * mesh T n) (t := (k + 1 : ℕ) * mesh T n)
      (mul_le_mul_left (Nat.cast_le.2 k.le_succ) _) (R := fun _ => 1) measurable_const
    simp only [one_mul] at this
    exact this.symm
  refine le_antisymm ?_ ?_
  · calc _ = ∫⁻ v, liminf (fun n => gs F (mesh T n) (n + 1) v.2.val) atTop ∂Q :=
          lintegral_congr fun v => (h.gs_tendsto hT v.2).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ v, gs F (mesh T n) (n + 1) v.2.val ∂Q) atTop := lintegral_liminf_le mg
      _ = _ := hm.liminf_eq
  · obtain ⟨D, hD, hDn⟩ := second_moment hP hz hQ h hT
    have hM : ∀ m : ℕ, ENNReal.ofReal ((z.1 + z.2) ^ 2) * occ P z T (KG a G) ≤
        (∫⁻ v, ENNReal.ofReal (js F T v.2 h.pos) ∂Q) + D / (m + 1 : ℕ) := by
      intro m
      have h1 : Tendsto (fun n => ∫⁻ v, min (gs F (mesh T n) (n + 1) v.2.val) (m + 1 : ℕ) ∂Q) atTop
          (𝓝 (∫⁻ v, min (ENNReal.ofReal (js F T v.2 h.pos)) (m + 1 : ℕ) ∂Q)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun _ => ((m + 1 : ℕ) : ℝ≥0∞))
          (fun n => (mg n).min measurable_const) (fun n => .of_forall fun v => min_le_right _ _)
          (by simp) (.of_forall fun v => ?_)
        exact (h.gs_tendsto hT v.2).min tendsto_const_nhds
      have h2 := le_of_tendsto_of_tendsto' hm (h1.add_const (D / (m + 1 : ℕ))) fun n => by
        calc _ ≤ ∫⁻ v, (min (gs F (mesh T n) (n + 1) v.2.val) (m + 1 : ℕ) +
              gs F (mesh T n) (n + 1) v.2.val ^ 2 / (m + 1 : ℕ)) ∂Q :=
              lintegral_mono fun v => min_sq _ m
          _ = (∫⁻ v, min (gs F (mesh T n) (n + 1) v.2.val) (m + 1 : ℕ) ∂Q) +
              (∫⁻ v, gs F (mesh T n) (n + 1) v.2.val ^ 2 ∂Q) / (m + 1 : ℕ) := by
              rw [lintegral_add_left ((mg n).min measurable_const)]
              simp only [div_eq_mul_inv]
              rw [lintegral_mul_const' _ _ (by simp)]
          _ ≤ _ := by gcongr; exact hDn n
      refine h2.trans ?_
      gcongr
      exact min_le_left _ _
    have h3 : Tendsto (fun m : ℕ => (∫⁻ v, ENNReal.ofReal (js F T v.2 h.pos) ∂Q) + D / (m + 1 : ℕ))
        atTop (𝓝 ((∫⁻ v, ENNReal.ofReal (js F T v.2 h.pos) ∂Q) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have := (ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr hD) :
        Tendsto (fun m : ℕ => D / (m : ℝ≥0∞)) atTop (𝓝 (D / ⊤)))
      rw [ENNReal.div_top] at this
      exact this.comp (tendsto_add_atTop_nat 1)
    rw [add_zero] at h3
    exact ge_of_tendsto' h3 hM

end CriticalFK.P156
