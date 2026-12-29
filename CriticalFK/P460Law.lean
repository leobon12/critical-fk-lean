import CriticalFK.P460Pair
import IGBlueprint.Lib.N15_6

/-! P460: the first line of the tree and the field of the tree have the law of the field and its zero level line. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib IGBlueprint.Lib.N4_7
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 CriticalFK.P25.Tr

/-- The two values `-2λ`, `2λ`. -/
def p0 : Pm := ⟨2 * lm4, 2 * lm4, by have := lm4_pos; positivity, by have := lm4_pos; positivity, by
  have := lm4_pos; linarith⟩

/-- The tree, the nodes which are not final, the region of the final cells and the values there. -/
abbrev TT : Tr := T0 p0
abbrev NN : Set Nd := Typed.Nf p0 (ty0 p0)
abbrev RR (ω : Om) : Set ℂ := TT.rg NN ω
abbrev FF (ω : Om) : ℂ → ℝ := TT.vf NN ω

theorem tt_ok : TT.Ok (max p0.a p0.b) := T0_ok p0
instance tt_prob : IsProbabilityMeasure TT.P := tt_ok.prob
theorem tt_rgn : Rgn TT.P (2 * lm4) (2 * lm4) RR FF := T0_rgn p0

theorem root_not_leaf : ¬ p0.Leaf (⟨.P, 0⟩ : Ty) := by
  have := lm4_pos
  rintro ⟨-, h | h⟩
  · have h' : (0 : ℝ) = -(2 * lm4) := h
    linarith
  · have h' : (0 : ℝ) = 2 * lm4 := h
    linarith

theorem ht0 : p0.ht 0 = 0 := by
  have := lm4_pos
  show max (lm4 - 2 * lm4) (min 0 (2 * lm4 - lm4)) = 0
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem root_S : TT.S [] = std (0, 0) 0 1 := by
  show p0.St ⟨.P, 0⟩ = _
  unfold Pm.St
  rw [ite_eq_right root_not_leaf]
  show std (0, 0) (p0.ht 0) 1 = _
  rw [ht0]

theorem wl0 : wl (0, 0) 0 1 = -1 := by unfold wl; simp
theorem wr0 : wr (0, 0) 0 1 = -1 := by unfold wr; simp

theorem root_law : (TT.S []).law = ln (-1) (-1) := by
  rw [root_S]; show ln (wl _ _ _) (wr _ _ _) = _
  rw [wl0, wr0]

/-- The law of the tree with the field. -/
structure Fld0 (N : Kernel Om HField) : Prop where
  mar : IsMarkovKernel N
  ch : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω = gc (RR ω) (FF ω) Φ

theorem exists_N : ∃ N : Kernel Om HField, Fld0 N := by
  obtain ⟨B, hB⟩ := tt_rgn.bd
  obtain ⟨N, h1, h2⟩ := exists_kernel (fun ω => ⟨tt_rgn.op ω, tt_rgn.sub ω⟩)
    (fun ω => tt_rgn.mm.comp measurable_prodMk_left) hB tt_rgn.mgc
  exact ⟨N, h1, h2⟩

theorem vl_leaf {ω : Om} {ν : Nd} (h : TT.bd NN ω ν) : TT.vl ν = ((ty0 p0 ν).x, (ty0 p0 ν).x) := by
  have h1 := (not_not.1 h.1.2).2.1
  rw [T0_vl]
  generalize ty0 p0 ν = t at h1
  obtain ⟨k, x⟩ := t
  obtain rfl : k = .P := h1
  rfl

theorem meas_exp (Φ : HTest) : Measurable fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ)) :=
  Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (LQGMetric.measurable_distOn_apply Φ)))

theorem norm_exp1 (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1 := by
  rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le

theorem tree_char {N : Kernel Om HField} (hN : Fld0 N) (Φ : HTest) {g : Curve → ℂ} (hg : Measurable g)
    (hg1 : ∀ c, ‖g c‖ ≤ 1) :
    ∫ q, g (q.1 []) * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂(TT.P ⊗ₘ N) =
      ∫ q, g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂paired 4 (Word.adjacent (-1) (-1)) := by
  have := hN.mar
  have hme : Measurable fun q : Om × HField => g (q.1 []) * Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    (hg.comp ((measurable_pi_apply []).comp measurable_fst)).mul ((meas_exp Φ).comp measurable_snd)
  have hint : Integrable (fun q : Om × HField => g (q.1 []) * Complex.exp (Complex.I * (q.2 Φ : ℂ)))
      (TT.P ⊗ₘ N) :=
    Integrable.of_bound hme.aestronglyMeasurable (1 * 1) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul (hg1 _) (norm_exp1 _) (norm_nonneg _) zero_le_one)
  rw [Measure.integral_compProd hint, line_pair_char (by norm_num) (by norm_num) Φ hg hg1]
  have e1 : ∀ ω, ∫ u, g (ω []) * Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω =
      g (ω []) * Complex.exp (∑' ν, TT.term Φ NN ω ν) := fun ω => by
    rw [integral_const_mul, hN.ch, tt_ok.sum_eq (fun ν hν => by rw [vl_leaf hν]) Φ]
  simp only [e1]
  rw [w_lim Φ tt_ok hg hg1 (show ([] : Nd) ∈ NN from fun h => h.1 rfl) tt_rgn.full]
  have hpr := fun ν => (tt_ok ν).prob
  have e2 := (measurePreserving_eval_infinitePi (fun ν => (TT.S ν).law) ([] : Nd)).map_eq
  set G : Curve → ℂ := fun c => g c * gc ((TT.S []).reg c) ((TT.S []).M c) Φ with hG
  have hGm : AEStronglyMeasurable G (TT.S []).law := hg.aestronglyMeasurable.mul ((tt_ok []).id Φ).1
  have e3 : ∫ ω, g (ω []) * Complex.exp (∑' ν, TT.term Φ {[]} ω ν) ∂TT.P = ∫ ω, G (ω []) ∂TT.P := by
    refine integral_congr_ae ?_
    filter_upwards [w_root Φ tt_ok] with ω hω
    rw [hω]
  rw [e3, ← root_law]
  have e4 : ∫ ω, G (ω []) ∂TT.P = ∫ c, G c ∂(TT.S []).law := by
    conv_rhs => rw [← e2]
    rw [← e2] at hGm
    exact (integral_map (measurable_pi_apply []).aemeasurable hGm).symm
  rw [e4]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  show g c * gc ((TT.S []).reg c) ((TT.S []).M c) Φ = _
  rw [root_S]
  show g c * gc (⋃ i, ⋃ _ : c ∈ oks (wl _ _ _) (wr _ _ _) i, V (kd (wl _ _ _) (wr _ _ _) i c))
    (fun z => 0 + 1 * mn (wl _ _ _) (wr _ _ _) c z) Φ = _
  rw [wl0, wr0]
  simp only [zero_add, one_mul]

/-- A finite law on pairs is determined by the weighted characters. -/
theorem pair_ext {μ ν : Measure (Curve × HField)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (Φ : HTest) (g : Curve → ℂ), Measurable g → (∀ c, ‖g c‖ ≤ 1) →
      ∫ q, g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂μ =
        ∫ q, g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂ν) : μ = ν := by
  refine Measure.ext_prod (fun {A B} hA hB => ?_)
  have key : (μ.restrict (Prod.fst ⁻¹' A)).map Prod.snd = (ν.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
    refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb (V := hWin) fun k => ?_
    set Φ := InteractingSLE.Restart.ratComb hWin k
    have h1 := h Φ (A.indicator fun _ => 1) (measurable_const.indicator hA) fun c => by
      by_cases hc : c ∈ A
      · rw [indicator_of_mem hc]; simp
      · rw [indicator_of_notMem hc]; simp
    have e : ∀ ρ : Measure (Curve × HField), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ))
        ∂(ρ.restrict (Prod.fst ⁻¹' A)).map Prod.snd =
        ∫ q, A.indicator (fun _ => (1 : ℂ)) q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂ρ := fun ρ => by
      rw [integral_map measurable_snd.aemeasurable (meas_exp Φ).aestronglyMeasurable,
        ← integral_indicator (measurable_fst hA)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      by_cases hc : q.1 ∈ A
      · simp only [indicator_of_mem (show q ∈ Prod.fst ⁻¹' A from hc), indicator_of_mem hc, one_mul]
      · simp only [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' A from hc), indicator_of_notMem hc, zero_mul]
    exact (e μ).trans (h1.trans (e ν).symm)
  have h2 := congrArg (fun ρ : Measure HField => ρ B) key
  simp only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)] at h2
  rwa [show Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A = A ×ˢ B from by ext q; simp [and_comm]] at h2

/-- **The first line and the field.** -/
theorem first_law {N : Kernel Om HField} (hN : Fld0 N) :
    (TT.P ⊗ₘ N).map (fun q => (q.1 [], q.2)) = paired 4 (Word.adjacent (-1) (-1)) := by
  have := hN.mar
  have hw := N5_2.ready_of_legal (N7_1.legal_adj (show (-2 : ℝ) < -1 by norm_num) (show (-2 : ℝ) < -1 by norm_num))
  have hP : IsProbabilityMeasure (paired 4 (Word.adjacent (-1) (-1))) := N4_5K.isProb_paired ord4 hw
  have hm : Measurable fun q : Om × HField => (q.1 [], q.2) :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk measurable_snd
  refine pair_ext fun Φ g hg hg1 => ?_
  rw [← tree_char hN Φ hg hg1, integral_map hm.aemeasurable]
  exact ((hg.comp measurable_fst).mul ((meas_exp Φ).comp measurable_snd)).aestronglyMeasurable

end CriticalFK.P460
