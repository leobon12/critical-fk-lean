import CriticalFK.P99Affine
import CriticalFK.P91Boundary
import CriticalFK.P91Net
import MoT.S24N9BA

/-! P99: deterministic convergence of the integrals of a field over one mark and over three marks, when the fields
converge on tests and the normalized lengths converge weakly on the circle. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.For MoT.S33P1
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace CriticalFK.P99

/-- The field in the chart in which the boundary point `x ≠ 0` is `1` or `-1`. -/
def mkr (γ : ℝ) (h : HField) (x : ℝ) : HField := chg γ hWin (affChart (Real.exp (Real.log |x|)) 0) h

/-- The coordinate of the point `x` after the marks are moved to `a` and `b`. -/
def third (a b x : ℝ) : ℝ := (b - x)⁻¹ - (b - a)⁻¹

def val (c : ℝ → ℝ) (φ : HTest) (γ : ℝ) (h : HField) (x : ℝ) : ℝ := if x = 0 then 0 else c (mkr γ h x φ)

theorem measurable_mkr (γ : ℝ) : Measurable fun q : HField × ℝ => mkr γ q.1 q.2 := by
  refine S05M6.measurable_chg_family γ (F := fun x : ℝ => affChart (Real.exp (Real.log |x|)) 0) (fun x => conf_exp_aff _ _) fun z _ => ?_
  unfold affChart
  have h : Measurable fun x : ℝ => Real.exp (Real.log |x|) :=
    Real.measurable_exp.comp (Real.measurable_log.comp measurable_id.abs)
  exact ((Complex.measurable_ofReal.comp h).mul_const z).add_const _

theorem measurable_val {c : ℝ → ℝ} (hc : Continuous c) (φ : HTest) (γ : ℝ) :
    Measurable fun q : HField × ℝ => val c φ γ q.1 q.2 := by
  unfold val
  refine Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const (hc.measurable.comp ?_)
  exact (LQGMetric.measurable_distOn_apply φ).comp (measurable_mkr γ)

theorem measurable_third : Measurable fun q : ℝ × ℝ × ℝ => third q.2.1 q.1 q.2.2 := by unfold third; fun_prop

/-- The function of three marks, in the order `(b, a, x)`. -/
def val3 (c : ℝ → ℝ) (φ : HTest) (γ : ℝ) (h : HField) (q : ℝ × ℝ × ℝ) : ℝ :=
  val c φ γ (S24N9B.mv γ h q.2.1 q.1) (third q.2.1 q.1 q.2.2)

theorem measurable_val3 {c : ℝ → ℝ} (hc : Continuous c) (φ : HTest) (γ : ℝ) :
    Measurable fun p : HField × (ℝ × ℝ × ℝ) => val3 c φ γ p.1 p.2 := by
  refine (measurable_val hc φ γ).comp (Measurable.prodMk ?_ (measurable_third.comp measurable_snd))
  exact (S24N9B.measurable_mv γ).comp (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst))

/-! ## Convergence of the fields -/

theorem conv_mkr {γ x : ℕ → ℝ} {γ₀ x₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0) (hx : Tendsto x atTop (𝓝 x₀)) (hx0 : x₀ ≠ 0)
    {h : ℕ → HField} {h₀ : HField} (H : Conv h h₀) : Conv (fun n => mkr (γ n) (h n) (x n)) (mkr γ₀ h₀ x₀) :=
  conv_aff hγ h0 (hx.abs.log (abs_pos.2 hx0).ne') tendsto_const_nhds H

theorem mv_eq (γ : ℝ) (h : HField) (a b : ℝ) : S24N9B.mv γ h a b =
    chg γ hWin (affChart (Real.exp 0) (b - a)⁻¹) (chg γ hWin (markChart 0 0) (chg γ hWin (affChart (Real.exp 0) b) h)) := by
  rw [chg_comp γ (conf_exp_aff 0 b) (conf_mark 0 0), chg_comp γ ((conf_exp_aff 0 b).comp (conf_mark 0 0)) (conf_exp_aff 0 _)]
  unfold S24N9B.mv
  congr 1
  funext z
  simp [markChart, affChart]
  ring

theorem conv_mv {γ a b : ℕ → ℝ} {γ₀ a₀ b₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0) (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hab : a₀ ≠ b₀) {h : ℕ → HField} {h₀ : HField} (H : Conv h h₀) :
    Conv (fun n => S24N9B.mv (γ n) (h n) (a n) (b n)) (S24N9B.mv γ₀ h₀ a₀ b₀) := by
  simp only [mv_eq]
  exact conv_aff hγ h0 tendsto_const_nhds ((hb.sub ha).inv₀ (sub_ne_zero.2 (Ne.symm hab)))
    (conv_chg (conf_mark 0 0) hγ h0 (conv_aff hγ h0 tendsto_const_nhds hb H))

theorem third_ne {a b x : ℝ} (h : a ≠ x) : third a b x ≠ 0 := fun h' => h (by
  have := inv_injective (sub_eq_zero.1 h')
  linarith)

theorem conv_seq {h : ℕ → HField} {h₀ : HField} (H : Conv h h₀) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) : Conv (fun k => h (n k)) h₀ :=
  fun φ => (H φ).comp hn

theorem val_tendsto {c : ℝ → ℝ} (hc : Continuous c) (φ : HTest) {γ x : ℕ → ℝ} {γ₀ x₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0)
    (hx : Tendsto x atTop (𝓝 x₀)) (hx0 : x₀ ≠ 0) {h : ℕ → HField} {h₀ : HField} (H : Conv h h₀) :
    Tendsto (fun n => val c φ (γ n) (h n) (x n)) atTop (𝓝 (val c φ γ₀ h₀ x₀)) := by
  have e : val c φ γ₀ h₀ x₀ = c (mkr γ₀ h₀ x₀ φ) := ite_eq_right hx0
  rw [e]
  refine ((hc.tendsto _).comp (conv_mkr hγ h0 hx hx0 H φ)).congr' ?_
  filter_upwards [hx.eventually_ne hx0] with n hn
  exact (ite_eq_right hn).symm

/-! ## The integrals -/

section Int
variable {γ : ℕ → ℝ} {γ₀ : ℝ} {h : ℕ → HField} {h₀ : HField} {N : ℕ → Measure ℝ} {N₀ : Measure ℝ} {c : ℝ → ℝ} {M : ℝ}

theorem val_bound (hM : ∀ x, |c x| ≤ M) (φ : HTest) (g : ℝ) (k : HField) (x : ℝ) : |val c φ g k x| ≤ M := by
  unfold val
  split_ifs
  · rw [abs_zero]; exact (abs_nonneg _).trans (hM 0)
  · exact hM _

theorem one_limit [∀ n, IsProbabilityMeasure (N n)] [IsProbabilityMeasure N₀] (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0) (H : Conv h h₀)
    (hN : ∀ n, N n {0} = 0) (hN0 : N₀ {0} = 0)
    (hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂N n) atTop (𝓝 (∫ x, f x ∂N₀))) (hc : Continuous c) (hM : ∀ x, |c x| ≤ M) (φ : HTest) :
    Tendsto (fun n => ∫ x, val c φ (γ n) (h n) x ∂N n) atTop (𝓝 (∫ x, val c φ γ₀ h₀ x ∂N₀)) := by
  refine P91.weak_ext (S := {0}ᶜ) (M := M) P91.Net.of_secondCountable (Eventually.of_forall fun n => measure_eq_zero_iff_ae_notMem.1 (hN n))
    (measure_eq_zero_iff_ae_notMem.1 hN0) hw (fun n => (measurable_val hc φ _).comp measurable_prodMk_left)
    ((measurable_val hc φ _).comp measurable_prodMk_left) (fun n x => val_bound hM φ _ _ x) (fun x => val_bound hM φ _ _ x) fun x hx => ?_
  refine tendsto_of_seq_tendsto fun p hp => ?_
  have hp1 : Tendsto (fun k => (p k).1) atTop (𝓝 x) := (tendsto_fst.comp hp).mono_right nhdsWithin_le_nhds
  have hp2 : Tendsto (fun k => (p k).2) atTop atTop := tendsto_snd.comp hp
  exact val_tendsto hc φ (hγ.comp hp2) h0 hp1 hx (conv_seq H hp2)

theorem distinct {N : Measure ℝ} [IsProbabilityMeasure N] (hN : ∀ x, N {x} = 0) :
    ∀ᵐ q ∂N.prod (N.prod N), q.2.1 ≠ q.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 := by
  have h1 : ∀ᵐ p ∂N.prod N, p.1 ≠ p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 (ae_of_all _ fun x => ?_)
    exact (measure_eq_zero_iff_ae_notMem.1 (hN x)).mono fun y hy h => hy h.symm
  have h2 : ∀ᵐ q ∂N.prod (N.prod N), q.2.1 ≠ q.1 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd.fst measurable_fst).compl).2 (ae_of_all _ fun x => ?_)
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_const).compl).2 ?_
    exact (measure_eq_zero_iff_ae_notMem.1 (hN x)).mono fun y hy => ae_of_all _ fun _ => hy
  have h3 : ∀ᵐ q ∂N.prod (N.prod N), q.1 ≠ q.2.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd.snd).compl).2 (ae_of_all _ fun x => ?_)
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_const measurable_snd).compl).2 (ae_of_all _ fun _ => ?_)
    exact (measure_eq_zero_iff_ae_notMem.1 (hN x)).mono fun y hy h => hy h.symm
  exact h2.and ((Measure.quasiMeasurePreserving_snd.ae h1).and h3)

theorem three_weak [∀ n, IsProbabilityMeasure (N n)] [IsProbabilityMeasure N₀]
    (hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂N n) atTop (𝓝 (∫ x, f x ∂N₀))) (f : ℝ × ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(N n).prod ((N n).prod (N n))) atTop (𝓝 (∫ x, f x ∂N₀.prod (N₀.prod N₀))) := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨N n, inferInstance⟩
  let P₀ : ProbabilityMeasure ℝ := ⟨N₀, inferInstance⟩
  have h1 : Tendsto P atTop (𝓝 P₀) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hw
  have h2 : Tendsto (fun n => (P n).prod (P n)) atTop (𝓝 (P₀.prod P₀)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (P₀, P₀)).comp (h1.prodMk_nhds h1)
  have h3 : Tendsto (fun n => (P n).prod ((P n).prod (P n))) atTop (𝓝 (P₀.prod (P₀.prod P₀))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (P₀, P₀.prod P₀)).comp (h1.prodMk_nhds h2)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3 f

theorem three_limit [∀ n, IsProbabilityMeasure (N n)] [IsProbabilityMeasure N₀] (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0) (H : Conv h h₀)
    (hN : ∀ n x, N n {x} = 0) (hN0 : ∀ x, N₀ {x} = 0)
    (hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂N n) atTop (𝓝 (∫ x, f x ∂N₀))) (hc : Continuous c) (hM : ∀ x, |c x| ≤ M) (φ : HTest) :
    Tendsto (fun n => ∫ q, val3 c φ (γ n) (h n) q ∂(N n).prod ((N n).prod (N n))) atTop
      (𝓝 (∫ q, val3 c φ γ₀ h₀ q ∂N₀.prod (N₀.prod N₀))) := by
  refine P91.weak_ext (S := {q : ℝ × ℝ × ℝ | q.2.1 ≠ q.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2}) (M := M) P91.Net.of_secondCountable
    (Eventually.of_forall fun n => distinct (hN n)) (distinct hN0) (three_weak hw)
    (fun n => (measurable_val3 hc φ _).comp measurable_prodMk_left)
    ((measurable_val3 hc φ _).comp measurable_prodMk_left) (fun n x => val_bound hM φ _ _ _) (fun x => val_bound hM φ _ _ _) fun q hq => ?_
  refine tendsto_of_seq_tendsto fun p hp => ?_
  have hp1 : Tendsto (fun k => (p k).1) atTop (𝓝 q) := (tendsto_fst.comp hp).mono_right nhdsWithin_le_nhds
  have hp2 : Tendsto (fun k => (p k).2) atTop atTop := tendsto_snd.comp hp
  have hb : Tendsto (fun k => (p k).1.1) atTop (𝓝 q.1) := (continuous_fst.tendsto _).comp hp1
  have ha : Tendsto (fun k => (p k).1.2.1) atTop (𝓝 q.2.1) := (continuous_snd.fst.tendsto _).comp hp1
  have hx : Tendsto (fun k => (p k).1.2.2) atTop (𝓝 q.2.2) := (continuous_snd.snd.tendsto _).comp hp1
  have key := conv_mv (hγ.comp hp2) h0 ha hb hq.1 (conv_seq H hp2)
  refine val_tendsto hc φ (hγ.comp hp2) h0 ?_ (third_ne hq.2.1) key
  exact ((hb.sub hx).inv₀ (sub_ne_zero.2 hq.2.2)).sub ((hb.sub ha).inv₀ (sub_ne_zero.2 (Ne.symm hq.1)))

end Int

end CriticalFK.P99
