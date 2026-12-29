import CriticalFK.P31CompoundWindows
import CriticalFK.P31PoissonFinite

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def CompoundGood (f : ℝ → ℝ) (ν : Measure JumpSpace) : Prop :=
  ∀ t : ℝ≥0, (∫⁻ z in Ioc 0 t ×ˢ univ, ENNReal.ofReal (f z.2) ∂ν) ≠ ⊤ ∧
    (∫⁻ z in Ioc 0 t ×ˢ univ, ENNReal.ofReal (-f z.2) ∂ν) ≠ ⊤

lemma compound_good {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    {f : ℝ → ℝ} (hf : Measurable f) : ∀ᵐ ω ∂P, CompoundGood f (N ω) := by
  have hfin : ∀ k : ℕ, (MoT.Lev.leb.prod μ) (Ioc 0 (k : ℝ≥0) ×ˢ univ) ≠ ⊤ := by
    intro k
    rw [Measure.prod_prod, MoT.Pf.S27_F1.leb_Ioc]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have h : ∀ᵐ ω ∂P, ∀ k : ℕ,
      (∫⁻ z in Ioc 0 (k : ℝ≥0) ×ˢ univ, ENNReal.ofReal (f z.2) ∂N ω) ≠ ⊤ ∧
      (∫⁻ z in Ioc 0 (k : ℝ≥0) ×ˢ univ, ENNReal.ofReal (-f z.2) ∂N ω) ≠ ⊤ := by
    rw [ae_all_iff]
    intro k
    exact (poisson_finite_sum hN (measurableSet_Ioc.prod .univ) (hfin k)
      (hf.comp measurable_snd).ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)).and
      (poisson_finite_sum hN (measurableSet_Ioc.prod .univ) (hfin k)
        (hf.comp measurable_snd).neg.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top))
  filter_upwards [h] with ω hω t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  have hm : (N ω).restrict (Ioc 0 t ×ˢ univ) ≤
      (N ω).restrict (Ioc 0 (k : ℝ≥0) ×ˢ univ) :=
    Measure.restrict_mono (prod_mono (Ioc_subset_Ioc_right hk) subset_rfl) le_rfl
  exact ⟨ne_top_of_le_ne_top (hω k).1 (lintegral_mono' hm le_rfl),
    ne_top_of_le_ne_top (hω k).2 (lintegral_mono' hm le_rfl)⟩

lemma cadlag_cdf {ν : Measure ℝ≥0} (hfin : ∀ t, ν (Iic t) ≠ ⊤) :
    IsCadlag (fun t => (ν (Iic t)).toReal) := by
  have hmono : Monotone fun t => (ν (Iic t)).toReal := fun a b hab =>
    ENNReal.toReal_mono (hfin b) (measure_mono (Iic_subset_Iic.2 hab))
  refine ⟨fun a => ?_, fun a => ⟨_, hmono.tendsto_leftLim a⟩⟩
  have h := tendsto_measure_biInter_gt (μ := ν) (s := fun r : ℝ≥0 => Iic r) (a := a)
    (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ hij => Iic_subset_Iic.2 hij)
    ⟨a + 1, lt_add_one a, hfin _⟩
  have h1 : ⋂ r > a, Iic r = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun hx => le_of_forall_gt_imp_ge_of_dense hx, fun hx r hr => hx.trans hr.le⟩
  rw [h1] at h
  exact (ENNReal.tendsto_toReal (hfin a)).comp h

lemma cadlag_weighted_window {ν : Measure JumpSpace} {f : ℝ → ℝ≥0∞}
    (hfin : ∀ t, (∫⁻ z in Ioc 0 t ×ˢ univ, f z.2 ∂ν) ≠ ⊤) :
    IsCadlag (fun t => (∫⁻ z in Ioc 0 t ×ˢ univ, f z.2 ∂ν).toReal) := by
  let η : Measure ℝ≥0 :=
    ((ν.restrict (Ioi 0 ×ˢ univ)).withDensity (fun z => f z.2)).map Prod.fst
  have he : ∀ t, η (Iic t) = ∫⁻ z in Ioc 0 t ×ˢ univ, f z.2 ∂ν := by
    intro t
    rw [Measure.map_apply measurable_fst measurableSet_Iic,
      withDensity_apply _ (measurable_fst measurableSet_Iic),
      Measure.restrict_restrict (measurable_fst measurableSet_Iic)]
    congr 2
    ext z
    simp [and_comm]
  simpa only [he] using cadlag_cdf (ν := η) (fun t => (he t).symm ▸ hfin t)

lemma cadlag_compound {ν : Measure JumpSpace} {f : ℝ → ℝ}
    (hgood : CompoundGood f ν) (μ : Measure ℝ) : IsCadlag (compound μ f ν) := by
  have hp := cadlag_weighted_window (ν := ν) (f := fun x => ENNReal.ofReal (f x))
    (fun t => (hgood t).1)
  have hn := cadlag_weighted_window (ν := ν) (f := fun x => ENNReal.ofReal (-f x))
    (fun t => (hgood t).2)
  have hl : Continuous fun t : ℝ≥0 => (t : ℝ) * ∫ x, f x ∂μ := by fun_prop
  exact (hp.sub hn).sub hl.isCadlag

lemma windowSum_add {ν : Measure JumpSpace} {f : ℝ → ℝ}
    (hgood : CompoundGood f ν) {s t : ℝ≥0} (hst : s ≤ t) :
    windowSum f ν 0 s + windowSum f ν s t = windowSum f ν 0 t := by
  have hsplit : ∀ g : JumpSpace → ℝ≥0∞,
      (∫⁻ z in Ioc 0 t ×ˢ univ, g z ∂ν) =
        (∫⁻ z in Ioc 0 s ×ˢ univ, g z ∂ν) + ∫⁻ z in Ioc s t ×ˢ univ, g z ∂ν := by
    intro g
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hst, union_prod,
      lintegral_union (measurableSet_Ioc.prod .univ)]
    exact Disjoint.set_prod_left (disjoint_left.mpr (fun x hx hy => (not_lt_of_ge hx.2) hy.1)) _ _
  have hp := (hgood t).1
  have hn := (hgood t).2
  rw [hsplit, ENNReal.add_ne_top] at hp hn
  unfold windowSum poissonSum
  rw [hsplit (fun z => ENNReal.ofReal (f z.2)),
    hsplit (fun z => ENNReal.ofReal (-f z.2)),
    ENNReal.toReal_add hp.1 hp.2, ENNReal.toReal_add hn.1 hn.2]
  ring

lemma compound_grid_sum {ν : Measure JumpSpace} {f : ℝ → ℝ}
    (hgood : CompoundGood f ν) (μ : Measure ℝ) (h : ℝ≥0) (k : ℕ) :
    compound μ f ν (k * h) = ∑ j ∈ Finset.range k,
      (windowSum f ν ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h) - h * ∫ x, f x ∂μ) := by
  induction k with
  | zero => simp [compound, windowSum, poissonSum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hle : (k : ℝ≥0) * h ≤ (k + 1 : ℕ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.le_succ) zero_le
    unfold compound
    rw [← windowSum_add hgood hle]
    push_cast
    ring

end CriticalFK.P31
