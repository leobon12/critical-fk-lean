import CriticalFK.P922Defs
import Mathlib.MeasureTheory.Measure.Continuity

/-! P922: the explicit gauge restrictions increase to the complete law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P922

theorem radius_antitone : Antitone radius := by
  intro m n hmn
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hmn 1)

theorem markedSafe_mono {x : ℂ} {m n : ℕ} (hmn : m ≤ n)
    {g : I01.AffineGauge} (hg : markedSafe x m g) : markedSafe x n g :=
  ⟨⟨hg.1.1, lt_of_le_of_lt (radius_antitone hmn) hg.1.2⟩,
    lt_of_le_of_lt (radius_antitone hmn) hg.2⟩

theorem measurableSet_markedSafe (x : ℂ) (n : ℕ) :
    MeasurableSet {g | markedSafe x n g} := by
  exact ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
    (measurableSet_lt measurable_const (measurable_const.dist measurable_snd))).inter
    (measurableSet_lt measurable_const
      (measurable_const.dist (measurable_fst.add measurable_snd)))

theorem planar_singleton (z : ℂ) : S15.planarGauge {z} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) one_ne_zero
  rw [S15.planarGauge, Measure.map_apply P342.measurable_planar (measurableSet_singleton z)]
  apply measure_mono_null (t := ({z.re} : Set ℝ) ×ˢ univ)
  · intro p hp
    have he : (p.1 : ℂ) + p.2 * Complex.I = z := hp
    have hr := congrArg Complex.re he
    exact ⟨by simpa using hr, mem_univ _⟩
  · rw [Measure.prod_prod, measure_singleton, zero_mul]

theorem planar_ae_ne (z : ℂ) : ∀ᵐ w ∂S15.planarGauge, w ≠ z := by
  simpa only [mem_singleton_iff] using
    (measure_eq_zero_iff_ae_notMem.mp (planar_singleton z))

theorem gauge_ae_good (x : ℂ) :
    ∀ᵐ g ∂I01.affineGaugeLaw, g.1 ≠ 0 ∧ x ≠ g.2 ∧ x ≠ g.1 + g.2 := by
  have ha : ∀ᵐ g ∂I01.affineGaugeLaw, g.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (planar_ae_ne 0)
  have hb : ∀ᵐ g ∂I01.affineGaugeLaw, g.2 ≠ x :=
    Measure.quasiMeasurePreserving_snd.ae (planar_ae_ne x)
  have hc : ∀ᵐ g ∂I01.affineGaugeLaw, g.1 + g.2 ≠ x := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl).2
    apply Filter.Eventually.of_forall
    intro a
    filter_upwards [planar_ae_ne (x - a)] with b hb he
    change a + b = x at he
    exact hb (eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he))
  filter_upwards [ha, hb, hc] with g hga hgb hgc
  exact ⟨hga, Ne.symm hgb, Ne.symm hgc⟩

theorem gauge_ae_exhaustion (x : ℂ) :
    ∀ᵐ g ∂I01.affineGaugeLaw, g ∈ ⋃ n, {g | markedSafe x n g} := by
  filter_upwards [gauge_ae_good x] with g hg
  have hb : 0 < dist x g.2 := dist_pos.mpr hg.2.1
  have hc : 0 < dist x (g.1 + g.2) := dist_pos.mpr hg.2.2
  have ht : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall := (ht.eventually (gt_mem_nhds hb)).and (ht.eventually (gt_mem_nhds hc))
  obtain ⟨n, hn⟩ := hsmall.exists
  exact mem_iUnion.mpr ⟨n, ⟨⟨hg.1, hn.1⟩, hn.2⟩⟩

theorem truncatedSphere_mono (x : ℂ) : Monotone (truncatedSphere x) := by
  intro m n hmn
  exact Measure.map_mono (Measure.restrict_mono_set _ fun p hp => markedSafe_mono hmn hp)
    P555.measurable_fieldGauge

theorem truncatedSphere_le (x : ℂ) (n : ℕ) :
    truncatedSphere x n ≤ P555.fieldGaugedLaw P555.spherePairReference :=
  Measure.map_mono Measure.restrict_le_self P555.measurable_fieldGauge

theorem truncatedSphere_exhausts (x : ℂ) (A : Set P555.FieldPair)
    (hA : MeasurableSet A) :
    P555.fieldGaugedLaw P555.spherePairReference A = ⨆ n, truncatedSphere x n A := by
  let μ := P555.spherePairReference.prod I01.affineGaugeLaw
  let f : P555.FieldPair × I01.AffineGauge → P555.FieldPair :=
    fun p => P555.fieldGauge p.2 p.1
  let E : ℕ → Set (P555.FieldPair × I01.AffineGauge) := fun n =>
    {p | markedSafe x n p.2}
  have hE : Monotone E := fun _ _ hmn _ hp => markedSafe_mono hmn hp
  have he : ∀ᵐ p ∂μ, p ∈ ⋃ n, E n := by
    have H : ∀ᵐ p ∂μ, p.2 ∈ ⋃ n, {g | markedSafe x n g} :=
      Measure.quasiMeasurePreserving_snd.ae (gauge_ae_exhaustion x)
    filter_upwards [H] with p hp
    simpa only [E, mem_iUnion, mem_ofPred_eq] using hp
  have hrest : μ.restrict (⋃ n, E n) = μ := Measure.restrict_eq_self_of_ae_mem he
  have hm : Measurable f := P555.measurable_fieldGauge
  have hpre : MeasurableSet (f ⁻¹' A) := hm hA
  have hmono : Monotone (fun n => (f ⁻¹' A) ∩ E n) :=
    fun _ _ hmn => inter_subset_inter_right _ (hE hmn)
  change (μ.map f) A = ⨆ n, (Measure.map f (μ.restrict (E n))) A
  simp_rw [Measure.map_apply hm hA, Measure.restrict_apply hpre]
  calc
    μ (f ⁻¹' A) = μ ((f ⁻¹' A) ∩ ⋃ n, E n) := by
      rw [← Measure.restrict_apply hpre, hrest]
    _ = μ (⋃ n, (f ⁻¹' A) ∩ E n) := by rw [inter_iUnion]
    _ = _ := hmono.measure_iUnion

end CriticalFK.P922

#print axioms CriticalFK.P922.truncatedSphere_exhausts
