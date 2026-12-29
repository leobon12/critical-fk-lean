import CriticalFK.P851End
import CriticalFK.P604Plan

/-! P851: `Gap8` of the plan P604: the law at 2 of the disk seen from its mark is `2 l²` times the law of `below 2 l` on the sample space of `S49`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P851
open S49 P604

variable {l m K : ℝ} {κ : ℝ → ℝ} {Λ : ℝ → Measure PField} {n : ℕ} {φ : Fin n → Test pWin} {f : (Fin n → ℝ) → ℝ} {s V : ℝ}

theorem meas_mass2 : Measurable (mass 2 : PField → ℝ≥0∞) := by
  unfold S49.mass S41.area
  simp only [ite_true]
  exact (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos pWin)

/-- The law at 2 cut to areas between `s/2` and `2V`. -/
def cut (Λ : ℝ → Measure PField) (s V : ℝ) : Measure PField := (Λ 2).withDensity fun h => ENNReal.ofReal (pl s V (mass 2 h).toReal)

theorem cut_dens (s V : ℝ) : Measurable fun h : PField => ENNReal.ofReal (pl s V (mass 2 h).toReal) :=
  ((pl_cont s V).measurable.comp meas_mass2.ennreal_toReal).ennreal_ofReal

theorem cut_le (S : Set PField) (hS : MeasurableSet S) : cut Λ s V S ≤ Λ 2 S := by
  unfold cut
  rw [withDensity_apply _ hS]
  exact (lintegral_mono (g := fun _ => 1) fun h => ENNReal.ofReal_le_one.2 (pl_mem s V _).2).trans (by simp)

theorem cut_int (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    ∫⁻ h, ENNReal.ofReal (f fun i => h (φ i)) ∂cut Λ s V = ∫⁻ h, fg 2 φ f (pl s V) h ∂Λ 2 := by
  unfold cut
  refine (lintegral_withDensity_eq_lintegral_mul _ (cut_dens s V) (tst_meas (φ := φ) hf)).trans ?_
  exact lintegral_congr fun h => ((fg_eq h01 h).trans (mul_comm _ _)).symm

theorem cut_fin (D : Dat l κ Λ) (hs : 0 < s) (hV : 0 < V) (h : s ≤ 4 * V) : IsFiniteMeasure (cut Λ s V) := by
  refine ⟨?_⟩
  unfold cut
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (D.fin_area hs hV h).lt_top

/-- The part `M ≤ m` of the law at 2 on the common sample space. -/
def part (l m : ℝ) : Measure PField := (PP.prod (volume.restrict (Ioc 0 m))).map (bl 2 l)
instance : IsFiniteMeasure (part l m) := by unfold part; infer_instance

theorem bl_part (D : Dat l κ Λ) (m : ℝ) : AEMeasurable (bl 2 l) (PP.prod (volume.restrict (Ioc 0 m))) :=
  (bl_meas (D.meas 2 (Or.inr rfl))).mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))

theorem part_int (D : Dat l κ Λ) (hf : Continuous f) (m : ℝ) :
    ∫⁻ h, ENNReal.ofReal (f fun i => h (φ i)) ∂part l m = J2 l m φ f := by
  have mt := tst_meas (φ := φ) hf
  unfold part J2
  exact (lintegral_map' (f := tst φ f) mt.aemeasurable (bl_part D m)).trans (lintegral_prod_symm _ (mt.comp_aemeasurable (bl_part D m)))

/-- The parts fill the law. -/
theorem part_lim (D : Dat l κ Λ) {S : Set PField} (hS : MeasurableSet S) :
    Tendsto (fun j : ℕ => part l j S) atTop (𝓝 (polarLaw.map (below 2 l) S)) := by
  have hb := D.meas 2 (Or.inr rfl)
  set ρ := PP.prod (volume.restrict (Ioi (0 : ℝ))) with hρ
  have e1 : polarLaw.map (below 2 l) S = ρ (bl 2 l ⁻¹' S) := by
    rw [← Measure.map_apply_of_aemeasurable (bl_meas hb) hS, ← mp_assoc.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by rw [mp_assoc.map_eq]; exact hb) mp_assoc.measurable.aemeasurable]
    rfl
  have e2 : ∀ j : ℕ, part l j S = ρ (bl 2 l ⁻¹' S ∩ univ ×ˢ Ioc (0 : ℝ) j) := fun j => by
    have h1 : PP.prod (volume.restrict (Ioc (0 : ℝ) j)) = ρ.restrict (univ ×ˢ Ioc (0 : ℝ) j) := by
      rw [hρ, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
    unfold part
    rw [Measure.map_apply_of_aemeasurable (bl_part D j) hS, h1, Measure.restrict_apply' (MeasurableSet.univ.prod measurableSet_Ioc)]
  have hm : Monotone fun j : ℕ => bl 2 l ⁻¹' S ∩ (univ : Set (Two × PField)) ×ˢ Ioc (0 : ℝ) j := fun i j hij =>
    inter_subset_inter_right _ (prod_mono le_rfl (Ioc_subset_Ioc_right (Nat.cast_le.2 hij)))
  have e3 : ρ (⋃ j : ℕ, bl 2 l ⁻¹' S ∩ (univ : Set (Two × PField)) ×ˢ Ioc (0 : ℝ) j) = ρ (bl 2 l ⁻¹' S) := by
    refine measure_congr ?_
    have h0 : ∀ᵐ y ∂ρ, 0 < y.2 := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h0] with y hy
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact hj.1
    · obtain ⟨j, hj⟩ := exists_nat_ge y.2
      exact mem_iUnion.2 ⟨j, h, mem_univ _, hy, hj⟩
  rw [e1, ← e3]
  simp only [e2]
  exact tendsto_measure_iUnion_atTop hm

/-- **First inequality.** -/
theorem ge_all (D : Dat l κ Λ) {U : Filter ℝ} [U.NeBot] (hU : U ≤ 𝓝[<] (2 : ℝ)) (h0 : 0 ≤ K) (hK : Tendsto κ U (𝓝 K)) {S : Set PField}
    (hS : MeasurableSet S) : ENNReal.ofReal K * polarLaw.map (below 2 l) S ≤ Λ 2 S := by
  refine le_of_tendsto' (ENNReal.Tendsto.const_mul (part_lim D hS) (Or.inr ENNReal.ofReal_ne_top)) fun j => ?_
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have pj : 0 ≤ K * j := by positivity
  have hη' : (0 : ℝ) < η := hη
  obtain ⟨s, A, hs, hs1, hA, h⟩ := D.low hU hK (ε := η / (K * j + 1)) (by positivity)
  set V := max 1 (A * Real.exp (2 * (j : ℝ))) with hV
  have V1 : 1 ≤ V := le_max_left _ _
  have := cut_fin D hs (one_pos.trans_le V1) (by linarith)
  have : IsFiniteMeasure (ENNReal.ofReal K • part l j) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have key := comp_all (α := ENNReal.ofReal K • part l j) (β := cut Λ s V)
    (c := ENNReal.ofReal K * (ENNReal.ofReal j * ENNReal.ofReal (η / (K * j + 1)))) (fun n φ f hf h01 => by
      rw [lintegral_smul_measure, part_int D hf, cut_int hf h01]
      exact h n φ f V j hf h01 (Nat.cast_nonneg j) (le_max_right _ _)) hS
  rw [Measure.smul_apply, smul_eq_mul] at key
  refine key.trans (add_le_add (cut_le S hS) ?_)
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg j), ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc K * (j * (η / (K * j + 1))) = η * (K * j / (K * j + 1)) := by ring
    _ ≤ η * 1 := by gcongr; exact (div_le_one (by linarith)).2 (by linarith)
    _ = η := mul_one _

/-- **Second inequality.** -/
theorem le_all (D : Dat l κ Λ) {U : Filter ℝ} [U.NeBot] (hU : U ≤ 𝓝[<] (2 : ℝ)) (hK : Tendsto κ U (𝓝 K)) {S : Set PField}
    (hS : MeasurableSet S) : Λ 2 S ≤ ENNReal.ofReal K * polarLaw.map (below 2 l) S := by
  obtain ⟨q, C, hq, hC, h⟩ := D.up hU hK
  -- areas in a compact set
  have h1 : ∀ s V : ℝ, 0 < s → 0 < V → s ≤ 4 * V → cut Λ s V S ≤ ENNReal.ofReal K * polarLaw.map (below 2 l) S := fun s V hs hV hsV => by
    have := cut_fin D hs hV hsV
    have h2 : ∀ j : ℕ, cut Λ s V S ≤ ENNReal.ofReal K * part l j S +
        ENNReal.ofReal K * ENNReal.ofReal (C * (2 * V) ^ q * (Real.exp (-(q * 2 * (j : ℝ))) / (q * 2))) := fun j => by
      have : IsFiniteMeasure (ENNReal.ofReal K • part l j) := Measure.smul_finite _ ENNReal.ofReal_ne_top
      exact comp_all (α := cut Λ s V) (β := ENNReal.ofReal K • part l j) (fun n φ f hf h01 => by
        rw [lintegral_smul_measure, part_int D hf, cut_int hf h01, smul_eq_mul, ← mul_add]
        exact h n φ f s V j hf h01 hs hV (Nat.cast_nonneg j)) hS
    have t1 : Tendsto (fun j : ℕ => C * (2 * V) ^ q * (Real.exp (-(q * 2 * (j : ℝ))) / (q * 2))) atTop (𝓝 (C * (2 * V) ^ q * (0 / (q * 2)))) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).div_const _).const_mul _
    have t2 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) (part_lim D hS) (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) (ENNReal.tendsto_ofReal t1) (Or.inr ENNReal.ofReal_ne_top))
    rw [zero_div, mul_zero, ENNReal.ofReal_zero, mul_zero, add_zero] at t2
    exact ge_of_tendsto' t2 h2
  -- all areas
  let G : ℕ → PField → ℝ≥0∞ := fun k h => ENNReal.ofReal (pl (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) (mass 2 h).toReal)
  have h2 : ∀ᵐ h ∂(Λ 2).restrict S, 1 ≤ liminf (fun k => G k h) atTop := by
    filter_upwards [ae_restrict_of_ae D.area.2.1] with h hh
    have pv : 0 < (mass 2 h).toReal := ENNReal.toReal_pos hh.1.ne' hh.2.ne
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have a1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iic_mem_nhds pv)
    filter_upwards [a1, eventually_ge_atTop ⌈(mass 2 h).toReal⌉₊] with k h3 h4
    have h5 : (mass 2 h).toReal ≤ (k : ℝ) + 1 := (Nat.ceil_le.1 h4).trans (by linarith)
    exact (congrArg ENNReal.ofReal (pl_one (by positivity) (by positivity) h3 h5)).trans ENNReal.ofReal_one |>.ge
  calc Λ 2 S = ∫⁻ _ in S, 1 ∂Λ 2 := by simp
    _ ≤ ∫⁻ h in S, liminf (fun k => G k h) atTop ∂Λ 2 := lintegral_mono_ae h2
    _ ≤ liminf (fun k => ∫⁻ h in S, G k h ∂Λ 2) atTop := lintegral_liminf_le fun k => cut_dens _ _
    _ ≤ _ := by
        refine liminf_le_of_frequently_le' (.of_forall fun k => ?_)
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have := h1 (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) (by positivity) hk (by
          rw [div_le_iff₀ hk]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)
        unfold cut at this
        rwa [withDensity_apply _ hS] at this

/-- **`Gap8` of P604.** -/
theorem Gap8_of : CriticalFK.P604.Gap8 := by
  intro hT hF l κ Λ hl hΛ hC hA
  have D : Dat l κ Λ := ⟨hl, hT, (hF l hl).1, (hF l hl).2, hΛ, hC, hA⟩
  obtain ⟨U, K, hN, hU, h0, hK⟩ := D.exists_K
  have hc := D.const hU h0 hK
  ext S hS
  rw [Measure.smul_apply, smul_eq_mul, ← hc]
  exact le_antisymm (le_all D hU hK hS) (ge_all D hU h0 hK hS)

end CriticalFK.P851
