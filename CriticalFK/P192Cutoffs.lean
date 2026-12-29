import CriticalFK.P192Limit
import CriticalFK.S09StatementsSampling
import CriticalFK.P191Probability

/-! P192: cutoffs which no loop meets, and which exhaust all lengths and areas. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

theorem marked_sfinite : SFinite sphereMarkedLaw := by
  let κ : Kernel SphereSample (ST3.Loop × Bool) :=
    (P170.countingKernel.comap (fun y : SphereSample => y.1.2)
      (measurable_snd.comp measurable_fst)) ×ₖ Kernel.const _ S08.fairSide
  let κ' : Kernel SphereSample SphereMarked :=
    (Kernel.deterministic (id : SphereSample → _) measurable_id) ×ₖ κ
  have e : (κ' : SphereSample → Measure SphereMarked) = limMark := by
    funext y
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, Kernel.prod_apply,
      Kernel.comap_apply, Kernel.const_apply]
    rfl
  have : IsProbabilityMeasure sphereSamplingLaw :=
    P191.sampling_probability (ST2.Pcrit : Measure ST2.State) (cle4Law : Measure LoopCollection)
  rw [sphereMarkedLaw_eq, ← e]
  infer_instance

theorem exists_off_countable {T : Set ℝ} (hT : T.Countable) {u v : ℝ} (h : u < v) :
    ∃ t, u < t ∧ t < v ∧ t ∉ T := by
  obtain ⟨t, ht, h1⟩ := (hT.dense_compl ℝ).exists_between h
  exact ⟨t, h1.1, h1.2, ht⟩

/-- Side area read from the marked sample. -/
def sideRead (b : Bool) (z : SphereMarked) : ℝ := S08.sideArea (z.1.1.1, z.2.1, b)

theorem measurable_sideRead (b : Bool) : Measurable (sideRead b) :=
  P170.measurable_sideArea.comp (by fun_prop)

theorem sideArea_eq_iff (s : ST2.State) (η : Loop) (b : Bool) {δ : ℝ} (hδ : 0 < δ) :
    (s.2 : Measure ST3.Sphere) (S08.sideDomain η b) = ENNReal.ofReal δ ↔
      S08.sideArea (s, η, b) = δ := by
  constructor
  · intro h
    change ((s.2 : Measure ST3.Sphere) (S08.sideDomain η b)).toReal = δ
    rw [h, ENNReal.toReal_ofReal hδ.le]
  · intro h
    rw [← ENNReal.ofReal_toReal (measure_ne_top (s.2 : Measure ST3.Sphere) (S08.sideDomain η b))]
    exact congrArg _ h

structure Cutoffs (a b δ : ℕ → ℝ) : Prop where
  a_pos : ∀ m, 0 < a m
  lt : ∀ m, a m < b m
  δ_pos : ∀ m, 0 < δ m
  δ_lt : ∀ m, δ m < 1 / 2
  a_lim : Tendsto a atTop (𝓝 0)
  b_lim : Tendsto b atTop atTop
  δ_lim : Tendsto δ atTop (𝓝 0)
  null : ∀ m, sphereMarkedLaw {y | intrinsicLength y.1.1.1 y.2.1 = a m ∨
    intrinsicLength y.1.1.1 y.2.1 = b m} = 0
  avoids : ∀ᵐ y ∂sphereSamplingLaw, ∀ m, ∀ i : Occurrence y.1.2,
    Avoids y.1.1 (a m) (b m) (δ m) (occurrenceLoop i)

theorem exists_cutoffs (h : CriticalFK.S09.IntrinsicLengthCorrect) :
    ∃ a b δ : ℕ → ℝ, Cutoffs a b δ := by
  obtain ⟨⟨L, hL, -, hLm⟩, -⟩ := h
  have := marked_sfinite
  let R : SphereMarked → ℝ := fun z => L (z.1.1.1, z.2.1)
  have hR : Measurable R := hL.comp (by fun_prop)
  let T : Set ℝ := {t | 0 < sphereMarkedLaw {z | R z = t}} ∪
    ({t | 0 < sphereMarkedLaw {z | sideRead false z = t}} ∪
      {t | 0 < sphereMarkedLaw {z | sideRead true z = t}})
  have hT : T.Countable := (Measure.countable_meas_level_set_pos hR).union
    ((Measure.countable_meas_level_set_pos (measurable_sideRead false)).union
      (Measure.countable_meas_level_set_pos (measurable_sideRead true)))
  have hoff {t : ℝ} (ht : t ∉ T) : (∀ᵐ z ∂sphereMarkedLaw, R z ≠ t) ∧
      ∀ b, ∀ᵐ z ∂sphereMarkedLaw, sideRead b z ≠ t := by
    simp only [T, mem_union, mem_ofPred_eq, not_or, not_lt, nonpos_iff_eq_zero] at ht
    refine ⟨by rw [ae_iff]; simpa using ht.1, fun b => ?_⟩
    cases b
    · rw [ae_iff]; simpa using ht.2.1
    · rw [ae_iff]; simpa using ht.2.2
  choose a ha0 ha1 haT using fun m : ℕ =>
    exists_off_countable hT (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  choose b hb0 hb1 hbT using fun m : ℕ =>
    exists_off_countable hT (show (m : ℝ) + 1 < m + 2 by linarith)
  choose δ hδ0 hδ1 hδT using fun m : ℕ =>
    exists_off_countable hT (show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity)
  have ha1' (m : ℕ) : a m < 1 := (ha1 m).trans_le (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hnull (m : ℕ) : ∀ᵐ z ∂sphereMarkedLaw, intrinsicLength z.1.1.1 z.2.1 ≠ a m ∧
      intrinsicLength z.1.1.1 z.2.1 ≠ b m := by
    filter_upwards [hLm, (hoff (haT m)).1, (hoff (hbT m)).1] with z h1 h2 h3
    rw [h1]
    exact ⟨h2, h3⟩
  refine ⟨a, b, δ, ha0, fun m => ?_, hδ0, fun m => ?_, ?_, ?_, ?_, fun m => ?_, ?_⟩
  · linarith [ha1' m, hb0 m, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · refine (hδ1 m).trans_le (one_div_le_one_div_of_le (by norm_num) ?_)
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun m => (ha0 m).le) fun m => (ha1 m).le
  · exact tendsto_atTop_mono (fun m => (by linarith [hb0 m] : (m : ℝ) ≤ b m))
      tendsto_natCast_atTop_atTop
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun m => (hδ0 m).le) fun m => ?_
    exact (hδ1 m).le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  · have := hnull m
    rw [ae_iff] at this
    refine measure_mono_null (fun z hz => ?_) this
    rintro ⟨h1, h2⟩
    exact hz.elim h1 h2
  · rw [ae_all_iff]
    intro m
    refine loops_of_marked (G := fun y η => Avoids y.1.1 (a m) (b m) (δ m) η) ?_
    filter_upwards [hnull m, (hoff (hδT m)).2 false, (hoff (hδT m)).2 true] with z h1 h2 h3
    exact ⟨h1.1, h1.2, fun hc => h2 ((sideArea_eq_iff _ _ _ (hδ0 m)).1 hc),
      fun hc => h3 ((sideArea_eq_iff _ _ _ (hδ0 m)).1 hc)⟩

#print axioms exists_cutoffs
end CriticalFK.P192
