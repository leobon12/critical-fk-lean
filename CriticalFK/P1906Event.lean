import CriticalFK.P1906Rare
import CriticalFK.P1906Cut
import CriticalFK.P1906Draw

/-! P1906: events of the length and the fan of ONE side of the exact map are bounded by the same events of the free pair; good perimeters. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open S03 S48 I01 P659
open P1691 hiding View

variable {Z : Type} [MeasurableSpace Z]

theorem perimeters_measurable : Measurable fun v : P660.Full => v.2.1.1 :=
  (Measurable.of_discrete (f := fun c : P191.CutCode => c.1)).comp measurable_snd.fst

theorem input_measurable (s : Bool) : Measurable fun v : P660.Full => sideInput s v.2 := (sideInput_measurable s).comp measurable_snd

/-- Length from the perimeters, the two fans from the two sides. -/
def draw (Λ : Kernel (ℕ × ℕ) ℝ) (κ : Kernel FanInput Z) : Kernel P660.Full (ℝ × (Z × Z)) :=
  (Λ.comap _ perimeters_measurable) ×ₖ ((κ.comap _ (input_measurable false)) ×ₖ (κ.comap _ (input_measurable true)))

instance draw_markov (Λ : Kernel (ℕ × ℕ) ℝ) (κ : Kernel FanInput Z) [IsMarkovKernel Λ] [IsMarkovKernel κ] : IsMarkovKernel (draw Λ κ) := by
  unfold draw; infer_instance

theorem measurable_one (s : Bool) : Measurable fun y : ℝ × (Z × Z) => (y.1, P660.sides y.2 s) :=
  measurable_fst.prodMk ((measurable_pi_apply s).comp (P660.measurable_sides.comp measurable_snd))

theorem draw_side (Λ : Kernel (ℕ × ℕ) ℝ) (κ : Kernel FanInput Z) [IsMarkovKernel Λ] [IsMarkovKernel κ] (v : P660.Full) (s : Bool) :
    (draw Λ κ v).map (fun y => (y.1, P660.sides y.2 s)) = (Λ v.2.1.1).prod (κ (sideInput s v.2)) := by
  have e : draw Λ κ v = (Λ v.2.1.1).prod ((κ (sideInput false v.2)).prod (κ (sideInput true v.2))) := by
    unfold draw; rw [Kernel.prod_apply, Kernel.prod_apply]; rfl
  rw [e]
  cases s with
  | false =>
    have h := Measure.map_prod_map (Λ v.2.1.1) ((κ (sideInput false v.2)).prod (κ (sideInput true v.2))) measurable_id measurable_fst
    rw [Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h.symm
  | true =>
    have h := Measure.map_prod_map (Λ v.2.1.1) ((κ (sideInput false v.2)).prod (κ (sideInput true v.2))) measurable_id measurable_snd
    rw [Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h.symm

/-- Bound of the code of an exact map by the free pair. -/
def Below (C : ℝ≥0∞) (n : ℕ) (P : ℝ) (Q : Measure P660.Full) : Prop :=
  Q.map Prod.snd ≤ (C * (n : ℝ≥0∞)) • (free P).restrict {z | Fits n z}

theorem Below.event {C : ℝ≥0∞} {n : ℕ} {P : ℝ} {Q : Measure P660.Full} (h : Below C n P Q) {W : Set P1691.View} (hW : MeasurableSet W) :
    Q {v | v.2 ∈ W} ≤ C * ((n : ℝ≥0∞) * free P ({z | Fits n z} ∩ W)) := by
  have h1 := h W
  rw [Measure.map_apply measurable_snd hW, Measure.smul_apply, Measure.restrict_apply hW, smul_eq_mul, mul_assoc, inter_comm] at h1
  exact h1

/-- One side of the exact map with its length and its fan. -/
def onSide (m P : ℝ) (s : Bool) (U : Set ((ℕ × ℕ) × FanInput × (ℝ × Z))) : Set (P660.Full × (ℝ × (Z × Z))) :=
  {w | w.1.2 ∈ InWindow m P s ∧ (w.1.2.1.1, sideInput s w.1.2, (w.2.1, P660.sides w.2.2 s)) ∈ U}

/-- **An event of one side.** -/
theorem draw_event {C K : ℝ≥0∞} {n : ℕ} {P m : ℝ} {Q : Measure P660.Full} [IsProbabilityMeasure Q] (h : Below C n P Q) {s : Bool}
    (hK : ∀ g : ℕ × ℕ → FanInput → ℝ≥0∞, (∀ p, Measurable (g p)) →
      (n : ℝ≥0∞) * ∫⁻ z in {z | Fits n z} ∩ InWindow m (B n) s, g z.1.1 (sideInput s z) ∂free P ≤ K * ∫⁻ p, ∫⁻ x, g p x ∂fanLaw (per s p) ∂idx P)
    (Λ : Kernel (ℕ × ℕ) ℝ) (κ : Kernel FanInput Z) [IsMarkovKernel Λ] [IsMarkovKernel κ] {U : Set ((ℕ × ℕ) × FanInput × (ℝ × Z))} (hU : MeasurableSet U) :
    (Q ⊗ₘ draw Λ κ) (onSide m (B n) s U) ≤ C * (K * ∫⁻ p, ∫⁻ x, ((Λ p).prod (κ x)) {y | (p, x, y) ∈ U} ∂fanLaw (per s p) ∂idx P) := by
  let g : ℕ × ℕ → FanInput → ℝ≥0∞ := fun p x => ((Λ p).prod (κ x)) {y | (p, x, y) ∈ U}
  have mg : ∀ p, Measurable (g p) := fun p => by
    have h1 : ∀ x, g p x = ((Kernel.const FanInput (Λ p)) ×ₖ κ) x (Prod.mk x ⁻¹' {q | (p, q.1, q.2) ∈ U}) := fun x => by
      rw [Kernel.prod_apply]; rfl
    simp only [funext h1]
    exact Kernel.measurable_kernel_prodMk_left ((measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) hU)
  have mw : Measurable fun w : P660.Full × (ℝ × (Z × Z)) => (w.1.2.1.1, sideInput s w.1.2, (w.2.1, P660.sides w.2.2 s)) :=
    (perimeters_measurable.comp measurable_fst).prodMk (((input_measurable s).comp measurable_fst).prodMk ((measurable_one s).comp measurable_snd))
  have mW := inWindow_measurable m (B n) s
  have mS : MeasurableSet (onSide m (B n) s U) := (measurable_fst.snd mW).inter (mw hU)
  have mg' : Measurable fun z : P1691.View => g z.1.1 (sideInput s z) := by
    have h1 : Measurable fun q : (ℕ × ℕ) × FanInput => g q.1 q.2 := measurable_from_prod_countable_right mg
    exact h1.comp (((Measurable.of_discrete (f := fun c : P191.CutCode => c.1)).comp measurable_fst).prodMk (sideInput_measurable s))
  have key : ∀ v : P660.Full, draw Λ κ v (Prod.mk v ⁻¹' onSide m (B n) s U) = (InWindow m (B n) s).indicator (fun z => g z.1.1 (sideInput s z)) v.2 := by
    intro v
    by_cases hv : v.2 ∈ InWindow m (B n) s
    · rw [indicator_of_mem hv]
      change _ = ((Λ v.2.1.1).prod (κ (sideInput s v.2))) {y | (v.2.1.1, sideInput s v.2, y) ∈ U}
      have m0 : MeasurableSet {y : ℝ × Z | (v.2.1.1, sideInput s v.2, y) ∈ U} := (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hU
      rw [← draw_side, Measure.map_apply (measurable_one s) m0]
      congr 1; ext y; exact and_iff_right hv
    · rw [indicator_of_notMem hv, show Prod.mk v ⁻¹' onSide m (B n) s U = ∅ from eq_empty_of_forall_notMem fun y hy => hv hy.1, measure_empty]
  rw [Measure.compProd_apply mS, lintegral_congr key, ← lintegral_map (f := (InWindow m (B n) s).indicator fun z => g z.1.1 (sideInput s z)) (mg'.indicator mW) measurable_snd]
  refine (lintegral_mono' h le_rfl).trans ?_
  rw [lintegral_smul_measure, lintegral_indicator mW, Measure.restrict_restrict mW, inter_comm, smul_eq_mul, mul_assoc]
  exact mul_le_mul_right (hK g mg) _

/-! Values for the free pair. -/

/-- Length and fan of one side of the free pair. -/
theorem free_value {Λ : Kernel (ℕ × ℕ) ℝ} {κ : Kernel FanInput Z} [IsMarkovKernel Λ] [IsMarkovKernel κ] {P : ℝ} (hP : 0 < P) {N : Measure Z} [SFinite N]
    (hκ : ∀ k, (fanLaw k ⊗ₘ κ).map Prod.snd = N) {l : Measure ℝ} [SFinite l] (hΛ : (idx P ⊗ₘ Λ).map Prod.snd = l) (s : Bool) {A : Set (ℝ × Z)} (hA : MeasurableSet A) :
    ∫⁻ p, ∫⁻ x, ((Λ p).prod (κ x)) A ∂fanLaw (per s p) ∂idx P = (l.prod N) A := by
  have hi := P660.index_prob hP
  have m1 : Measurable fun t => N (Prod.mk t ⁻¹' A) := measurable_measure_prodMk_left hA
  have h1 : ∀ p k, ∫⁻ x, ((Λ p).prod (κ x)) A ∂fanLaw k = ∫⁻ t, N (Prod.mk t ⁻¹' A) ∂Λ p := by
    intro p k
    simp_rw [Measure.prod_apply hA]
    have m2 : Measurable fun q : FanInput × ℝ => κ q.1 (Prod.mk q.2 ⁻¹' A) :=
      Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) (t := {q : (FanInput × ℝ) × Z | (q.1.2, q.2) ∈ A})
        ((measurable_fst.snd.prodMk measurable_snd) hA)
    rw [lintegral_lintegral_swap m2.aemeasurable]
    refine lintegral_congr fun t => ?_
    have m3 : MeasurableSet (Prod.mk t ⁻¹' A) := measurable_prodMk_left hA
    rw [← hκ k, Measure.map_apply measurable_snd m3, Measure.compProd_apply (measurable_snd m3)]
    rfl
  simp_rw [h1]
  rw [Measure.prod_apply hA, ← hΛ, lintegral_map m1 measurable_snd]
  exact (Measure.lintegral_compProd (f := fun q : (ℕ × ℕ) × ℝ => N (Prod.mk q.2 ⁻¹' A)) (m1.comp measurable_snd)).symm

/-- An event of the length and the perimeters in the free pair. -/
theorem free_length {Λ : Kernel (ℕ × ℕ) ℝ} {κ : Kernel FanInput Z} [IsMarkovKernel Λ] [IsMarkovKernel κ] {P : ℝ} (hP : 0 < P) (s : Bool) {A : Set ((ℕ × ℕ) × ℝ)}
    (hA : MeasurableSet A) : ∫⁻ p, ∫⁻ x, ((Λ p).prod (κ x)) {y | (p, y.1) ∈ A} ∂fanLaw (per s p) ∂idx P = (idx P ⊗ₘ Λ) A := by
  have hi := P660.index_prob hP
  rw [Measure.compProd_apply hA]
  refine lintegral_congr fun p => ?_
  have h : ∀ x, ((Λ p).prod (κ x)) {y | (p, y.1) ∈ A} = Λ p (Prod.mk p ⁻¹' A) := fun x => by
    have : {y : ℝ × Z | (p, y.1) ∈ A} = (Prod.mk p ⁻¹' A) ×ˢ univ := by ext y; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  simp_rw [h]
  rw [lintegral_const, measure_univ, mul_one]

/-- An event of the fan and its disk in the free pair, for a large perimeter. -/
theorem free_fan {Λ : Kernel (ℕ × ℕ) ℝ} {κ : Kernel FanInput Z} [IsMarkovKernel Λ] [IsMarkovKernel κ] {P : ℝ} (hP : 0 < P) (s : Bool) {A : Set (FanInput × Z)}
    (hA : MeasurableSet A) {N : ℕ} {e : ℝ≥0∞} (h : ∀ k ≥ N, (fanLaw k ⊗ₘ κ) A ≤ e) :
    ∫⁻ p, ∫⁻ x, ((Λ p).prod (κ x)) {y | N ≤ per s p ∧ (x, y.2) ∈ A} ∂fanLaw (per s p) ∂idx P ≤ e := by
  have hi := P660.index_prob hP
  refine (lintegral_mono (g := fun _ => e) fun p => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  by_cases hp : N ≤ per s p
  · refine le_trans (le_of_eq ?_) (h _ hp)
    rw [Measure.compProd_apply hA]
    refine lintegral_congr fun x => ?_
    have : {y : ℝ × Z | N ≤ per s p ∧ (x, y.2) ∈ A} = univ ×ˢ (Prod.mk x ⁻¹' A) := by ext y; simp [hp]
    rw [this, Measure.prod_prod, measure_univ, one_mul]
  · have : ∀ x : FanInput, {y : ℝ × Z | N ≤ per s p ∧ (x, y.2) ∈ A} = ∅ := fun x => eq_empty_of_forall_notMem fun y hy => hp hy.1
    simp_rw [this, measure_empty, lintegral_zero]
    exact zero_le

/-! Good perimeters. -/

def Good (m P : ℝ) (p : ℕ × ℕ) : Prop := (m⁻¹ ≤ p.1 / P ∧ p.1 / P ≤ m) ∧ centralWindow p.1 p.2

theorem code_central (P : ℝ) : ∀ᵐ c ∂mixedCode P, centralWindow c.1.1 c.1.2 := by
  unfold mixedCode S09.normalizedFinite
  apply Measure.ae_smul_measure
  rw [Measure.ae_sum_iff]
  intro p
  split_ifs with hp
  · apply Measure.ae_smul_measure
    exact (ae_map_iff (P660.measurable_cellMk p).aemeasurable .of_discrete).2 (.of_forall fun q => hp.2)
  · simp

/-- **Good perimeters are likely.** -/
theorem good_likely {C : ℝ≥0∞} : ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℝ, 1 < m → ∀ Q : Measure P660.Full, Below C n (B n) Q →
    Q {v | ¬ Good m (B n) v.2.1.1} ≤ C * (C' * ENNReal.ofReal (Real.exp (-m / 2))) := by
  obtain ⟨C', h1, h2⟩ := code_out
  refine ⟨C', h1, ?_⟩
  filter_upwards [h2, P70.B_tendsto.eventually_gt_atTop 0] with n h2 hB m hm Q hQ
  have p5 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p3 : IsProbabilityMeasure (mixedCode (B n)) := mixedCode_probability P660.ring_law hB
  have mW : MeasurableSet {z : P1691.View | ¬ Good m (B n) z.1.1} := measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | ¬ Good m (B n) c.1}))
  refine (hQ.event mW).trans (mul_le_mul_right (le_trans (mul_le_mul_right ?_ _) (h2 m hm)) _)
  have h3 : (free (B n)) (Prod.fst ⁻¹' {c | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2 ∧ Out m (B n) c.1.1}) =
      mixedCode (B n) {c | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2 ∧ Out m (B n) c.1.1} := by
    rw [← Measure.map_apply measurable_fst .of_discrete, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h3]
  have h4 : ∀ᵐ z ∂free (B n), centralWindow z.1.1.1 z.1.1.2 := ae_of_ae_map (f := Prod.fst) (p := fun c : P191.CutCode => centralWindow c.1.1 c.1.2)
    measurable_fst.aemeasurable (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact code_central _)
  refine measure_mono_ae ?_
  filter_upwards [h4] with z h4 ⟨h5, h6⟩
  exact ⟨h5, fun h7 => h6 ⟨h7, h4⟩⟩

/-- What good perimeters give. -/
theorem good_gives {m : ℝ} (hm : 1 < m) (N : ℕ) : ∀ᶠ P : ℝ in atTop, ∀ p : ℕ × ℕ, Good m P p →
    (((2 * m)⁻¹ ≤ p.1 / P ∧ p.1 / P ≤ 2 * m) ∧ ((2 * m)⁻¹ ≤ p.2 / P ∧ p.2 / P ≤ 2 * m)) ∧ N ≤ p.1 ∧ N ≤ p.2 ∧ 0 < p.1 ∧ 0 < p.2 ∧
      (1 / 2 : ℝ) * p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 2 * p.1 := by
  have hm0 : 0 < m := by linarith
  filter_upwards [eventually_ge_atTop (m * max (16 : ℝ) (2 * N))] with P hP p ⟨⟨h1, h2⟩, h3⟩
  have h16 : (16 : ℝ) ≤ max (16 : ℝ) (2 * N) := le_max_left _ _
  have hN : (2 * N : ℝ) ≤ max (16 : ℝ) (2 * N) := le_max_right _ _
  have hP0 : 0 < P := by nlinarith
  have h4 : max (16 : ℝ) (2 * N) ≤ p.1 := by
    rw [le_div_iff₀ hP0] at h1
    refine le_trans ?_ h1
    rw [inv_mul_eq_div, le_div_iff₀ hm0, mul_comm]; exact hP
  have h5 : 16 ≤ p.1 := by exact_mod_cast h16.trans h4
  obtain ⟨h6, h7⟩ := P1782.central_half h5 h3
  have e : (2 * m)⁻¹ = m⁻¹ / 2 := by rw [mul_inv]; ring
  have hi : 0 < m⁻¹ := by positivity
  have h8 : (p.1 : ℝ) / P / 2 ≤ p.2 / P := by rw [div_right_comm]; exact div_le_div_of_nonneg_right h6 hP0.le
  have h9 : (p.2 : ℝ) / P ≤ 2 * (p.1 / P) := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h7 hP0.le
  have h10 : (N : ℝ) ≤ p.2 := by linarith
  have h11 : (N : ℝ) ≤ p.1 := by have : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have h12 : (0 : ℝ) < p.2 := by linarith
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by exact_mod_cast h11, by exact_mod_cast h10, by omega, by exact_mod_cast h12, by linarith, h7⟩
  · rw [e]; linarith
  · linarith
  · rw [e]; linarith
  · linarith

end CriticalFK.P1906
#print axioms CriticalFK.P1906.draw_event
#print axioms CriticalFK.P1906.free_value
#print axioms CriticalFK.P1906.free_length
#print axioms CriticalFK.P1906.free_fan
#print axioms CriticalFK.P1906.good_likely
#print axioms CriticalFK.P1906.good_gives
