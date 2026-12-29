import CriticalFK.P660Pairs

/-! P1906: the length is drawn from the two perimeters, the fan of a side from the disk of this side with its seeds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open S03 S48 I01

/-- The length and the two perimeters are near. -/
def Lengths (η P : ℝ) (p : ℕ × ℕ) (t : ℝ) : Prop := |(p.1 : ℝ) / P - t| < η ∧ |(p.2 : ℝ) / P - t| < η

theorem measurable_lengths (η P : ℝ) : MeasurableSet {z : (ℕ × ℕ) × ℝ | ¬ Lengths η P z.1 z.2} := by
  have m1 : ∀ f : ℕ × ℕ → ℝ, Measurable fun z : (ℕ × ℕ) × ℝ => |f z.1 - z.2| := fun f =>
    measurable_norm.comp (((Measurable.of_discrete (f := f)).comp measurable_fst).sub measurable_snd)
  exact ((measurableSet_lt (m1 fun p => (p.1 : ℝ) / P) measurable_const).inter (measurableSet_lt (m1 fun p => (p.2 : ℝ) / P) measurable_const)).compl

theorem lengths_mono {η η' P : ℝ} (h : η ≤ η') : {z : (ℕ × ℕ) × ℝ | ¬ Lengths η' P z.1 z.2} ⊆ {z | ¬ Lengths η P z.1 z.2} :=
  fun z (hz : ¬ Lengths η' P z.1 z.2) (hc : Lengths η P z.1 z.2) => hz ⟨hc.1.trans_le h, hc.2.trans_le h⟩

theorem lengths_close {η P : ℝ} : {z : (ℕ × ℕ) × ℝ | ¬ Lengths η P z.1 z.2} ⊆ {z | ¬ P660.Close η 0 P z.1 z.2} :=
  fun z (hz : ¬ Lengths η P z.1 z.2) (hc : P660.Close η 0 P z.1 z.2) => hz ⟨hc.1, hc.2.1⟩

/-- **The lengths**: one kernel for each number of edges. -/
theorem length_kernel {P : ℕ → ℝ} (hP0 : ∀ j, 0 < P j) (hP : Tendsto P atTop atTop) [hm : IsProbabilityMeasure mixedLength] :
    ∃ Λ : ℕ → Kernel (ℕ × ℕ) ℝ, (∀ j, IsMarkovKernel (Λ j)) ∧ (∀ j, (S09.normalizedFinite (P660.indexLaw (P j)) ⊗ₘ Λ j).map Prod.snd = mixedLength) ∧
      ∀ η > 0, ∀ᶠ j in atTop, (S09.normalizedFinite (P660.indexLaw (P j)) ⊗ₘ Λ j) {z | ¬ Lengths η (P j) z.1 z.2} ≤ ENNReal.ofReal η := by
  have hi := fun j => P660.index_prob (hP0 j)
  let H : ℕ → Type := fun j => {L : Measure ((ℕ × ℕ) × ℝ) // IsProbabilityMeasure L ∧ L.map Prod.fst = S09.normalizedFinite (P660.indexLaw (P j)) ∧ L.map Prod.snd = mixedLength}
  have h0 : ∀ j, Nonempty (H j) := fun j => ⟨⟨(S09.normalizedFinite (P660.indexLaw (P j))).prod mixedLength, inferInstance, by
    rw [Measure.map_fst_prod, measure_univ, one_smul], by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩⟩
  obtain ⟨L, hL⟩ := P660.diagonal (H := H) h0 (R := fun j η L => L.1 {z | ¬ Lengths η (P j) z.1 z.2} ≤ ENNReal.ofReal η)
    (fun j η η' L h h1 => (measure_mono (lengths_mono h)).trans (h1.trans (ENNReal.ofReal_le_ofReal h)))
    (fun η hη => (P660.length_coupled hP hη 0).mono fun j ⟨Q, a1, a2, a3, a4⟩ => ⟨⟨Q, a1, a2, a3⟩, (measure_mono lengths_close).trans a4⟩)
  have pL := fun j => (L j).2.1
  have e : ∀ j, S09.normalizedFinite (P660.indexLaw (P j)) ⊗ₘ condDistrib Prod.snd Prod.fst (L j).1 = (L j).1 := fun j => by
    have h := compProd_map_condDistrib (μ := (L j).1) (X := Prod.fst) (Y := Prod.snd) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [(L j).2.2.1] at h
    rw [h]; exact Measure.map_id
  refine ⟨fun j => condDistrib Prod.snd Prod.fst (L j).1, fun j => inferInstance, fun j => by rw [e]; exact (L j).2.2.2, fun η hη => ?_⟩
  exact (hL η hη).mono fun j hj => by rw [e]; exact hj

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω}

/-- A disk with seeds is near to a fan. -/
def FanNear (Φ : FanSpace T Z) (X : P660.Extra Z) (η : ℝ) (x : FanInput) (z : Z) : Prop :=
  ∃ d : ℕ, 1 / η ≤ d ∧ ∃ ε', 0 < ε' ∧ ε' ≤ η ∧ P660.FullWith Φ X d ε' x z

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem fanNear_mono {Φ : FanSpace T Z} {X : P660.Extra Z} {η η' : ℝ} (h : η ≤ η') {x : FanInput} {z : Z} (hn : FanNear Φ X η x z) : FanNear Φ X η' x z := by
  obtain ⟨d, h4, ε', h5, h6, h7⟩ := hn
  exact ⟨d, (one_div_le_one_div_of_le (h5.trans_le h6) h).trans h4, ε', h5, h6.trans h, h7⟩

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem bad_mono (Φ : FanSpace T Z) (X : P660.Extra Z) {η η' : ℝ} (h : η ≤ η') :
    {z : FanInput × Z | ¬ FanNear Φ X η' z.1 z.2} ⊆ {z | ¬ FanNear Φ X η z.1 z.2} :=
  fun z (hz : ¬ FanNear Φ X η' z.1 z.2) (hc : FanNear Φ X η z.1 z.2) => hz (fanNear_mono h hc)

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem bad_full (Φ : FanSpace T Z) (X : P660.Extra Z) {η : ℝ} (hη : 0 < η) {d : ℕ} (hd : 1 / η ≤ d) :
    {z : FanInput × Z | ¬ FanNear Φ X η z.1 z.2} ⊆ {z | ¬ P660.FullWith Φ X d η z.1 z.2} :=
  fun z (hz : ¬ FanNear Φ X η z.1 z.2) (hc : P660.FullWith Φ X d η z.1 z.2) => hz ⟨d, hd, η, hη, le_rfl, hc⟩

omit [StandardBorelSpace Ω] in
/-- **The fan of one side**: one kernel for all perimeters. -/
theorem fan_kernel {Φ : FanSpace T Z} {X : P660.Extra Z} [hp : IsProbabilityMeasure Φ.law] (hF : P660.DiskCoupled Φ X) :
    ∃ κ : Kernel FanInput Z, IsMarkovKernel κ ∧ (∀ k, (fanLaw k ⊗ₘ κ).map Prod.snd = Φ.law) ∧
      ∀ η > 0, ∃ (N : ℕ) (A : Set (FanInput × Z)), MeasurableSet A ∧ (∀ x z, ¬ FanNear Φ X η x z → (x, z) ∈ A) ∧ ∀ k ≥ N, (fanLaw k ⊗ₘ κ) A ≤ ENNReal.ofReal η := by
  have hZ : Nonempty Z := nonempty_of_isProbabilityMeasure Φ.law
  let H : ℕ → Type := fun k => {C : Measure (FanInput × Z) // IsProbabilityMeasure C ∧ C.map Prod.fst = fanLaw k ∧ C.map Prod.snd = Φ.law}
  have h0 : ∀ k, Nonempty (H k) := fun k => ⟨⟨(fanLaw k).prod Φ.law, inferInstance, by
    rw [Measure.map_fst_prod, measure_univ, one_smul], by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩⟩
  obtain ⟨C, hC⟩ := P660.diagonal (H := H) h0 (R := fun k η C => C.1 {z | ¬ FanNear Φ X η z.1 z.2} ≤ ENNReal.ofReal η)
    (fun k η η' C h h1 => (measure_mono (bad_mono Φ X h)).trans (h1.trans (ENNReal.ofReal_le_ofReal h)))
    (fun η hη => by
      obtain ⟨d, hd⟩ := exists_nat_ge (1 / η)
      exact (hF d η hη).mono fun k ⟨Q, a1, a2, a3, a4⟩ => ⟨⟨Q, a1, a2, a3⟩, (measure_mono (bad_full Φ X hη hd)).trans a4⟩)
  have pC := fun k => (C k).2.1
  have mk : Measurable fun x : FanInput => x.1.1 := (Measurable.of_discrete (f := fun D : S08.Filling => D.1)).comp measurable_fst
  let κ : Kernel FanInput Z := ⟨fun x => condDistrib Prod.snd Prod.fst (C x.1.1).1 x, by
    have h1 : Measurable fun q : ℕ × FanInput => condDistrib Prod.snd Prod.fst (C q.1).1 q.2 := measurable_from_prod_countable_right fun k =>
      (condDistrib Prod.snd Prod.fst (C k).1).measurable
    exact h1.comp (mk.prodMk measurable_id)⟩
  have hκ : IsMarkovKernel κ := ⟨fun x => (inferInstance : IsProbabilityMeasure (condDistrib Prod.snd Prod.fst (C x.1.1).1 x))⟩
  have e : ∀ k, fanLaw k ⊗ₘ κ = (C k).1 := fun k => by
    have h := compProd_map_condDistrib (μ := (C k).1) (X := Prod.fst) (Y := Prod.snd) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [(C k).2.2.1] at h
    have h2 : fanLaw k ⊗ₘ κ = fanLaw k ⊗ₘ condDistrib Prod.snd Prod.fst (C k).1 := by
      refine Measure.compProd_congr ?_
      filter_upwards [P660.fan_perimeter k] with x hx
      change condDistrib Prod.snd Prod.fst (C x.1.1).1 x = _
      rw [hx]
    rw [h2, h]; exact Measure.map_id
  refine ⟨κ, hκ, fun k => by rw [e]; exact (C k).2.2.2, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hC η hη)
  let B : ℕ → Set (FanInput × Z) := fun k => toMeasurable (C k).1 {z | ¬ FanNear Φ X η z.1 z.2}
  have mk' : Measurable fun z : FanInput × Z => z.1.1.1 := mk.comp measurable_fst
  have mA : MeasurableSet {z : FanInput × Z | z ∈ B z.1.1.1} := by
    have : {z : FanInput × Z | z ∈ B z.1.1.1} = ⋃ k, {z | z.1.1.1 = k} ∩ B k := by ext z; simp
    rw [this]
    exact .iUnion fun k => (mk' (measurableSet_singleton k)).inter (measurableSet_toMeasurable _ _)
  refine ⟨N, {z | z ∈ B z.1.1.1}, mA, fun x z h => subset_toMeasurable _ _ h, fun k hk => ?_⟩
  rw [e]
  refine le_trans (measure_mono_ae ?_) ((measure_toMeasurable _).trans_le (hN k hk))
  have h1 : ∀ᵐ z ∂(C k).1, z.1.1.1 = k := ae_of_ae_map measurable_fst.aemeasurable (by rw [(C k).2.2.1]; exact P660.fan_perimeter k)
  filter_upwards [h1] with z hz h2
  have h2 : z ∈ B z.1.1.1 := h2
  rw [hz] at h2; exact h2

end CriticalFK.P1906
#print axioms CriticalFK.P1906.length_kernel
#print axioms CriticalFK.P1906.fan_kernel
