import CriticalFK.P166Transport

/-! A measurable family of nearly optimal couplings. The second marginal `ν z` depends
measurably on a parameter and is seen only through a map `c` to the integers; the cost
is a function of the first coordinate and of `c`. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166

variable {W V Z : Type*} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace Z]

/-- Best cost of a coupling of `α` with a law on the integers. -/
def bestCost (α : Measure W) (q : ℕ → ℝ≥0∞) (s : W × ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ σ : {σ : Measure (W × ℕ) // σ.map Prod.fst = α ∧ ∀ j, σ.map Prod.snd {j} = q j},
    ∫⁻ x, s x ∂σ.val

lemma lintegral_nat_prod (σ : Measure (W × ℕ)) {f : W × ℕ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂σ = ∑' j, ∫⁻ w, f (w, j) ∂(σ.restrict (Prod.snd ⁻¹' {j})).map Prod.fst := by
  have hU : (⋃ j : ℕ, (Prod.snd ⁻¹' {j} : Set (W × ℕ))) = univ := by ext x; simp
  have hm : ∀ j : ℕ, MeasurableSet (Prod.snd ⁻¹' {j} : Set (W × ℕ)) := fun j =>
    measurable_snd (measurableSet_singleton j)
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm]
  · refine tsum_congr fun j => ?_
    have hfj : Measurable fun w => f (w, j) := hf.comp measurable_prodMk_right
    rw [lintegral_map hfj measurable_fst]
    refine setLIntegral_congr_fun (hm j) fun x hx => ?_
    have : x.2 = j := hx
    subst this; rfl
  · intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => hij ?_
    exact (show x.2 = i from hi).symm.trans hj

/-- Fibre of a coupling over an integer, normalized. -/
def fibre (α : Measure W) (σ : Measure (W × ℕ)) (q : ℕ → ℝ≥0∞) (j : ℕ) : Measure W :=
  if q j = 0 then α else (q j)⁻¹ • (σ.restrict (Prod.snd ⁻¹' {j})).map Prod.fst

lemma fibre_prob {α : Measure W} [IsProbabilityMeasure α] {σ : Measure (W × ℕ)}
    {q : ℕ → ℝ≥0∞} (hq : ∑' i, q i = 1) (h2 : ∀ j, σ.map Prod.snd {j} = q j) (j : ℕ) :
    IsProbabilityMeasure (fibre α σ q j) := by
  unfold fibre
  split_ifs with h
  · infer_instance
  · refine ⟨?_⟩
    have := h2 j
    rw [Measure.map_apply measurable_snd (measurableSet_singleton j)] at this
    rw [Measure.smul_apply, Measure.map_apply measurable_fst .univ, preimage_univ,
      Measure.restrict_apply_univ, this, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (finite_of_sum hq j)

lemma mul_fibre {α : Measure W} {σ : Measure (W × ℕ)}
    {q : ℕ → ℝ≥0∞} (hq : ∑' i, q i = 1) (h2 : ∀ j, σ.map Prod.snd {j} = q j) (j : ℕ)
    (f : W → ℝ≥0∞) :
    q j * ∫⁻ w, f w ∂fibre α σ q j =
      ∫⁻ w, f w ∂(σ.restrict (Prod.snd ⁻¹' {j})).map Prod.fst := by
  unfold fibre
  split_ifs with h
  · have := h2 j
    rw [Measure.map_apply measurable_snd (measurableSet_singleton j), h] at this
    rw [h, zero_mul, Measure.restrict_eq_zero.2 this]; simp
  · rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h (finite_of_sum hq j), one_mul]

lemma sum_fibre {α : Measure W} {σ : Measure (W × ℕ)} {q : ℕ → ℝ≥0∞} (hq : ∑' i, q i = 1)
    (h2 : ∀ j, σ.map Prod.snd {j} = q j) {f : W × ℕ → ℝ≥0∞} (hf : Measurable f) :
    ∑' j, q j * ∫⁻ w, f (w, j) ∂fibre α σ q j = ∫⁻ x, f x ∂σ := by
  rw [lintegral_nat_prod σ hf]; exact tsum_congr fun j => mul_fibre hq h2 j _

/-- Moving the integer coordinate of a coupling changes the best cost by the excess. -/
lemma bestCost_move {α : Measure W} [IsProbabilityMeasure α] {p q : ℕ → ℝ≥0∞}
    (hp : ∑' i, p i = 1) (hq : ∑' i, q i = 1) {s : W × ℕ → ℝ≥0∞} (hs : Measurable s)
    (h1 : ∀ x, s x ≤ 1) : bestCost α q s ≤ bestCost α p s + excess p q := by
  unfold bestCost
  rw [ENNReal.iInf_add]
  refine le_iInf fun ⟨σ, h, h2⟩ => ?_
  -- the moved coupling
  let κ : W × ℕ → Measure (W × ℕ) := fun x =>
    Measure.sum fun j => move p q x.2 j • Measure.dirac (x.1, j)
  have hκ : Measurable κ := by
    refine measurable_from_prod_countable_left fun i => ?_
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [κ, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
    refine Measurable.tsum fun j => measurable_const.mul ?_
    exact (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp measurable_prodMk_right)
  have hint : ∀ g : W × ℕ → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂σ.bind κ = ∫⁻ x, ∑' j, move p q x.2 j * g (x.1, j) ∂σ := by
    intro g hg
    rw [Measure.lintegral_bind hκ.aemeasurable hg.aemeasurable]
    refine lintegral_congr fun x => ?_
    simp only [κ, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul]
  have hfst : (σ.bind κ).map Prod.fst = α := by
    rw [← h]
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA,
      ← lintegral_indicator_one (measurable_fst hA), hint _ (measurable_one.indicator (measurable_fst hA)),
      ← lintegral_indicator_one (measurable_fst hA)]
    refine lintegral_congr fun x => ?_
    have : ∀ j, (Prod.fst ⁻¹' A : Set (W × ℕ)).indicator (1 : W × ℕ → ℝ≥0∞) (x.1, j) =
        (Prod.fst ⁻¹' A : Set (W × ℕ)).indicator 1 x := fun j => by simp [indicator]
    simp only [this]
    rw [ENNReal.tsum_mul_right, move_sum hp hq, one_mul]
  have hsnd : ∀ j, (σ.bind κ).map Prod.snd {j} = q j := by
    intro j
    have hB : MeasurableSet (Prod.snd ⁻¹' {j} : Set (W × ℕ)) :=
      measurable_snd (measurableSet_singleton j)
    rw [Measure.map_apply measurable_snd (measurableSet_singleton j),
      ← lintegral_indicator_one hB, hint _ (measurable_one.indicator hB)]
    have : ∀ x : W × ℕ, ∑' l, move p q x.2 l *
        (Prod.snd ⁻¹' {j} : Set (W × ℕ)).indicator (1 : W × ℕ → ℝ≥0∞) (x.1, l) = move p q x.2 j := by
      intro x
      rw [tsum_eq_single j]
      · simp [indicator]
      · intro l hl; simp [indicator, hl]
    simp only [this]
    rw [← move_marginal hp hq j]
    have hm : Measurable fun i : ℕ => move p q i j := .of_discrete
    rw [← lintegral_map hm measurable_snd, lintegral_countable']
    exact tsum_congr fun i => by rw [h2 i, mul_comm]
  refine (iInf_le _ ⟨σ.bind κ, hfst, hsnd⟩).trans ?_
  change ∫⁻ y, s y ∂σ.bind κ ≤ _
  rw [hint s hs]
  have hm : Measurable fun x : W × ℕ => ∑' j, move p q x.2 j * s (x.1, j) := by
    refine Measurable.tsum fun j => ?_
    exact ((Measurable.of_discrete (f := fun i : ℕ => move p q i j)).comp measurable_snd).mul
      (hs.comp (measurable_fst.prodMk measurable_const))
  rw [lintegral_nat_prod σ hm, lintegral_nat_prod σ hs, excess, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hmass : (σ.restrict (Prod.snd ⁻¹' {i})).map Prod.fst univ = p i := by
    rw [Measure.map_apply measurable_fst .univ, preimage_univ, Measure.restrict_apply_univ, ← h2 i,
      Measure.map_apply measurable_snd (measurableSet_singleton i)]
  set ρ := (σ.restrict (Prod.snd ⁻¹' {i})).map Prod.fst
  by_cases h0 : p i = 0
  · have : ρ = 0 := Measure.measure_univ_eq_zero.1 (hmass.trans h0)
    simp [this]
  · have hpi := finite_of_sum hp i
    have key : ∀ w, ∑' j, move p q i j * s (w, j) ≤ s (w, i) + (p i - q i) / p i := by
      intro w
      have := move_cost hp hq i (fun j => s (w, j)) fun j => h1 _
      rw [← ENNReal.mul_le_mul_iff_right h0 hpi, mul_add, ENNReal.mul_div_cancel h0 hpi]
      refine this.trans ?_
      gcongr; exact min_le_left _ _
    calc _ ≤ ∫⁻ w, (s (w, i) + (p i - q i) / p i) ∂ρ := lintegral_mono key
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, hmass,
          ENNReal.div_mul_cancel h0 hpi]

lemma measurable_move' {X : Type*} [MeasurableSpace X] {p : Z → ℕ → ℝ≥0∞}
    (hp : ∀ i, Measurable fun z => p z i) (q : ℕ → ℕ → ℝ≥0∞) {k i : X → ℕ} {z : X → Z}
    (hk : Measurable k) (hi : Measurable i) (hz : Measurable z) (j : ℕ) :
    Measurable fun x => move (p (z x)) (q (k x)) (i x) j := by
  have h : Measurable fun y : (ℕ × ℕ) × Z => move (p y.2) (q y.1.1) y.1.2 j :=
    measurable_from_prod_countable_right fun a => measurable_move (q a.1) hp a.2 j
  exact h.comp ((hk.prodMk hi).prodMk hz)

/-- **Measurable near-optimal couplings.** -/
theorem exists_kernel (α : Measure W) [IsProbabilityMeasure α] {ν : Z → Measure V}
    (hν : Measurable ν) (hp : ∀ z, IsProbabilityMeasure (ν z)) {c : V → ℕ} (hc : Measurable c)
    {s : W × ℕ → ℝ≥0∞} (hs : Measurable s) (h1 : ∀ x, s x ≤ 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Z × V → Measure W, Measurable K ∧ (∀ x, IsProbabilityMeasure (K x)) ∧
      (∀ z, (ν z).bind (fun v => K (z, v)) = α) ∧
      ∀ z, ∫⁻ v, ∫⁻ w, s (w, c v) ∂K (z, v) ∂ν z ≤
        bestCost α (fun j => (ν z).map c {j}) s + ε := by
  let p : Z → ℕ → ℝ≥0∞ := fun z j => (ν z).map c {j}
  have hpm : ∀ j, Measurable fun z => p z j := fun j =>
    (Measure.measurable_coe (measurableSet_singleton j)).comp ((Measure.measurable_map _ hc).comp hν)
  have hp1 : ∀ z, ∑' j, p z j = 1 := by
    intro z
    have : IsProbabilityMeasure ((ν z).map c) := inferInstance
    rw [← measure_univ (μ := (ν z).map c), ← lintegral_one, lintegral_countable']
    simp [p]
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε (by simp)).ne'
  -- choice of a rational law
  let good : Z → ℕ → Prop := fun z k =>
    ∑' i, rational k i = 1 ∧ excess (p z) (rational k) < ε / 3
  have hgood : ∀ z, ∃ k, good z k := fun z => exists_rational (hp1 z) hε3
  have hgm : ∀ k, MeasurableSet {z | good z k} := fun k =>
    (MeasurableSet.const _).inter (measurableSet_lt (measurable_excess (q := fun _ =>
      rational k) hpm fun _ => measurable_const) measurable_const)
  let k : Z → ℕ := fun z => Nat.find (hgood z)
  have hk : Measurable k := measurable_find hgood hgm
  let q : ℕ → ℕ → ℝ≥0∞ := rational
  -- a nearly optimal coupling for every rational law
  have hσ : ∀ k, ∑' i, q k i = 1 → ∃ σ : Measure (W × ℕ), σ.map Prod.fst = α ∧
      (∀ j, σ.map Prod.snd {j} = q k j) ∧ ∫⁻ x, s x ∂σ ≤ bestCost α (q k) s + ε / 3 := by
    intro k hq
    let ρ : Measure ℕ := Measure.sum fun j => q k j • Measure.dirac j
    have hρ : ∀ j, ρ {j} = q k j := fun j => by
      rw [Measure.sum_apply _ (measurableSet_singleton j), tsum_eq_single j]
      · simp
      · intro i hi; simp [hi]
    have hρ1 : IsProbabilityMeasure ρ := ⟨by
      rw [← lintegral_one, lintegral_countable']; simp [hρ, hq]⟩
    have hne : bestCost α (q k) s ≠ ⊤ := by
      refine ((iInf_le _ ⟨α.prod ρ, by simp, by simp [hρ]⟩).trans (?_ : _ ≤ (1 : ℝ≥0∞))).trans_lt
        ENNReal.one_lt_top |>.ne
      calc _ ≤ ∫⁻ _, 1 ∂(α.prod ρ) := lintegral_mono fun x => h1 x
        _ = 1 := by simp
    obtain ⟨⟨σ, ha, hb⟩, hlt⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hne hε3)
    exact ⟨σ, ha, hb, hlt.le⟩
  choose σ σ1 σ2 σ3 using hσ
  let F : ℕ → ℕ → Measure W := fun k j =>
    if h : ∑' i, q k i = 1 then fibre α (σ k h) (q k) j else α
  have hF : ∀ k j, IsProbabilityMeasure (F k j) := by
    intro k j
    by_cases h : ∑' i, q k i = 1
    · simp only [F, h, dite_true]; exact fibre_prob h (σ2 k h) j
    · simp only [F, h, dite_false]; infer_instance
  let K : Z × V → Measure W := fun x =>
    Measure.sum fun j => move (p x.1) (q (k x.1)) (c x.2) j • F (k x.1) j
  have hmove : ∀ j, Measurable fun x : Z × V => move (p x.1) (q (k x.1)) (c x.2) j :=
    fun j => measurable_move' hpm q (hk.comp measurable_fst) (hc.comp measurable_snd)
      measurable_fst j
  have hkz : ∀ z, ∑' i, q (k z) i = 1 := fun z => (Nat.find_spec (hgood z)).1
  have hKint : ∀ (x : Z × V) (g : W → ℝ≥0∞),
      ∫⁻ w, g w ∂K x = ∑' j, move (p x.1) (q (k x.1)) (c x.2) j * ∫⁻ w, g w ∂F (k x.1) j := by
    intro x g
    simp only [K, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
  have hK : Measurable K := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [K, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
    refine Measurable.tsum fun j => (hmove j).mul ?_
    exact (Measurable.of_discrete (f := fun k => F k j A)).comp (hk.comp measurable_fst)
  -- averages over the second coordinate
  have havg : ∀ z (g : ℕ → ℝ≥0∞), ∫⁻ v, g (c v) ∂ν z = ∑' i, p z i * g i := by
    intro z g
    rw [← lintegral_map (Measurable.of_discrete (f := g)) hc, lintegral_countable']
    exact tsum_congr fun i => mul_comm _ _
  refine ⟨K, hK, fun x => ⟨?_⟩, fun z => ?_, fun z => ?_⟩
  · rw [← lintegral_one, hKint]
    simp [move_sum (hp1 x.1) (hkz x.1)]
  · ext A hA
    have hKz : AEMeasurable (fun v => K (z, v)) (ν z) :=
      (hK.comp measurable_prodMk_left).aemeasurable
    rw [Measure.bind_apply hA hKz]
    have : ∀ v, K (z, v) A = (fun i => ∑' j, move (p z) (q (k z)) i j * F (k z) j A) (c v) := by
      intro v; simp only [K, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
    simp only [this]
    rw [havg z fun i => ∑' j, move (p z) (q (k z)) i j * F (k z) j A]
    simp only [← ENNReal.tsum_mul_left, ← mul_assoc]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_right, move_marginal (hp1 z) (hkz z)]
    have hs' := sum_fibre (α := α) (hkz z) (σ2 (k z) (hkz z))
      (f := (Prod.fst ⁻¹' A).indicator 1) (measurable_one.indicator (measurable_fst hA))
    rw [lintegral_indicator_one (measurable_fst hA), ← Measure.map_apply measurable_fst hA,
      σ1 _ (hkz z)] at hs'
    rw [← hs']
    refine tsum_congr fun j => ?_
    simp only [F, hkz z, dite_true]
    congr 1
    rw [← lintegral_indicator_one hA]; rfl
  · have hG : Measurable fun x : ℕ × ℕ => ∫⁻ w, s (w, x.1) ∂F (k z) x.2 := .of_discrete
    have : ∀ v, ∫⁻ w, s (w, c v) ∂K (z, v) =
        (fun i => ∑' j, move (p z) (q (k z)) i j * ∫⁻ w, s (w, i) ∂F (k z) j) (c v) := fun v =>
      hKint (z, v) _
    simp only [this]
    rw [havg z fun i => ∑' j, move (p z) (q (k z)) i j * ∫⁻ w, s (w, i) ∂F (k z) j]
    have hG1 : ∀ i j, ∫⁻ w, s (w, i) ∂F (k z) j ≤ 1 := fun i j => by
      have := hF (k z) j
      calc _ ≤ ∫⁻ _, 1 ∂F (k z) j := lintegral_mono fun w => h1 _
        _ = 1 := by simp
    have hex : excess (p z) (q (k z)) < ε / 3 := (Nat.find_spec (hgood z)).2
    calc _ ≤ ∑' i, (min (p z i) (q (k z) i) * ∫⁻ w, s (w, i) ∂F (k z) i + (p z i - q (k z) i)) :=
          ENNReal.tsum_le_tsum fun i => move_cost (hp1 z) (hkz z) i _ (hG1 i)
      _ ≤ ∑' i, q (k z) i * ∫⁻ w, s (w, i) ∂F (k z) i + excess (p z) (q (k z)) := by
          rw [ENNReal.tsum_add]
          refine add_le_add (ENNReal.tsum_le_tsum fun i => ?_) le_rfl
          gcongr; exact min_le_right _ _
      _ = ∫⁻ x, s x ∂σ (k z) (hkz z) + excess (p z) (q (k z)) := by
          rw [← sum_fibre (α := α) (hkz z) (σ2 (k z) (hkz z)) hs]
          simp only [F, hkz z, dite_true]
      _ ≤ (bestCost α (p z) s + excess (p z) (q (k z)) + ε / 3) + excess (p z) (q (k z)) := by
          gcongr
          refine (σ3 _ (hkz z)).trans ?_
          gcongr; exact bestCost_move (hp1 z) (hkz z) hs h1
      _ ≤ (bestCost α (p z) s + ε / 3 + ε / 3) + ε / 3 := by gcongr
      _ = bestCost α (p z) s + ε := by rw [add_assoc, add_assoc, ← add_assoc (ε / 3), ENNReal.add_thirds]

end CriticalFK.P166
