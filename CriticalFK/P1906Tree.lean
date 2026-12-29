import CriticalFK.P1906Law
import CriticalFK.P1906Hole
import CriticalFK.P1906Total
import CriticalFK.P1906Meas

/-! P1906: the law of the limit tree at exact size, from the window average. Exact sizes near n have nearly the same law of the tree (`Smooth`); so the law at size n is nearly the law of the map of
random size on the event that its size lies in a short window, and that one has a limit which is computed from the free pair. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1906
open I01 S48 P594 P534 H23
open P1637 (Core coreTree coreLaw)

/-- The tree of a map, on the scale of the size n. -/
def treeAt (n : ℕ) (x : PalmSample) : S12.PrimaryInput := finitePrimary x (unitScale n) (pairAreaUnit (unitScale n))

/-- The sizes in the window [n, (1+δ) n]. -/
def window (n : ℕ) (δ : ℝ) : Set PalmSample := {x | n ≤ x.1 ∧ (x.1 : ℝ) ≤ (1 + δ) * n}

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The pairs with area in [1, 1+δ]. -/
def slab (Φ : FanSpace T Z) (δ : ℝ) : Set (Core Z) :=
  {q | 1 ≤ q.2.1 ^ 2 * ((P1699.rootsOf Φ q).1.totalArea + (P1699.rootsOf Φ q).2.totalArea) ∧
    q.2.1 ^ 2 * ((P1699.rootsOf Φ q).1.totalArea + (P1699.rootsOf Φ q).2.totalArea) ≤ 1 + δ}

/-- Nearby exact sizes give nearly the same law of the tree without the area of the blue root, at finitely many addresses. -/
def Smooth : Prop :=
  ∀ (E : Finset S12.Address) (ε : ℝ), 0 < ε → ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ (1 + δ) * n →
    ∀ G : S12.PrimaryInput → ℝ≥0∞, Measurable G → (∀ t, G t ≤ 1) → (∀ t t', (∀ a ∈ E, t a = t' a) → G t = G t') →
      ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw m (unitScale n) ≤ ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw n (unitScale n) + ENNReal.ofReal ε ∧
      ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw n (unitScale n) ≤ ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw m (unitScale n) + ENNReal.ofReal ε

/-- The free pair on a window of sizes. -/
def FreeWindow : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ δ > (0 : ℝ), ∀ G : S12.PrimaryInput → ℝ≥0, Continuous G → (∀ t, G t ≤ 1) →
      Tendsto (fun n : ℕ => ∫⁻ x in window n δ, G (eraseRoot (treeAt n x)) ∂pairLaw (unitScale n)) atTop
        (𝓝 (∫⁻ q in slab Φ δ, G (eraseRoot (coreTree Φ q)) ∂coreLaw Φ))

/-- The free pair of area nearly one. -/
def SlabLimit : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ G : S12.PrimaryInput → ℝ≥0, Continuous G → (∀ t, G t ≤ 1) →
      Tendsto (fun δ : ℝ => (coreLaw Φ (slab Φ δ))⁻¹ * ∫⁻ q in slab Φ δ, G (eraseRoot (coreTree Φ q)) ∂coreLaw Φ) (𝓝[>] 0)
        (𝓝 (∫⁻ q, G (eraseRoot (coreTree Φ q)) ∂unitFans Φ))

theorem treeAt_measurable (n : ℕ) : Measurable (treeAt n) :=
  measurable_pi_iff.2 fun a => P505.finitePrimary_measurable _ _ a

theorem pairLaw_prob {P : ℝ} (hP : 0 < P) : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P660.ring_law hP

/-- The two areas of the tree of a pair of area one. -/
theorem core_total {Φ : FanSpace T Z} (h0 : Φ.start = none) {q : Core Z}
    (hq : q.2.1 ^ 2 * ((P1699.rootsOf Φ q).1.totalArea + (P1699.rootsOf Φ q).2.totalArea) = 1) :
    nodeArea (coreTree Φ q []) + nodeArea (coreTree Φ q [0]) = 1 := by
  have e : ∀ s : Bool, nodeArea (.inr (P661.nodeLim Φ 0 q.2.1 true (q.2.2 s) [])) = ENNReal.ofReal (q.2.1 ^ 2 * (Φ.rooted (q.2.2 s) []).totalArea) := fun s => by
    rw [root_total h0]
    show ENNReal.ofReal ((q.2.1 * 1) ^ 2 * (T.disk (Φ.node (q.2.2 s) [])).totalArea) = _
    rw [mul_one]
  have hn : ∀ s : Bool, 0 ≤ q.2.1 ^ 2 * (Φ.rooted (q.2.2 s) []).totalArea := fun s => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  rw [show nodeArea (coreTree Φ q []) = _ from e false, show nodeArea (coreTree Φ q [0]) = _ from e true, ← ENNReal.ofReal_add (hn _) (hn _), ← mul_add]
  exact (congrArg ENNReal.ofReal hq).trans ENNReal.ofReal_one

/-- One size. -/
theorem size_part {P : ℝ} [IsFiniteMeasure (pairLaw P)] (m : ℕ) (g : PalmSample → ℝ≥0∞) :
    ∫⁻ x in sizeSet m, g x ∂pairLaw P = pairLaw P (sizeSet m) * ∫⁻ x, g x ∂exactPalmLaw m P := by
  by_cases h0 : pairLaw P (sizeSet m) = 0
  · rw [Measure.restrict_eq_zero.2 h0, h0, zero_mul, lintegral_zero_measure]
  · rw [exact_eq h0 (measure_ne_top _ _), lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- The window as a sum over sizes. -/
theorem window_sum {P : ℝ} [IsFiniteMeasure (pairLaw P)] (n : ℕ) (δ : ℝ) : ∃ S : Finset ℕ, (∀ m ∈ S, n ≤ m ∧ (m : ℝ) ≤ (1 + δ) * n) ∧
    ∀ g : PalmSample → ℝ≥0∞, ∫⁻ x in window n δ, g x ∂pairLaw P = ∑ m ∈ S, pairLaw P (sizeSet m) * ∫⁻ x, g x ∂exactPalmLaw m P := by
  let S := (Finset.range (⌊(1 + δ) * n⌋₊ + 1)).filter fun m => n ≤ m ∧ (m : ℝ) ≤ (1 + δ) * n
  refine ⟨S, fun m hm => (Finset.mem_filter.1 hm).2, fun g => ?_⟩
  have e : window n δ = ⋃ m ∈ S, sizeSet m := by
    ext x
    simp only [window, mem_ofPred_eq, mem_iUnion, sizeSet, exists_prop, exists_eq_right', S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2), h⟩, fun h => h.2⟩
  rw [e, lintegral_biUnion_finset (fun a _ b _ hab => disjoint_left.2 fun x h1 h2 => hab ((show x.1 = a from h1).symm.trans h2)) fun m _ => measurableSet_size m]
  exact Finset.sum_congr rfl fun m _ => size_part m g

/-- **The exact law converges on the tests.** -/
theorem exact_tendsto (g2 : Smooth) (g3 : FreeWindow) (g4 : SlabLimit) [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ)
    (h0 : Φ.start = none) (hu : IsProbabilityMeasure (unitFans Φ)) {E : Finset S12.Address} {G : S12.PrimaryInput → ℝ≥0} (hG : Continuous G)
    (h1 : ∀ t, G t ≤ 1) (hE : ∀ t t', (∀ a ∈ E, t a = t' a) → G t = G t') :
    Tendsto (fun n : ℕ => ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw n (unitScale n)) atTop (𝓝 (∫⁻ q, G (eraseRoot (coreTree Φ q)) ∂unitFans Φ)) := by
  set J := ∫⁻ q, G (eraseRoot (coreTree Φ q)) ∂unitFans Φ with hJ
  have hJ1 : J ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun q => (by exact_mod_cast h1 _ : (G (eraseRoot (coreTree Φ q)) : ℝ≥0∞) ≤ 1)).trans ?_)
    simp
  refine (ENNReal.tendsto_nhds hJ1).2 fun ε hε => ?_
  by_cases ht : ε = ⊤
  · refine .of_forall fun n => ?_
    rw [ht]; simp
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e = ε := by
    have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
    refine ⟨ε.toReal / 3, by positivity, ?_⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [show ε.toReal / 3 + ε.toReal / 3 + ε.toReal / 3 = ε.toReal by ring, ENNReal.ofReal_toReal ht]
  have he0 : (0 : ℝ≥0∞) < ENNReal.ofReal e := ENNReal.ofReal_pos.2 he
  obtain ⟨δ₀, hδ₀, hsm⟩ := g2 E e he
  -- a window of small width
  have k1 := (ENNReal.tendsto_nhds hJ1).1 (g4 Ω Z T Φ h h0 G hG h1) _ he0
  have k2 := g4 Ω Z T Φ h h0 (fun _ => 1) continuous_const fun _ => le_rfl
  have k3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), (coreLaw Φ (slab Φ δ))⁻¹ * ∫⁻ q in slab Φ δ, ((1 : ℝ≥0) : ℝ≥0∞) ∂coreLaw Φ ∈ Ioi 0 := by
    refine k2.eventually (isOpen_Ioi.mem_nhds ?_)
    simp
  obtain ⟨δ, ⟨⟨k4, k5⟩, k6⟩, hδ, hδ'⟩ : ∃ δ : ℝ, _ ∧ 0 < δ ∧ δ < δ₀ :=
    ((k1.and k3).and (Ioo_mem_nhdsGT hδ₀)).exists.imp fun δ a => ⟨a.1, a.2.1, a.2.2⟩
  have hcp : IsProbabilityMeasure (coreLaw Φ) := by
    have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
    have s1 := P1699.fairBit_prob
    have s2 := P1361.mixedLength_prob
    unfold coreLaw pairFanLaw; infer_instance
  have hs0 : coreLaw Φ (slab Φ δ) ≠ 0 := by
    intro hz
    rw [Measure.restrict_eq_zero.2 hz] at k6
    simp at k6
  have w1 := g3 Ω Z T Φ h h0 δ hδ G hG h1
  have w2 := g3 Ω Z T Φ h h0 δ hδ (fun _ => 1) continuous_const fun _ => le_rfl
  have ec : ∫⁻ q in slab Φ δ, ((1 : ℝ≥0) : ℝ≥0∞) ∂coreLaw Φ = coreLaw Φ (slab Φ δ) := by simp
  rw [ec] at w2
  have hst : coreLaw Φ (slab Φ δ) ≠ ⊤ := measure_ne_top _ _
  have hiS : ∫⁻ q in slab Φ δ, G (eraseRoot (coreTree Φ q)) ∂coreLaw Φ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hst ((lintegral_mono fun q => (by exact_mod_cast h1 _ : (G (eraseRoot (coreTree Φ q)) : ℝ≥0∞) ≤ 1)).trans ?_)
    simp
  have w3 := ENNReal.Tendsto.mul (tendsto_inv_iff.2 w2) (.inr hiS) w1 (.inr (ENNReal.inv_ne_top.2 hs0))
  have hRt : (coreLaw Φ (slab Φ δ))⁻¹ * ∫⁻ q in slab Φ δ, G (eraseRoot (coreTree Φ q)) ∂coreLaw Φ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hs0) hiS
  have w4 := (ENNReal.tendsto_nhds hRt).1 w3 _ he0
  have w5 := w2.eventually (isOpen_ne.mem_nhds hs0)
  have mG : Measurable fun t => (G t : ℝ≥0∞) := hG.measurable.coe_nnreal_ennreal
  filter_upwards [hsm, w4, w5, w2.eventually (isOpen_ne.mem_nhds hst)] with n a1 ⟨a2, a3⟩ a4 a4'
  have hP0 : 0 < unitScale n := unitScale_pos n
  have p1 : IsProbabilityMeasure (pairLaw (unitScale n)) := pairLaw_prob hP0
  obtain ⟨S, hS, hsum⟩ := window_sum (P := unitScale n) n δ
  set I := ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw n (unitScale n) with hI
  set W := ∫⁻ x in window n δ, ((1 : ℝ≥0) : ℝ≥0∞) ∂pairLaw (unitScale n) with hW
  set V := ∫⁻ x in window n δ, G (eraseRoot (treeAt n x)) ∂pairLaw (unitScale n) with hV
  have hWs : W = ∑ m ∈ S, pairLaw (unitScale n) (sizeSet m) := by
    have e : W = pairLaw (unitScale n) (window n δ) := by rw [hW]; simp
    have hd := hsum fun _ => 1
    have e1 : ∀ m ∈ S, pairLaw (unitScale n) (sizeSet m) * ∫⁻ _, 1 ∂exactPalmLaw m (unitScale n) = pairLaw (unitScale n) (sizeSet m) := fun m _ => by
      rw [← size_part]; simp
    rw [Finset.sum_congr rfl e1] at hd
    rw [← hd, e]; simp
  have hin : ∀ m ∈ S, (m : ℝ) ≤ (1 + δ₀) * n := fun m hm =>
    (hS m hm).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have c1 : V ≤ W * (I + ENNReal.ofReal e) := by
    rw [hV, hsum, hWs, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => mul_le_mul_right (a1 m (hS m hm).1 (hin m hm) _ mG (fun t => by exact_mod_cast h1 t)
      fun t t' ht => by rw [hE t t' ht]).1 _
  have c2 : W * I ≤ V + W * ENNReal.ofReal e := by
    rw [hV, hsum, hWs, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [← mul_add]
    exact mul_le_mul_right (a1 m (hS m hm).1 (hin m hm) _ mG (fun t => by exact_mod_cast h1 t) fun t t' ht => by rw [hE t t' ht]).2 _
  have d1 : W⁻¹ * V ≤ I + ENNReal.ofReal e := by
    refine (mul_le_mul_right c1 _).trans_eq ?_
    rw [← mul_assoc, ENNReal.inv_mul_cancel a4 a4', one_mul]
  have d2 : I ≤ W⁻¹ * V + ENNReal.ofReal e := by
    have := mul_le_mul_right c2 W⁻¹
    rwa [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel a4 a4', one_mul, one_mul] at this
  constructor
  · rw [← he', tsub_le_iff_right]
    calc J ≤ _ + ENNReal.ofReal e := tsub_le_iff_right.1 k4
      _ ≤ (W⁻¹ * V + ENNReal.ofReal e) + ENNReal.ofReal e := by gcongr; exact tsub_le_iff_right.1 a2
      _ ≤ ((I + ENNReal.ofReal e) + ENNReal.ofReal e) + ENNReal.ofReal e := by gcongr
      _ = _ := by ring
  · rw [← he']
    calc I ≤ _ := d2
      _ ≤ (_ + ENNReal.ofReal e) + ENNReal.ofReal e := by gcongr
      _ ≤ ((J + ENNReal.ofReal e) + ENNReal.ofReal e) + ENNReal.ofReal e := by gcongr
      _ = _ := by ring

/-- Two laws of trees agree when they agree on the tests. -/
theorem tree_ext {μ ν : Measure S12.PrimaryInput} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (E : Finset S12.Address) (G : S12.PrimaryInput → ℝ≥0), Continuous G → (∀ t, G t ≤ 1) → (∀ t t', (∀ a ∈ E, t a = t' a) → G t = G t') →
      ∫⁻ t, G t ∂μ = ∫⁻ t, G t ∂ν) : μ = ν := by
  refine IsProjectiveLimit.unique (P := fun E : Finset S12.Address => ν.map E.restrict) (fun E => ?_) fun E => rfl
  have hR : Measurable (E.restrict (π := fun _ : S12.Address => Unit ⊕ S12.PrimaryNode)) := Finset.measurable_restrict E
  have p1 : IsProbabilityMeasure (μ.map E.restrict) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (ν.map E.restrict) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  let c : ℝ≥0 := nndist f 0 + 1
  have hc : c ≠ 0 := by positivity
  have hf : ∀ s, f s ≤ c := fun s => (BoundedContinuousFunction.NNReal.upper_bound f s).trans (le_add_of_nonneg_right zero_le_one)
  have mf : Measurable fun s => (f s : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hk := h E (fun t => c⁻¹ * f (E.restrict t)) (continuous_const.mul (f.continuous.comp (Finset.continuous_restrict E)))
    (fun t => by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc), mul_one]; exact hf _)
    fun t t' ht => by
      have : E.restrict t = E.restrict t' := funext fun a => ht a.1 a.2
      simp only [this]
  rw [lintegral_map mf hR, lintegral_map mf hR]
  simp only [ENNReal.coe_mul] at hk
  rw [lintegral_const_mul _ (show Measurable fun t : S12.PrimaryInput => (f (E.restrict t) : ℝ≥0∞) from mf.comp hR), lintegral_const_mul _ (show Measurable fun t : S12.PrimaryInput => (f (E.restrict t) : ℝ≥0∞) from mf.comp hR)] at hk
  exact (ENNReal.mul_right_inj (by simpa using hc) ENNReal.coe_ne_top).1 hk

/-- **The law of the limit tree** from the three limits. -/
theorem TreeLaw_of (g2 : Smooth) (g3 : FreeWindow) (g4 : SlabLimit) (gu : H23.Gap3) : TreeLaw := by
  intro Ω Z Y _ _ _ _ _ _ T Φ h h0 n law x t hn hp hx ht hconv
  have hu := (gu Ω Z T Φ h h0).1
  have pu := hu.prob
  have hm : AEMeasurable (coreTree Φ) (unitFans Φ) := tree_unit hu h
  refine ⟨hm, ?_⟩
  have me : Measurable eraseRoot := eraseRoot_continuous.measurable
  have q1 : IsProbabilityMeasure (law.map fun y => eraseRoot (t y)) := (Measure.isProbabilityMeasure_map_iff (me.comp ht).aemeasurable).2 inferInstance
  have q2 : IsProbabilityMeasure ((unitFans Φ).map fun q => eraseRoot (coreTree Φ q)) := (Measure.isProbabilityMeasure_map_iff (me.comp_aemeasurable hm)).2 inferInstance
  have key : law.map (fun y => eraseRoot (t y)) = (unitFans Φ).map fun q => eraseRoot (coreTree Φ q) := by
    refine tree_ext fun E G hG h1 hE => ?_
    have mG : Measurable fun t => (G t : ℝ≥0∞) := hG.measurable.coe_nnreal_ennreal
    rw [lintegral_map mG (show Measurable fun y => eraseRoot (t y) from me.comp ht),
      lintegral_map' mG.aemeasurable (show AEMeasurable (fun q => eraseRoot (coreTree Φ q)) (unitFans Φ) from me.comp_aemeasurable hm)]
    have a1 := (exact_tendsto g2 g3 g4 h h0 pu hG h1 hE).comp hn
    refine tendsto_nhds_unique ?_ a1
    have mj : ∀ j, Measurable fun y => (G (eraseRoot (treeAt (n j) (x j y))) : ℝ≥0∞) := fun j =>
      mG.comp (me.comp ((treeAt_measurable (n j)).comp (hx j).1))
    have a2 : Tendsto (fun j => ∫⁻ y, (G (eraseRoot (treeAt (n j) (x j y))) : ℝ≥0∞) ∂law) atTop (𝓝 (∫⁻ y, G (eraseRoot (t y)) ∂law)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) mj (fun j => ae_of_all _ fun y => ENNReal.coe_le_one_iff.2 (h1 (eraseRoot (treeAt (n j) (x j y))))) (by simp) ?_
      filter_upwards [hconv] with y hy
      exact (ENNReal.continuous_coe.comp (hG.comp eraseRoot_continuous)).continuousAt.tendsto.comp (tendsto_pi_nhds.2 hy)
    refine a2.congr fun j => ?_
    simp only [Function.comp]
    rw [← (hx j).2, lintegral_map (show Measurable fun x => (G (eraseRoot (treeAt (n j) x)) : ℝ≥0∞) from mG.comp (me.comp (treeAt_measurable (n j)))) (hx j).1]
  have pull : ∀ {p : PalmSample → Prop}, (∀ P, ∀ᵐ z ∂pairLaw P, p z) → ∀ᵐ y ∂law, ∀ j, p (x j y) := fun hp => ae_all_iff.2 fun j => by
    have b1 := (P1164.exact_ac_pair (n j) (unitScale_pos (n j))).ae_le (hp (unitScale (n j)))
    rw [← (hx j).2] at b1
    exact ae_of_ae_map (hx j).1.aemeasurable b1
  have hsize : ∀ᵐ y ∂law, ∀ j, (x j y).1 = n j := ae_all_iff.2 fun j => by
    have b1 := exact_size (n j) (unitScale (n j))
    rw [← (hx j).2] at b1
    exact ae_of_ae_map (hx j).1.aemeasurable b1
  have r1 : (fun y => restoreRoot (eraseRoot (t y))) =ᵐ[law] t := by
    filter_upwards [hconv, hsize, pull P1161.sphere_split, pull P1161.window_perimeters, pull (P505.pairLaw_cut P505.ring_law)] with y c1 c2 c3 c4 c5
    exact restore_erase (total_one hn c2 c1 c5 c3 c4)
  have r2 : (fun q => restoreRoot (eraseRoot (coreTree Φ q))) =ᵐ[unitFans Φ] coreTree Φ := by
    filter_upwards [hu.area] with q hq
    exact restore_erase (core_total h0 hq)
  rw [← Measure.map_congr r1, ← Measure.map_congr r2]
  have b := congrArg (Measure.map restoreRoot) key
  rw [Measure.map_map restoreRoot_measurable (show Measurable fun y => eraseRoot (t y) from me.comp ht),
    AEMeasurable.map_map_of_aemeasurable restoreRoot_measurable.aemeasurable
      (show AEMeasurable (fun q => eraseRoot (coreTree Φ q)) (unitFans Φ) from me.comp_aemeasurable hm)] at b
  exact b

end CriticalFK.P1906
#print axioms CriticalFK.P1906.TreeLaw_of
