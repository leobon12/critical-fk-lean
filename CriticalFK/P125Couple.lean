import CriticalFK.P125CoupleId
import MoT.S06P6A

/-! P125. **The coupling.** On one space live a normalized plane field `η` and a second one `g` such that,
in a window `V` compactly inside a window `B` of the upper half disk, the even part of `η` is `g` plus a
continuous function with all exponential moments. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125

theorem exists_couple {B V : Window} (hd : Disjoint (B : Set ℂ) (mir B))
    (hb : Bornology.IsBounded ((B ⊔ mir B : Window) : Set ℂ)) (h0 : circ ((B ⊔ mir B : Window) : Set ℂ) = 0)
    {K : Set ℂ} (hK : IsCompact K) (hVK : (V : Set ℂ) ⊆ K) (hKB : K ⊆ (B : Set ℂ))
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {η : X → PlaneField} (hη : IsNormalizedWPGFF η P) :
    ∃ q : Measure (X × PlaneField), IsProbabilityMeasure q ∧ q.map Prod.fst = P ∧ q.map Prod.snd = wp ∧
      ∃ f : X × PlaneField → C(ℂ, ℝ), Measurable f ∧
        (∀ᵐ ω ∂q, evenFld V (η ω.1) = restrictField V (ω.2 + ofCont (f ω))) ∧
        ∀ k : ℝ, 0 < k → ∫⁻ ω, env k (f ω) ∂q ≠ ⊤ := by
  let W : Window := B ⊔ mir B
  have hBW : B ≤ W := le_sup_left
  have hVB : V ≤ B := fun z hz => hKB (hVK hz)
  have hsW := star_both B
  obtain ⟨Z, H, hZ, hH, hzb, hae, htail⟩ := exists_split (W := W) hb h0
  have hlaw : P.map η = wp := by
    rw [CircleAvg.map_eq_of_isNormalizedWPGFF hη wp_norm, Measure.map_id]
  have hηm : Measurable η := hη.1.measurable
  -- the two local fields and their gluing
  let g₁ : X → Fld B := fun x => evenFld B (restrictField W (Z (η x)))
  let g₂ : PlaneField → Fld B := fun h => restrictField B (restrictField W (Z h))
  have hrW : Measurable (restrictField W : PlaneField → Fld W) := Lib.N2_3R.measurable_restrictField le_top
  have m₀ : Measurable fun h : PlaneField => evenFld B (restrictField W (Z h)) :=
    (measurable_evenFld hsW hBW).comp (hrW.comp hZ)
  have m₁ : Measurable g₁ := m₀.comp hηm
  have m₂ : Measurable g₂ := (Lib.N2_3R.measurable_restrictField hBW).comp (hrW.comp hZ)
  have hsd : IsOpen ((W : Set ℂ) \ B) := by
    have : (W : Set ℂ) \ B = (mir B : Set ℂ) := by
      ext z
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
      · exact fun h => ⟨Or.inr h, fun h' => Set.disjoint_left.1 hd h' h⟩
    rw [this]; exact (mir B).isOpen
  have e₁₂ : P.map g₁ = wp.map g₂ := by
    have h1 : P.map g₁ = wp.map fun h => evenFld B (restrictField W (Z h)) := by
      rw [← hlaw, Measure.map_map m₀ hηm]; rfl
    rw [h1]
    exact (even_zb hd hb hzb).map_eq (S03A9A.comp_zb' hBW hsd hzb)
  have md : Measurable fun u : Fld B => (u, u) := measurable_id.prodMk measurable_id
  have : IsProbabilityMeasure (P.map g₁) := (Measure.isProbabilityMeasure_map_iff m₁.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((P.map g₁).map fun u => (u, u)) :=
    (Measure.isProbabilityMeasure_map_iff md.aemeasurable).2 inferInstance
  obtain ⟨q, hq, q₁, q₂, q₃⟩ := S06P6.exists_glue (P := P) (R := wp) m₁ m₂ (l := (P.map g₁).map fun u => (u, u))
    (by rw [Measure.map_map measurable_fst md]; exact Measure.map_id)
    (by rw [Measure.map_map measurable_snd md]; exact Measure.map_id.trans e₁₂)
  have hglue : ∀ᵐ ω ∂q, g₁ ω.1 = g₂ ω.2 := by
    refine ae_of_ae_map (f := Prod.map g₁ g₂) (m₁.prodMap m₂).aemeasurable (p := fun u : Fld B × Fld B => u.1 = u.2) ?_
    rw [q₃]
    exact (ae_map_iff md.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2
      (Eventually.of_forall fun _ => rfl)
  have ae₁ : ∀ {p : PlaneField → Prop}, (∀ᵐ h ∂wp, p h) → ∀ᵐ ω ∂q, p (η ω.1) := fun {p} h => by
    refine ae_of_ae_map (f := fun ω : X × PlaneField => η ω.1) (hηm.comp measurable_fst).aemeasurable ?_
    rw [show (fun ω : X × PlaneField => η ω.1) = η ∘ Prod.fst from rfl, ← Measure.map_map hηm measurable_fst, q₁, hlaw]
    exact h
  have ae₂ : ∀ {p : PlaneField → Prop}, (∀ᵐ h ∂wp, p h) → ∀ᵐ ω ∂q, p ω.2 := fun {p} h =>
    ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (by rw [q₂]; exact h)
  have le₁ : ∀ S : Set PlaneField, q {ω | η ω.1 ∈ S} ≤ wp S := fun S => by
    refine (Measure.le_map_apply (f := fun ω : X × PlaneField => η ω.1) (hηm.comp measurable_fst).aemeasurable S).trans ?_
    rw [show (fun ω : X × PlaneField => η ω.1) = η ∘ Prod.fst from rfl, ← Measure.map_map hηm measurable_fst, q₁, hlaw]
  have le₂ : ∀ S : Set PlaneField, q {ω | ω.2 ∈ S} ≤ wp S := fun S =>
    (Measure.le_map_apply (f := Prod.snd) measurable_snd.aemeasurable S).trans (by rw [q₂])
  -- the cutoff
  obtain ⟨K₂, hK₂, hKi, hK₂B⟩ := exists_compact_between hK B.isOpen hKB
  obtain ⟨χ, hχ1, hχ0, -, hχ⟩ := exists_continuous_one_zero_of_isCompact hK (isOpen_interior (s := K₂)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKi)
  have hχK : ∀ z ∉ K₂, χ z = 0 := fun z hz => hχ0 fun h => hz (interior_subset h)
  let u : X × PlaneField → ℂ → ℝ := fun ω z =>
    (√2)⁻¹ * (H (η ω.1, z) + H (η ω.1, star z)) - H (ω.2, z)
  have hum : ∀ z, Measurable fun ω => u ω z := fun z =>
    (((hH.comp ((hηm.comp measurable_fst).prodMk measurable_const)).add
      (hH.comp ((hηm.comp measurable_fst).prodMk measurable_const))).const_mul _).sub
        (hH.comp (measurable_snd.prodMk measurable_const))
  have hgood : ∀ᵐ ω ∂q, Continuous fun z => χ z * u ω z := by
    filter_upwards [ae₁ hae, ae₂ hae] with ω h1 h2
    refine cut_continuous B.isOpen hK₂.isClosed hK₂B χ.continuous hχK ?_
    refine ContinuousOn.sub (continuousOn_const.mul (ContinuousOn.add (h1.1.mono hBW) ?_)) (h2.1.mono hBW)
    exact h1.1.comp continuous_star.continuousOn fun z hz => hsW (hBW hz)
  let G : Set (X × PlaneField) := (toMeasurable q {ω | Continuous fun z => χ z * u ω z}ᶜ)ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGq : ∀ᵐ ω ∂q, ω ∈ G := by
    rw [ae_iff]
    show q Gᶜ = 0
    rw [compl_compl, measure_toMeasurable]; exact hgood
  have hGc : ∀ ω ∈ G, Continuous fun z => χ z * u ω z := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  let f : X × PlaneField → C(ℂ, ℝ) := fun ω => if h : ω ∈ G then ⟨_, hGc ω h⟩ else 0
  have hf : ∀ ω ∈ G, ∀ z, f ω z = χ z * u ω z := fun ω h z => by simp only [f, dite_eq_left h]; rfl
  have hf0 : ∀ ω ∉ G, ∀ z, f ω z = 0 := fun ω h z => by simp only [f, dite_eq_right h]; rfl
  refine ⟨q, hq, q₁, q₂, f, ?_, ?_, fun k hk => ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
    have : (fun ω => f ω z) = G.indicator fun ω => χ z * u ω z := by
      funext ω
      by_cases h : ω ∈ G
      · rw [indicator_of_mem h, hf ω h]
      · rw [indicator_of_notMem h, hf0 ω h]
    rw [this]
    exact ((hum z).const_mul _).indicator hGm
  · filter_upwards [ae₁ hae, ae₂ hae, hglue, hGq] with ω h1 h2 h3 h4
    refine couple_id hVB h1.1 h2.1 h1.2 h2.2 h3 fun z hz => ?_
    rw [hf ω h4, hχ1 (hVK hz)]
    simp only [u, Pi.one_apply, one_mul]
  · let K₃ : Set ℂ := K₂ ∪ star '' K₂
    have hK₃ : IsCompact K₃ := hK₂.union (hK₂.image continuous_star)
    have hK₃W : K₃ ⊆ (W : Set ℂ) := by
      rintro z (h | ⟨w, h, rfl⟩)
      · exact hBW (hK₂B h)
      · exact hsW (hBW (hK₂B h))
    obtain ⟨a₀, a₁, ha, ht⟩ := htail K₃ hK₃ hK₃W
    refine env_moment (a := 2 * max a₀ 0) (b := a₁ / 9) (by positivity) (fun A hA => ?_) hk
    have hsub : {ω | ∃ z, A < |f ω z|} ⊆ {ω | η ω.1 ∈ {h | ∃ z ∈ K₃, A / 3 < |H (h, z)|}} ∪
        {ω | ω.2 ∈ {h | ∃ z ∈ K₃, A / 3 < |H (h, z)|}} := by
      rintro ω ⟨z, hz⟩
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn
      obtain ⟨n1, n2⟩ := hn
      by_cases h4 : ω ∈ G
      · rw [hf ω h4] at hz
        by_cases h5 : z ∈ K₂
        · have b1 := n1 z (Or.inl h5)
          have b2 := n1 (star z) (Or.inr ⟨z, h5, rfl⟩)
          have b3 := n2 z (Or.inl h5)
          have s1 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
          have s0 : 0 ≤ (√2)⁻¹ := by positivity
          obtain ⟨c0, c1⟩ := hχ z
          have b4 : |u ω z| ≤ A := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_nonneg s0]
            have := abs_add_le (H (η ω.1, z)) (H (η ω.1, star z))
            have := mul_le_of_le_one_left (abs_nonneg (H (η ω.1, z) + H (η ω.1, star z))) s1
            linarith
          rw [abs_mul, abs_of_nonneg c0] at hz
          have := mul_le_of_le_one_left (abs_nonneg (u ω z)) c1
          linarith
        · rw [hχK z h5, zero_mul, abs_zero] at hz; linarith
      · rw [hf0 ω h4, abs_zero] at hz; linarith
    have h9 : ∀ x : ℝ, -a₁ * (A / 3) ^ 2 = -(a₁ / 9) * A ^ 2 := fun _ => by ring
    have hb' := ht (A / 3) (by positivity)
    rw [h9 0] at hb'
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ((le₁ _).trans hb') ((le₂ _).trans hb')).trans ?_))
    have hm : a₀ * Real.exp (-(a₁ / 9) * A ^ 2) ≤ max a₀ 0 * Real.exp (-(a₁ / 9) * A ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    refine (add_le_add (ENNReal.ofReal_le_ofReal hm) (ENNReal.ofReal_le_ofReal hm)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

end CriticalFK.P125
