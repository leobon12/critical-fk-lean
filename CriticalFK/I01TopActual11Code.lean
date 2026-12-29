import CriticalFK.I01StatementsActual11Code

/-! `CodeDomination_actual` from its three parts by the union bound over tags, numbers,
codes and exact choices (pp.199, 210). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01.TopActual11Code

theorem sample_measurable (p H : ℕ) : Measurable
    (fun z : (S03.Disk p × (ℕ → Bool)) × (Fin H → S08.RawMove) =>
      (⟨p, (z.1.1, List.ofFn (fun i : Fin (S03.diskLoops z.1.1) => z.1.2 i)),
        List.ofFn z.2⟩ : FiniteBalancedSample)) := by
  refine measurable_from_prod_countable_left fun y => ?_
  refine measurable_from_prod_countable_right fun D => ?_
  have h : Measurable fun ω : ℕ → Bool => fun i : Fin (S03.diskLoops D) => ω i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  exact (Measurable.of_discrete (f := fun x : Fin (S03.diskLoops D) → Bool =>
    (⟨p, (D, List.ofFn x), List.ofFn y⟩ : FiniteBalancedSample))).comp h

theorem main_size (hp : HelperProbability) (d p : ℕ) :
    ((helperLaw d p).prod Measure.count)
      {x : HelperSample × (Fin d → ℤ) | x.1.main.1 ≠ p} = 0 := by
  have h1 : helperLaw d p {x | x.main.1 ≠ p} = 0 := by
    have h : (helperLaw d p).map HelperSample.main {z : FiniteBalancedSample | z.1 ≠ p} =
        finiteBalancedLaw p {z | z.1 ≠ p} := by rw [(hp d p).2]
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at h
    refine h.trans ?_
    unfold finiteBalancedLaw
    rw [Measure.map_apply (sample_measurable p _) MeasurableSet.of_discrete]
    simp
  have h2 : {x : HelperSample × (Fin d → ℤ) | x.1.main.1 ≠ p} =
      {x : HelperSample | x.main.1 ≠ p} ×ˢ univ := by ext x; simp
  rw [h2, Measure.prod_prod, h1, zero_mul]

theorem fiber_sum {I : Type*} (S : Finset I) (t : I → ℕ) (g : I → ℝ≥0∞) :
    ∑' v : ℕ, ∑ c ∈ S.filter (fun c => t c = v), g c = ∑ c ∈ S, g c := by
  simp only [Finset.sum_filter]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact Finset.sum_congr rfl fun c _ => by simp

theorem totalMass_eq {d : ℕ} (f : AddressFrame d) (lambda A a Cp Cs : ℝ) (C₁ : ℝ≥0∞) :
    C₁ * f.totalMass lambda A a Cp Cs = ∑ w ∈ Finset.univ.filter f.Proper, ∑' δ : ℕ × ℕ × ℕ,
      ∑ q ∈ (f.family w δ).keep 0, ∑ i,
        C₁ * (shiftedMass ((f.family w δ).plan 0 q i) f.offset A a *
          S21.auxiliaryBound lambda (Real.log (f.family w δ).R) Cp Cs
            ((f.family w δ).auxiliary 0 q i).entries ((f.family w δ).auxiliary 0 q i).K) := by
  unfold AddressFrame.totalMass countMassAt
  simp only [fiber_sum, massAt, Finset.mul_sum, ← ENNReal.tsum_mul_left]

theorem CodeDomination_actual_of (hx : CodeExtraction_actual) (ho : BinOverflow_actual)
    (hc : ChargedCode_actual) (hp : HelperProbability) : CodeDomination_actual := by
  intro C c₀ hC hc₀
  obtain ⟨A,a,hA,ha,hx⟩ := hx C c₀ hC hc₀
  refine ⟨A,a,hA,ha,?_⟩
  intro ξ e B Cb aPlus bMinus hB he h1 h2 h3 hCb lambda θ β hs
  obtain ⟨Cshell,hCs,hc⟩ :=
    hc C c₀ A a hC hc₀ hA ha ξ e B Cb aPlus bMinus hB he h1 h2 h3 hCb lambda θ β hs
  refine ⟨Cshell,hCs,fun d hd => ?_⟩
  obtain ⟨R1,hR1,hx⟩ := hx ξ e B Cb aPlus bMinus hB he h1 h2 h3 hCb d hd
  obtain ⟨R2,-,ho⟩ := ho ξ e B Cb aPlus bMinus hB he h1 h2 h3 hCb d hd
  obtain ⟨R3,-,hc⟩ := hc d hd
  refine ⟨max R1 (max R2 R3), hR1.trans (le_max_left _ _), fun R hR => ?_⟩
  obtain ⟨Cpath,C₁,hC₁,hc⟩ := hc R (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  refine ⟨Cpath,C₁,hC₁,?_⟩
  intro tolerance base slope ht h c s K η α hs1 hs2 hs3 hs4 A₀
  filter_upwards [hx R ((le_max_left _ _).trans hR) tolerance base slope ht h s K η α hs1 hs2 hs3 hs4,
    ho R (((le_max_left _ _).trans (le_max_right _ _)).trans hR) A₀ tolerance base slope ht h
      s K η α hs1 hs2 hs3 hs4,
    hc tolerance base slope ht h s K η α hs1 hs2 hs3 hs4] with n hx ho hc
  intro interval φ hφ U hU f
  have hx := hx interval φ hφ U hU
  have ho := ho interval φ hφ U hU
  have hc := hc interval φ hφ U hU
  rw [totalMass_eq]
  have hsub : retainedEvent c (s n) f C c₀ (α n) ⊆
      {x : HelperSample × (Fin d → ℤ) | x.1.main.1 ≠ (s n).p} ∪ (f.overflowEvent ∪
        ⋃ w ∈ Finset.univ.filter f.Proper, ⋃ δ : ℕ × ℕ × ℕ, ⋃ q ∈ (f.family w δ).keep 0,
          ⋃ i, f.chargedEvent w (actualWitness c (s n)) C c₀ (α n) A a δ q i) := by
    intro x hr
    by_cases hm : x.1.main.1 = (s n).p
    · rcases hx x hr hm with h | ⟨w,hw,δ,q,hq,i,hi⟩
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ?_)
        simp only [mem_iUnion]
        exact ⟨w,Finset.mem_filter.2 ⟨Finset.mem_univ _,hw⟩,δ,q,hq,i,hi⟩
    · exact Or.inl hm
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hz := main_size hp d (s n).p
  have hmain : ((helperLaw d (s n).p).prod Measure.count)
      (⋃ w ∈ Finset.univ.filter f.Proper, ⋃ δ : ℕ × ℕ × ℕ, ⋃ q ∈ (f.family w δ).keep 0,
        ⋃ i, f.chargedEvent w (actualWitness c (s n)) C c₀ (α n) A a δ q i) ≤
      ∑ w ∈ Finset.univ.filter f.Proper, ∑' δ : ℕ × ℕ × ℕ,
        ∑ q ∈ (f.family w δ).keep 0, ∑ i,
          C₁ * (shiftedMass ((f.family w δ).plan 0 q i) f.offset A a *
            S21.auxiliaryBound lambda (Real.log (f.family w δ).R) Cpath Cshell
              ((f.family w δ).auxiliary 0 q i).entries ((f.family w δ).auxiliary 0 q i).K) := by
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun δ => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun i _ => hc w (Finset.mem_filter.1 hw).2 δ q hq i
  refine (add_le_add hz.le ((measure_union_le _ _).trans (add_le_add ho hmain))).trans ?_
  rw [zero_add, add_comm]

end CriticalFK.I01.TopActual11Code
