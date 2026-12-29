import CriticalFK.P192Step
import CriticalFK.P192Window
import CriticalFK.P189Length
import CriticalFK.P170CutLaw
import CriticalFK.S02StatementsFinal

/-! P192: the marking kernel of the limiting sphere, and the almost sure facts about its loops. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

def limMark (y : SphereSample) : Measure SphereMarked :=
  ((S08.loopCounting y.1.2).prod S08.fairSide).map (fun p => (y, p))

theorem sphereMarkedLaw_eq : sphereMarkedLaw = sphereSamplingLaw.bind limMark := rfl

theorem measurable_limMark : Measurable limMark := P189.marking_measurable

theorem counting_apply {Γ : LoopCollection} {T : Set Loop} (hT : MeasurableSet T)
    (hf : {i : Occurrence Γ | occurrenceLoop i ∈ T}.Finite) :
    S08.loopCounting Γ T = ({i : Occurrence Γ | occurrenceLoop i ∈ T}.ncard : ℝ≥0∞) := by
  rw [S08.loopCounting, Measure.sum_apply _ hT]
  rw [tsum_eq_sum (s := hf.toFinset) (fun i hi => by
    rw [Measure.dirac_apply' _ hT, indicator_of_notMem
      (show occurrenceLoop i ∉ T from fun h => hi (hf.mem_toFinset.2 h))])]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [Measure.dirac_apply' _ hT, indicator_of_mem
      (show occurrenceLoop i ∈ T from hf.mem_toFinset.1 hi)]; rfl :
      ∀ i ∈ hf.toFinset, Measure.dirac (occurrenceLoop i) T = 1)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hf]

/-- A measurable event of sample and loop, for the marked law. -/
theorem limMark_apply (y : SphereSample) {T : Set (SphereSample × Loop)} (hT : MeasurableSet T) :
    limMark y {z | (z.1, z.2.1) ∈ T} = S08.loopCounting y.1.2 {η | (y, η) ∈ T} := by
  have hm : Measurable (fun z : SphereMarked => (z.1, z.2.1)) := by fun_prop
  have h1 : MeasurableSet {η | (y, η) ∈ T} := measurable_prodMk_left hT
  refine (Measure.map_apply measurable_prodMk_left (hm hT)).trans ?_
  have : (fun p : Loop × Bool => (y, p)) ⁻¹' ((fun z : SphereMarked => (z.1, z.2.1)) ⁻¹' T) =
      {η | (y, η) ∈ T} ×ˢ univ := by
    ext p; simp
  change ((S08.loopCounting y.1.2).prod S08.fairSide)
    ((fun p : Loop × Bool => (y, p)) ⁻¹' ((fun z : SphereMarked => (z.1, z.2.1)) ⁻¹' T)) = _
  rw [this, Measure.prod_prod, measure_univ, mul_one]

theorem limMark_fibre (y : SphereSample) : ∀ᵐ z ∂limMark y, z.1 = y := by
  have hm : MeasurableSet {z : SphereMarked | z.1 = y} := measurable_fst (measurableSet_singleton y)
  exact (ae_map_iff measurable_prodMk_left.aemeasurable hm).2 (ae_of_all _ fun _ => rfl)

/-- From the marked loop to all loops. -/
theorem loops_of_marked {G : SphereSample → Loop → Prop}
    (h : ∀ᵐ z ∂sphereMarkedLaw, G z.1 z.2.1) :
    ∀ᵐ y ∂sphereSamplingLaw, ∀ i : Occurrence y.1.2, G y (occurrenceLoop i) := by
  rw [sphereMarkedLaw_eq] at h
  filter_upwards [Measure.ae_ae_of_ae_bind measurable_limMark.aemeasurable h] with y hy
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_prodMk_left.aemeasurable hy)
  refine (P189.ae_counting (p := fun η => G y η)).1 (h2.mono fun η hη => ?_)
  obtain ⟨b, hb⟩ := hη.exists
  exact hb

/-- The marked loop is one of the loops of the sample. -/
theorem marked_is_loop : ∀ᵐ z ∂sphereMarkedLaw, ∃ i : Occurrence z.1.1.2, occurrenceLoop i = z.2.1 := by
  have : PolishSpace Loop := loop_polish
  let κ : Kernel (SphereSample × Loop) Loop :=
    P170.countingKernel.comap (fun z => z.1.1.2) (measurable_fst.fst.snd)
  have hT : MeasurableSet {q : (SphereSample × Loop) × Loop | q.2 = q.1.2} :=
    measurableSet_eq_fun measurable_snd measurable_fst.snd
  have hm : Measurable (fun z : SphereSample × Loop => κ z {η | η = z.2}) :=
    Kernel.measurable_kernel_prodMk_left hT
  let N : Set SphereMarked := {z | κ (z.1, z.2.1) {η | η = z.2.1} = 0}
  have hN : MeasurableSet N :=
    (hm.comp (show Measurable (fun z : SphereMarked => (z.1, z.2.1)) by fun_prop))
      (measurableSet_singleton 0)
  have hz (Γ : LoopCollection) (i : Occurrence Γ) :
      S08.loopCounting Γ {η | η = occurrenceLoop i} ≠ 0 := by
    intro h0
    have h1 : ∀ᵐ η ∂S08.loopCounting Γ, η ≠ occurrenceLoop i := by
      rw [ae_iff]; simpa using h0
    exact P189.ae_counting.1 h1 i rfl
  rw [sphereMarkedLaw_eq]
  refine P189.ae_bind measurable_limMark.aemeasurable hN (fun z hz' => ?_) (ae_of_all _ fun y => ?_)
  · by_contra hc
    push Not at hc
    apply hz'
    have h1 : ∀ᵐ η ∂S08.loopCounting z.1.1.2, η ≠ z.2.1 := P189.ae_counting.2 hc
    rw [ae_iff] at h1
    simp only [ne_eq, not_not] at h1
    exact h1
  · change limMark y N = 0
    rw [limMark, Measure.map_apply measurable_prodMk_left hN]
    have h1 : ∀ᵐ p ∂(S08.loopCounting y.1.2).prod S08.fairSide,
        S08.loopCounting y.1.2 {η | η = p.1} ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae
        ((P189.ae_counting (p := fun ζ => S08.loopCounting y.1.2 {η | η = ζ} ≠ 0)).2 (hz y.1.2))
    rw [ae_iff] at h1
    simp only [ne_eq, not_not] at h1
    exact h1

/-- An almost sure property of the sample holds for the marked sample. -/
theorem marked_of_sample {P : SphereSample → Prop} (h : ∀ᵐ y ∂sphereSamplingLaw, P y) :
    ∀ᵐ z ∂sphereMarkedLaw, P z.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [sphereMarkedLaw_eq]
  refine P189.ae_bind measurable_limMark.aemeasurable (N := Prod.fst ⁻¹' N) (measurable_fst hNm)
    (fun z hz => by by_contra hc; exact hz (hN hc)) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with y hy
  refine measure_eq_zero_iff_ae_notMem.2 ((limMark_fibre y).mono fun z hz => ?_)
  change z.1 ∉ N
  rwa [hz]

/-- Both sides of every loop have positive area with sum one. -/
theorem loops_two_sided (h : CriticalFK.S08.P5_9) : ∀ᵐ y ∂sphereSamplingLaw,
    ∀ i : Occurrence y.1.2, P170.TwoSided (y.1.1, occurrenceLoop i, false) ∨
      P170.TwoSided (y.1.1, occurrenceLoop i, true) := by
  let P : Measure ST2.State := (ST2.Pcrit : Measure ST2.State)
  let ν : Measure LoopCollection := (cle4Law : Measure LoopCollection)
  refine P189.all_loops (P := P) (ν := ν)
    (G := fun s => P170.TwoSided (s.1, s.2, false) ∨ P170.TwoSided (s.1, s.2, true)) ?_
  by_cases h0 : S08.decoratedLoopPalm P ν = 0
  · rw [h0]; simp
  have h1 := (P170.cut_law (by norm_num [S04.shape]) h.1 h0).2
  rw [P170.loopPalm_eq] at h1
  filter_upwards [ae_of_ae_map P170.measurable_forget.aemeasurable h1] with x hx
  obtain ⟨s, Γ, η, b⟩ := x
  cases b
  · exact Or.inl hx
  · exact Or.inr hx

theorem two_sided_facts {s : ST2.State} {η : Loop}
    (h : P170.TwoSided (s, η, false) ∨ P170.TwoSided (s, η, true)) :
    OnePoint.infty ∉ η.trace ∧ (s.2 : Measure ST3.Sphere) η.trace = 0 ∧
      ∀ b, 0 < (s.2 : Measure ST3.Sphere) (S08.sideDomain η b) := by
  let m : Measure ST3.Sphere := (s.2 : Measure ST3.Sphere)
  have h1 : 0 < (m (S08.sideDomain η false)).toReal ∧ 0 < (m (S08.sideDomain η true)).toReal ∧
      (m (S08.sideDomain η false)).toReal + (m (S08.sideDomain η true)).toReal = 1 := by
    rcases h with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩
    · have c' : (m (S08.sideDomain η true)).toReal = 1 - (m (S08.sideDomain η false)).toReal := c
      have a' : 0 < (m (S08.sideDomain η false)).toReal := a
      have b' : (m (S08.sideDomain η false)).toReal < 1 := b
      exact ⟨a', by linarith, by linarith⟩
    · have c' : (m (S08.sideDomain η false)).toReal = 1 - (m (S08.sideDomain η true)).toReal := c
      have a' : 0 < (m (S08.sideDomain η true)).toReal := a
      have b' : (m (S08.sideDomain η true)).toReal < 1 := b
      exact ⟨by linarith, a', by linarith⟩
  have hinf : OnePoint.infty ∉ η.trace := by
    intro hc
    have : S08.sideDomain η true = ∅ :=
      connectedComponentIn_eq_empty (F := η.traceᶜ) (fun hn => hn hc)
    rw [this] at h1
    simp at h1
  have ht : MeasurableSet η.trace := (P170.trace_isClosed η).measurableSet
  have ho : MeasurableSet (S08.sideDomain η true) := by
    exact ((P170.trace_isClosed η).isOpen_compl.connectedComponentIn).measurableSet
  have hi : MeasurableSet (S08.sideDomain η false) := by
    exact (ht.union ho).compl
  refine ⟨hinf, ?_, fun b => ?_⟩
  · have hd1 : Disjoint η.trace (S08.sideDomain η false ∪ S08.sideDomain η true) :=
      (disjoint_union_right.2 ⟨Set.disjoint_right.2 fun x hx => side_subset η false hx,
        Set.disjoint_right.2 fun x hx => side_subset η true hx⟩)
    have h2 : m η.trace + (m (S08.sideDomain η false) + m (S08.sideDomain η true)) ≤ 1 := by
      rw [← measure_union (show Disjoint (S08.sideDomain η false) (S08.sideDomain η true) from
        sides_disjoint η false) ho, ← measure_union hd1 (hi.union ho)]
      exact prob_le_one
    have h3 : m (S08.sideDomain η false) + m (S08.sideDomain η true) = 1 := by
      rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact h1.2.2
    rw [h3] at h2
    by_contra h0
    have h4 := ENNReal.lt_add_right ENNReal.one_ne_top h0
    rw [add_comm] at h4
    exact absurd h2 (not_le.2 h4)
  · cases b
    · exact (ENNReal.toReal_pos_iff.1 h1.1).1
    · exact (ENNReal.toReal_pos_iff.1 h1.2.1).1

/-- The first almost sure package. -/
theorem goodSphere_ae (h1 : CriticalFK.S02.T1_1) (h2 : CriticalFK.S08.P5_9) :
    ∀ᵐ y ∂sphereSamplingLaw, GoodSphere y ∧ Nonempty (Occurrence y.1.2) ∧
      ∀ i : Occurrence y.1.2, ∀ b,
        0 < (y.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) b) := by
  obtain ⟨A, hA⟩ := h1.1.1.area
  obtain ⟨-, -, -, hsimple, hempty⟩ := h1.2.1
  let P : Measure ST2.State := (ST2.Pcrit : Measure ST2.State)
  let ν : Measure LoopCollection := (cle4Law : Measure LoopCollection)
  have hstate : ∀ᵐ s ∂P, (∀ z, (s.2 : Measure ST3.Sphere) {z} = 0) ∧
      ∀ U : Set ST3.Sphere, IsOpen U → U.Nonempty → 0 < (s.2 : Measure ST3.Sphere) U := by
    filter_upwards [hA.equals_nu, hA.no_atoms, hA.full_support] with s a b c
    rw [a] at b c
    exact ⟨b, c⟩
  have hcle : ∀ᵐ Γ ∂ν, Γ.IsSimpleDisjoint ∧ Nonempty (Occurrence Γ) := by
    filter_upwards [hsimple, measure_eq_zero_iff_ae_notMem.1 hempty] with Γ a b
    refine ⟨a, ?_⟩
    by_contra hc
    apply b
    have hz : ∀ l, Γ.multiplicity l = 0 := by
      intro l
      by_contra hl
      exact hc ⟨⟨(l, 0), Nat.pos_of_ne_zero hl⟩⟩
    obtain ⟨m, hm⟩ := Γ
    have : m = fun _ => 0 := funext hz
    subst this
    rfl
  have hprod : ∀ᵐ x ∂P.prod ν, ((∀ z, (x.1.2 : Measure ST3.Sphere) {z} = 0) ∧
      ∀ U : Set ST3.Sphere, IsOpen U → U.Nonempty → 0 < (x.1.2 : Measure ST3.Sphere) U) ∧
      x.2.IsSimpleDisjoint ∧ Nonempty (Occurrence x.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hstate).and (Measure.quasiMeasurePreserving_snd.ae hcle)
  have hsamp : ∀ᵐ y ∂sphereSamplingLaw, ((∀ z, (y.1.1.2 : Measure ST3.Sphere) {z} = 0) ∧
      ∀ U : Set ST3.Sphere, IsOpen U → U.Nonempty → 0 < (y.1.1.2 : Measure ST3.Sphere) U) ∧
      y.1.2.IsSimpleDisjoint ∧ Nonempty (Occurrence y.1.2) := by
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hprod)
    refine P189.ae_bind P189.sampling_measurable.aemeasurable (N := Prod.fst ⁻¹' N)
      (measurable_fst hNm) (fun y hy => by by_contra hc; exact hy (hN hc)) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    rw [Measure.map_apply measurable_prodMk_left (measurable_fst hNm)]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun p hp => hx hp)
  filter_upwards [hsamp, loops_two_sided h2] with y ⟨⟨a1, a2⟩, a3, a4⟩ hy
  have hf (i) := two_sided_facts (hy i)
  exact ⟨⟨a1, a2, fun i => ⟨⟨a3.1 i, (hf i).1⟩, (hf i).2.1⟩⟩, a4, fun i => (hf i).2.2⟩

#print axioms goodSphere_ae
end CriticalFK.P192
