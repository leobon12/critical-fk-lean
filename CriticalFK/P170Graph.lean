import CriticalFK.P170Unique
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P170: almost sure statements pass to image laws, and laws on graphs, seen from a sample space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P170

theorem ae_map_continuous {Ω Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] (P : Measure Ω) [IsFiniteMeasure P]
    {w : Ω → Z} (hw : Continuous w) {G : Z → Prop} (h : ∀ᵐ ω ∂P, G (w ω)) : ∀ᵐ z ∂P.map w, G z := by
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hk (n : ℕ) : ∃ K ⊆ Nᶜ, IsCompact K ∧ P (Nᶜ \ K) < ((n : ℝ≥0∞) + 1)⁻¹ :=
    hNm.compl.exists_isCompact_sdiff_lt (measure_ne_top _ _) (by simp)
  choose K hK hKc hKl using hk
  have hC : MeasurableSet (⋃ n, w '' K n) := MeasurableSet.iUnion fun n => ((hKc n).image hw).measurableSet
  refine ae_iff.2 (measure_mono_null (t := (⋃ n, w '' K n)ᶜ) (fun z hz hz2 => ?_) ?_)
  · obtain ⟨n, ω, hω, rfl⟩ := mem_iUnion.1 hz2
    exact hK n hω (hNs hz)
  · rw [Measure.map_apply hw.measurable hC.compl]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (by simp)
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
    calc P (w ⁻¹' (⋃ n, w '' K n)ᶜ) ≤ P (N ∪ (Nᶜ \ K n)) := measure_mono fun ω hω => by
            by_cases hN : ω ∈ N
            · exact Or.inl hN
            · exact Or.inr ⟨hN, fun hk => hω (mem_iUnion.2 ⟨n, ω, hk, rfl⟩)⟩
      _ ≤ P N + P (Nᶜ \ K n) := measure_union_le _ _
      _ ≤ 0 + ε := by
          rw [hN0]
          gcongr
          exact ((hKl n).le.trans (ENNReal.inv_le_inv.2 le_self_add)).trans hn.le

/-- Between standard Borel spaces an almost sure statement passes to the image law, without measurability of the statement. -/
theorem ae_map_standard {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z]
    (P : Measure Ω) [IsFiniteMeasure P] {w : Ω → Z} (hw : Measurable w) {G : Z → Prop} (h : ∀ᵐ ω ∂P, G (w ω)) :
    ∀ᵐ z ∂P.map w, G z := by
  let tΩ := upgradeStandardBorel Ω
  let tZ := upgradeStandardBorel Z
  obtain ⟨t', hle, hc, hp⟩ := hw.exists_continuous
  have hp2 : @PolishSpace Ω tΩ.toTopologicalSpace := tΩ.toPolishSpace
  have hm : ‹MeasurableSpace Ω› = @borel Ω tΩ.toTopologicalSpace := tΩ.toBorelSpace.measurable_eq
  have hb : @BorelSpace Ω t' _ :=
    @BorelSpace.mk Ω t' _ (hm.trans (borel_eq_borel_of_le (t := t') (t' := tΩ.toTopologicalSpace) hp hp2 hle).symm)
  exact @ae_map_continuous Ω Z t' hp _ hb _ _ _ _ P _ w hc G h

/-- Laws of pairs `(u,v)` for which `v` is a function of `u` are determined by the law of `u`. -/
theorem graph_unique_map {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {R : X → Y → Prop} (hR : ∀ x y y', R x y → R x y' → y = y')
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] {u : Ω → X} {v : Ω → Y} (hu : Measurable u) (hv : Measurable v)
    (hP : ∀ᵐ ω ∂P, R (u ω) (v ω)) (hQ : ∀ᵐ ω ∂Q, R (u ω) (v ω)) (h : P.map u = Q.map u) :
    P.map (fun ω => (u ω, v ω)) = Q.map (fun ω => (u ω, v ω)) := by
  have m := hu.prodMk hv
  refine graph_unique hR (ae_map_standard P m (G := fun p => R p.1 p.2) hP) (ae_map_standard Q m (G := fun p => R p.1 p.2) hQ) ?_
  rw [Measure.map_map measurable_fst m, Measure.map_map measurable_fst m]
  exact h

end CriticalFK.P170
