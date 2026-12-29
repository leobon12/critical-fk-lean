import CriticalFK.P1764Factor
import CriticalFK.I01StandardPaths
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P1468: measure theory. Compatible partial Borel functions, any number of them, are glued to one Borel function up to
null sets. The law of a variable which is a function of q almost surely depends on the law of q only. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1468

/-- Countably many of the sets cover each of them up to a null set. -/
theorem exhaust {Z I : Type*} [MeasurableSpace Z] [Nonempty I] (μ : Measure Z) [IsFiniteMeasure μ] (S : I → Set Z)
    (hS : ∀ i, NullMeasurableSet (S i) μ) : ∃ s : ℕ → I, ∀ i, μ (S i \ ⋃ n, S (s n)) = 0 := by
  let V : Set ℝ≥0∞ := range fun s : ℕ → I => μ (⋃ n, S (s n))
  obtain ⟨u, -, hu, hV⟩ := exists_seq_tendsto_sSup (S := V) (range_nonempty _) (OrderTop.bddAbove _)
  choose s hs using hV
  let r : ℕ → I := fun n => s n.unpair.1 n.unpair.2
  have hr : ∀ k, (⋃ n, S (s k n)) ⊆ ⋃ n, S (r n) := fun k => iUnion_subset fun n => by
    have := subset_iUnion (fun n => S (r n)) (Nat.pair k n)
    simpa [r] using this
  have top : sSup V ≤ μ (⋃ n, S (r n)) := le_of_tendsto' hu fun k => by
    rw [← hs k]; exact measure_mono (hr k)
  refine ⟨r, fun i => ?_⟩
  let r' : ℕ → I := fun n => n.casesOn i r
  have e : (⋃ n, S (r' n)) = S i ∪ ⋃ n, S (r n) := by
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact .inl hn
      | succ n => exact .inr ⟨n, hn⟩
    · rintro (h | ⟨n, hn⟩)
      · exact ⟨0, h⟩
      · exact ⟨n + 1, hn⟩
  have h1 : μ (S i ∪ ⋃ n, S (r n)) ≤ μ (⋃ n, S (r n)) := by
    rw [← e]
    exact (le_sSup (mem_range_self (f := fun s : ℕ → I => μ (⋃ n, S (s n))) r')).trans top
  have hU : NullMeasurableSet (⋃ n, S (r n)) μ := .iUnion fun n => hS _
  rw [← union_sdiff_right, measure_sdiff subset_union_right hU (measure_ne_top _ _)]
  exact tsub_eq_zero_of_le h1

/-- Compatible partial functions f i on S i have a common Borel extension, up to null sets. -/
theorem glue {Z Y I : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [Nonempty Y] [Nonempty I] (μ : Measure Z) [SFinite μ]
    (S : I → Set Z) (hS : ∀ (ν : Measure Z) [IsFiniteMeasure ν] i, NullMeasurableSet (S i) ν) {f : I → Z → Y} (hf : ∀ i, Measurable (f i))
    (h : ∀ i j z, z ∈ S i → z ∈ S j → f i z = f j z) :
    ∃ Φ : Z → Y, Measurable Φ ∧ ∀ i, ∀ᵐ z ∂μ, z ∈ S i → Φ z = f i z := by
  obtain ⟨ν, hν, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨s, hs⟩ := exhaust ν S (hS ν)
  choose B hB mB eB using fun n => (hS ν (s n)).exists_measurable_subset_ae_eq
  let p : ℕ → Z → Prop := fun n z => z ∈ B n ∨ z ∉ ⋃ n, B n
  have hp : ∀ z, ∃ n, p n z := fun z => by
    by_cases hz : z ∈ ⋃ n, B n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz; exact ⟨n, .inl hn⟩
    · exact ⟨0, .inr hz⟩
  have mp : ∀ n, MeasurableSet {z | p n z} := fun n => (mB n).union (MeasurableSet.iUnion mB).compl
  refine ⟨fun z => f (s (Nat.find (hp z))) z, Measurable.find (f := fun n => f (s n)) (fun n => hf _) mp hp, fun i => hμν.ae_le ?_⟩
  have h1 : ∀ᵐ z ∂ν, z ∉ S i \ ⋃ n, S (s n) := measure_eq_zero_iff_ae_notMem.1 (hs i)
  filter_upwards [h1, ae_all_iff.2 eB] with z h1 h2 hz
  have h3 : z ∈ ⋃ n, S (s n) := by_contra fun h => h1 ⟨hz, h⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 h3
  have h4 : z ∈ ⋃ n, B n := mem_iUnion.2 ⟨n, (iff_of_eq (h2 n)).2 hn⟩
  have h5 := (Nat.find_spec (hp z)).resolve_right (not_not.2 h4)
  exact h _ _ z (hB _ h5) hz

/-- Two variables which are the same function of q and q' almost surely have one law if q and q' have. -/
theorem same_image {Y Y' C E : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Y'] [StandardBorelSpace Y'] [MeasurableSpace C]
    [StandardBorelSpace C] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {μ : Measure Y} {μ' : Measure Y'} {q : Y → C} {q' : Y' → C}
    (hq : Measurable q) (hq' : Measurable q') (hl : μ.map q = μ'.map q') {T : Y → E} {T' : Y' → E} (hT : Measurable T) (hT' : Measurable T')
    {G : C → E} (h : ∀ᵐ y ∂μ, T y = G (q y)) (h' : ∀ᵐ y ∂μ', T' y = G (q' y)) : μ.map T = μ'.map T' := by
  obtain ⟨M, hM, mM, nM⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  obtain ⟨M', hM', mM', nM'⟩ := exists_measurable_superset_of_null (ae_iff.1 h')
  have g : ∀ y ∈ Mᶜ, T y = G (q y) := fun y hy => by_contra fun h => hy (hM h)
  have g' : ∀ y ∈ M'ᶜ, T' y = G (q' y) := fun y hy => by_contra fun h => hy (hM' h)
  have := mM.compl.standardBorel
  have := mM'.compl.standardBorel
  obtain ⟨Φ, hΦ, e⟩ := P1764.blackwell (A := (Mᶜ : Set Y) ⊕ (M'ᶜ : Set Y')) (X := Sum.elim (fun y => q y) (fun y => q' y))
    (g := Sum.elim (fun y => T y) (fun y => T' y))
    ((hq.comp measurable_subtype_coe).sumElim (hq'.comp measurable_subtype_coe))
    ((hT.comp measurable_subtype_coe).sumElim (hT'.comp measurable_subtype_coe)) (by
      rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
      · rw [g a ha, g b hb, hab]
      · rw [g a ha, g' b hb, hab]
      · rw [g' a ha, g b hb, hab]
      · rw [g' a ha, g' b hb, hab])
  have a1 : T =ᵐ[μ] Φ ∘ q := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 nM] with y hy using congrFun e (.inl ⟨y, hy⟩)
  have a2 : T' =ᵐ[μ'] Φ ∘ q' := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 nM'] with y hy using congrFun e (.inr ⟨y, hy⟩)
  rw [Measure.map_congr a1, Measure.map_congr a2, ← Measure.map_map hΦ hq, ← Measure.map_map hΦ hq', hl]

end CriticalFK.P1468
