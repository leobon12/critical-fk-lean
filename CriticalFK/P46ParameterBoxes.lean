import CriticalFK.P46PlanarCharts
import CriticalFK.P54MulPatches

/-! Compact separated boxes in the finite location parameter space. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open S01

theorem isOpen_injective_points (k : ℕ) :
    IsOpen {p : Fin k → ℂ | Function.Injective p} := by
  have he : {p : Fin k → ℂ | Function.Injective p} =
      ⋂ i : Fin k, ⋂ j : Fin k, {p | i ≠ j → p i ≠ p j} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h i j hij => h.ne hij, fun h i j hij => not_imp_not.mp (h i j) hij⟩
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have he : {p : Fin k → ℂ | i ≠ j → p i ≠ p j} = {p | p i = p j}ᶜ := by
      ext p; simp [hij]
    rw [he]
    exact (isClosed_eq (show Continuous (fun p : Fin k → ℂ => p i) from continuous_apply i)
      (continuous_apply j)).isOpen_compl

theorem exists_parameter_boxes {k : ℕ} {p : Fin k → ℂ}
    {N : Set (Fin k → ℂ)} (hN : IsOpen N) (hp : p ∈ N) :
    ∃ A B : Fin k → Window,
      (∀ i, p i ∈ points (A i)) ∧
      (∀ i, IsCompact (closure (points (A i))) ∧
        closure (points (A i)) ⊆ points (B i) ∧ IsCompact (closure (points (B i)))) ∧
      ∀ q, (∀ i, q i ∈ closure (points (B i))) → q ∈ N := by
  have hmem := hN.mem_nhds hp
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, T, hT, hTN⟩ := hmem
  have hex (i : Fin k) : ∃ O : Set ℂ, O ⊆ T i ∧ IsOpen O ∧ p i ∈ O :=
    mem_nhds_iff.mp (hT i)
  choose O hOT hO hpO using hex
  have hB (i : Fin k) := exists_open_between_and_isCompact_closure
    isCompact_singleton (hO i) (singleton_subset_iff.mpr (hpO i))
  choose B hB hpB hBO hBc using hB
  have hA (i : Fin k) := exists_open_between_and_isCompact_closure
    isCompact_singleton (hB i) (hpB i)
  choose A hA hpA hAB hAc using hA
  exact ⟨fun i => ⟨A i, hA i⟩, fun i => ⟨B i, hB i⟩,
    fun i => hpA i rfl, fun i => ⟨hAc i, hAB i, hBc i⟩,
    fun q hq => hTN (fun i _ => hOT i (hBO i (hq i)))⟩

theorem exists_separated_parameter_boxes {k : ℕ} {p : Fin k → ℂ}
    (hp : Function.Injective p) {W : Window}
    (hW : IsCompact (closure (points W)))
    (hW0 : closure (points W) ⊆ points deletedPlane)
    (hp0 : ∀ i, p i ≠ 0) (hpW : ∀ i, p i ∉ closure (points W))
    {N : Set (Fin k → ℂ)} (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ A B : Fin k → Window,
      (∀ i, p i ∈ points (A i)) ∧
      SeparatedPatches (fun i => closure (points (A i))) B (fun _ : Fin 1 => W) ∧
      ∀ q, (∀ i, q i ∈ closure (points (A i))) → q ∈ N := by
  let G : Set (Fin k → ℂ) := N ∩ {q | Function.Injective q} ∩
    {q | ∀ i, q i ≠ 0 ∧ q i ∉ closure (points W)}
  have hG : IsOpen G := by
    refine (hN.inter (isOpen_injective_points k)).inter ?_
    have he : {q : Fin k → ℂ | ∀ i, q i ≠ 0 ∧ q i ∉ closure (points W)} =
        ⋂ i : Fin k, (fun q => q i) ⁻¹' (({0} : Set ℂ)ᶜ ∩ (closure (points W))ᶜ) := by
      ext q; simp
    rw [he]
    exact isOpen_iInter_of_finite fun i =>
      (isClosed_singleton.isOpen_compl.inter isClosed_closure.isOpen_compl).preimage
        (continuous_apply i)
  obtain ⟨A, B, hpA, hAB, hBG⟩ :=
    exists_parameter_boxes hG (show p ∈ G from ⟨⟨hpN, hp⟩, fun i => ⟨hp0 i, hpW i⟩⟩)
  have hpB (i : Fin k) : p i ∈ closure (points (B i)) :=
    subset_closure ((hAB i).2.1 (subset_closure (hpA i)))
  have hBi (i : Fin k) {z : ℂ} (hz : z ∈ closure (points (B i))) :
      z ≠ 0 ∧ z ∉ closure (points W) := by
    have hq : ∀ j, Function.update p i z j ∈ closure (points (B j)) := by
      intro j
      by_cases hji : j = i
      · subst j; simpa using hz
      · simpa [Function.update_of_ne hji] using hpB j
    simpa using (hBG (Function.update p i z) hq).2 i
  have hdis (i j : Fin k) (hij : i ≠ j) :
      Disjoint (closure (points (B i))) (closure (points (B j))) := by
    apply disjoint_left.mpr
    intro z hzi hzj
    let q := Function.update (Function.update p i z) j z
    have hq : ∀ l, q l ∈ closure (points (B l)) := by
      intro l
      by_cases hlj : l = j
      · subst l; simpa [q] using hzj
      · by_cases hli : l = i
        · subst l; simpa [q, Function.update_of_ne hij] using hzi
        · simpa [q, Function.update_of_ne hlj, Function.update_of_ne hli] using hpB l
    apply hij
    apply (hBG q hq).1.2
    simp [q, Function.update_of_ne hij]
  refine ⟨A, B, hpA, ⟨?_, hdis, fun _ => ⟨hW, hW0⟩, ?_⟩, ?_⟩
  · intro i
    exact ⟨(hAB i).1, (hAB i).2.1, (hAB i).2.2,
      fun z hz => (P50.mem_deleted z).mpr (hBi i hz).1,
      P54.positiveDistance_of_compact_closed (hAB i).1 (B i).isOpen.isClosed_compl
        (hAB i).2.1.disjoint_compl_right⟩
  · intro i j
    exact P54.positiveDistance_of_compact_closed (hAB i).2.2 isClosed_closure
      (disjoint_left.mpr fun z hz => (hBi i hz).2)
  · intro q hq
    exact (hBG q (fun i => subset_closure ((hAB i).2.1 (hq i)))).1.1

end CriticalFK.P46
