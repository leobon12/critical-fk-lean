import CriticalFK.P46ParameterBoxes

/-! Uniform chart domains on separated boxes of sample locations. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open ST2 S01

theorem exists_compact_image_neighborhood {k : ℕ}
    (F : (Fin k → ℂ) → ℂ → Sphere)
    (hF : Continuous (fun pz : DistinctPoints k × ℂ => F pz.1.val pz.2))
    {p : Fin k → ℂ} (hp : Function.Injective p)
    {K : Set ℂ} (hK : IsCompact K) {O : Set Sphere} (hO : IsOpen O)
    (hKO : MapsTo (F p) K O) :
    ∃ N : Set (Fin k → ℂ), IsOpen N ∧ p ∈ N ∧
      ∀ q ∈ N, Function.Injective q ∧ MapsTo (F q) K O := by
  let p' : DistinctPoints k := ⟨p, hp⟩
  have ht : ({p'} : Set (DistinctPoints k)) ×ˢ K ⊆
      (fun pz : DistinctPoints k × ℂ => F pz.1.val pz.2) ⁻¹' O := by
    rintro ⟨q, z⟩ ⟨hq, hz⟩
    have : q = p' := hq
    subst q
    exact hKO hz
  obtain ⟨N, T, hN, _, hpN, hKT, hNT⟩ := generalized_tube_lemma
    isCompact_singleton hK (hO.preimage hF) ht
  refine ⟨Subtype.val '' N, (isOpen_injective_points k).isOpenMap_subtype_val _ hN,
    ⟨p', hpN rfl, rfl⟩, ?_⟩
  rintro q ⟨q', hq', rfl⟩
  exact ⟨q'.prop, fun z hz => hNT (show (q', z) ∈ N ×ˢ T from ⟨hq', hKT hz⟩)⟩

def GoodChartPair {k : ℕ} (a b : Fin 3 → Fin k) (U V : Window)
    (p : Fin k → ℂ) : Prop :=
  Function.Injective p ∧ (∀ i, p i ≠ 0) ∧
  (∀ z ∈ closure (points U), finiteChart a p (pt z) ≠ pole ∧
    finiteChart a p (pt z) ≠ pt 0 ∧
    ∀ i, finiteChart a p (pt z) ≠ pt (p i)) ∧
  MapsTo (finiteTransition a b p ∘ pt) (closure (points V)) (pt '' points U)

theorem exists_chart_patch {k : ℕ} (a b : Fin 3 → Fin k)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (U V : Window) (hU : IsCompact (closure (points U)))
    (hV : IsCompact (closure (points V))) {p : Fin k → ℂ}
    (hp : GoodChartPair a b U V p) :
    ∃ (A B : Fin k → Window) (W : Window),
      (∀ i, p i ∈ points (A i)) ∧
      SeparatedPatches (fun i => closure (points (A i))) B (fun _ : Fin 1 => W) ∧
      ∀ q, (∀ i, q i ∈ closure (points (A i))) →
        MapsTo (finiteChart a q ∘ pt) (points U) (pt '' points W) ∧
        MapsTo (finiteChart b q ∘ pt) (points V) (pt '' points W) ∧
        MapsTo (finiteTransition a b q ∘ pt) (points V) (pt '' points U) := by
  let K := planeMap (finiteChart a p) '' closure (points U)
  have hK : IsCompact K := hU.image_of_continuousOn
    (fun z hz => (planeMap_continuousAt _ (hp.2.2.1 z hz).1).continuousWithinAt)
  have haway : K ⊆ (insert 0 (range p))ᶜ := by
    rintro w ⟨z, hz, rfl⟩ hw
    have he := planeMap_pt _ (hp.2.2.1 z hz).1
    rcases mem_insert_iff.mp hw with hw | ⟨i, hi⟩
    · exact (hp.2.2.1 z hz).2.1 (he.symm.trans (congrArg pt hw))
    · exact (hp.2.2.1 z hz).2.2 i (he.symm.trans (congrArg pt hi.symm))
  have hclosed : IsClosed (insert 0 (range p)) :=
    ((finite_range p).insert 0).isClosed
  obtain ⟨W, hW, hKW, hWaway, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK hclosed.isOpen_compl haway
  have hptW : IsOpen (pt '' W) := OnePoint.isOpenMap_coe W hW
  have hFa : MapsTo (finiteChart a p ∘ pt) (closure (points U)) (pt '' W) := by
    intro z hz
    exact ⟨planeMap (finiteChart a p) z, hKW ⟨z, hz, rfl⟩,
      planeMap_pt _ (hp.2.2.1 z hz).1⟩
  have hCa : Continuous (fun pz : DistinctPoints k × ℂ =>
      finiteChart a pz.1.val (pt pz.2)) :=
    (continuous_finiteChart a ha).comp
      (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd))
  have hCt : Continuous (fun pz : DistinctPoints k × ℂ =>
      finiteTransition a b pz.1.val (pt pz.2)) :=
    (continuous_finiteTransition a b ha hb).comp
      (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd))
  obtain ⟨Na, hNa, hpNa, hqa⟩ := exists_compact_image_neighborhood
    (fun q z => finiteChart a q (pt z)) hCa hp.1 hU hptW hFa
  obtain ⟨Nt, hNt, hpNt, hqt⟩ := exists_compact_image_neighborhood
    (fun q z => finiteTransition a b q (pt z)) hCt hp.1 hV
      (OnePoint.isOpenMap_coe (points U) U.isOpen) hp.2.2.2
  have hW0 : closure (points (⟨W, hW⟩ : Window)) ⊆ points deletedPlane := by
    intro z hz
    exact (P50.mem_deleted z).mpr (fun he => hWaway hz (mem_insert_iff.mpr (Or.inl he)))
  have hpW (i : Fin k) : p i ∉ closure W :=
    fun hz => hWaway hz (mem_insert_of_mem 0 (mem_range_self i))
  obtain ⟨A, B, hpA, hsep, hAB⟩ := exists_separated_parameter_boxes (W := ⟨W, hW⟩) hp.1
    hWc hW0 hp.2.1 hpW (hNa.inter hNt) ⟨hpNa, hpNt⟩
  refine ⟨A, B, ⟨W, hW⟩, hpA, hsep, ?_⟩
  intro q hq
  have hqN := hAB q hq
  have ham := (hqa q hqN.1).2
  have htm := (hqt q hqN.2).2
  refine ⟨fun z hz => ham (subset_closure hz), ?_, fun z hz => htm (subset_closure hz)⟩
  intro z hz
  obtain ⟨w, hw, he⟩ := htm (subset_closure hz)
  have he' : finiteChart a q (pt w) = finiteChart b q (pt z) := by
    change pt w = (finiteChart a q).symm (finiteChart b q (pt z)) at he
    rw [he, Homeomorph.apply_symm_apply]
  change finiteChart b q (pt z) ∈ pt '' W
  rw [← he']
  exact ham (subset_closure hw)

end CriticalFK.P46
