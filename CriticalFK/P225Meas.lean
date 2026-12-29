import CriticalFK.S11DefsProtection
import CriticalFK.P225Clock
import IGBlueprint.Lib.N78_MctGlu
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_4FinYCI
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N1_1Curve

/-!
# P225: tools for a measurable reader

`factor`: a measurable map which is constant on the fibres of a measurable map between standard spaces factors through it (Lusin).
`fins`: a countable family of open sets between the compact and the open sets. `foldS`: the reflection on the closed half-plane.
`exists_mapFam`: the image of a path under a chart which depends on a parameter. `measurableSet_subset`, `setRec_compl`: windows.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib

/-! ### Factorization -/

theorem factor {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {F : X → Y} (hF : Measurable F) {c : X → Z} (hc : Measurable c)
    (h : ∀ x x', F x = F x' → c x = c x') : ∃ γ : Y → Z, Measurable γ ∧ ∀ x, γ (F x) = c x := by
  let _ := upgradeStandardBorel Y
  have h1 : Measurable[MeasurableSpace.comap F inferInstance] c := by
    intro B hB
    have a1 : AnalyticSet (F '' (c ⁻¹' B)) := (hc hB).analyticSet_image hF
    have a2 : AnalyticSet (F '' (c ⁻¹' Bᶜ)) := (hc hB.compl).analyticSet_image hF
    obtain ⟨D, h2, h3, hD⟩ := a1.measurablySeparable a2 (disjoint_left.2 (by
      rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
      exact hx' (show c x' ∈ B by rw [h _ _ e]; exact hx)))
    refine ⟨D, hD, ?_⟩
    ext x
    refine ⟨fun hx => ?_, fun hx => h2 ⟨x, hx, rfl⟩⟩
    by_contra hn
    exact disjoint_left.1 h3 ⟨x, hn, rfl⟩ hx
  obtain ⟨γ, hγ, e⟩ := h1.exists_eq_measurable_comp
  exact ⟨γ, hγ, fun x => (congrFun e x).symm⟩

/-- A measurable map on a set extends. -/
theorem extend {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {P : X → Prop} {f : {x // P x} → Z}
    (hf : Measurable f) : ∃ g : X → Z, Measurable g ∧ ∀ x : {x // P x}, g x = f x := by
  obtain ⟨g, hg, e⟩ := Measurable.exists_eq_measurable_comp (mY := inferInstance) (f := (Subtype.val : {x // P x} → X)) hf
  exact ⟨g, hg, fun x => (congrFun e x).symm⟩

/-! ### Countably many open sets -/

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

/-- Finite unions of basic open sets. -/
def fins (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] : Set (Set X) :=
  sUnion '' {s | s.Finite ∧ s ⊆ TopologicalSpace.countableBasis X}

theorem fins_countable : (fins X).Countable :=
  (countable_setOf_finite_subset (TopologicalSpace.countable_countableBasis X)).image _

theorem fins_open {A : Set X} (hA : A ∈ fins X) : IsOpen A := by
  obtain ⟨s, ⟨-, hs⟩, rfl⟩ := hA
  exact isOpen_sUnion fun B hB => (TopologicalSpace.isBasis_countableBasis X).isOpen (hs hB)

theorem exists_fins {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) : ∃ A ∈ fins X, K ⊆ A ∧ A ⊆ U := by
  have h1 := TopologicalSpace.isBasis_countableBasis X
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun B : {B // B ∈ TopologicalSpace.countableBasis X ∧ B ⊆ U} => (B : Set X))
    (fun B => h1.isOpen B.2.1) fun x hx => by
      obtain ⟨B, hB, hxB, hBU⟩ := h1.exists_subset_of_mem_open (h hx) hU
      exact mem_iUnion.2 ⟨⟨B, hB, hBU⟩, hxB⟩
  refine ⟨⋃₀ (Subtype.val '' (t : Set {B // B ∈ TopologicalSpace.countableBasis X ∧ B ⊆ U})), ⟨_, ⟨t.finite_toSet.image _, ?_⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨B, -, rfl⟩; exact B.2.1
  · intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨B, ⟨B, hB, rfl⟩, hxB⟩
  · rintro x ⟨_, ⟨B, -, rfl⟩, hx⟩; exact B.2.2 hx

theorem exists_fins_closure [LocallyCompactSpace X] [T2Space X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ A ∈ fins X, K ⊆ A ∧ closure A ⊆ U ∧ IsCompact (closure A) := by
  obtain ⟨L, hL, h1, h2⟩ := exists_compact_between hK hU h
  obtain ⟨A, hA, h3, h4⟩ := exists_fins hK isOpen_interior h1
  have h5 : closure A ⊆ L := closure_minimal (h4.trans interior_subset) hL.isClosed
  exact ⟨A, hA, h3, h5.trans h2, hL.of_isClosed_subset isClosed_closure h5⟩

/-! ### Images of paths -/

/-- The reflection on the closed half-plane. -/
def fold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem fold_norm (z : ℂ) : ‖fold z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]; simp [fold]

theorem fold_cont : Continuous fold := by
  have : fold = fun z => Complex.equivRealProdCLM.symm (z.re, |z.im|) := by funext z; rfl
  rw [this]; fun_prop

def foldS : SphereMap := OnePoint.map fold

theorem foldS_cont : Continuous foldS := by
  refine OnePoint.continuous_map fold_cont ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simp_rw [fold_norm]
  exact tendsto_norm_cobounded_atTop

theorem foldS_mem (p : Sph) : foldS p ∈ closure half := by
  rcases p with _ | z
  · exact N1_1.pole_mem_closure_half
  · exact N14_1.mem_closure_half_of_im (z := fold z) (abs_nonneg z.im)

theorem foldS_eq {p : Sph} (hp : p ∈ closure half) : foldS p = p := by
  rcases p with _ | z
  · rfl
  · have h : 0 ≤ z.im := N1_1.mem_closure_half hp
    show pt (fold z) = pt z
    congr 1; exact Complex.ext rfl (abs_of_nonneg h)

theorem map_congr {c : Curve} {f g : SphereMap} (h : EqOn f g c.trace) : c.map f = c.map g :=
  N5_2.ofFun_congr fun t ht => h ⟨t, ht, rfl⟩

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **The image under a chart which depends on a parameter.** -/
theorem exists_mapFam {K : Type*} [MeasurableSpace K] {f : K → SphereMap} (hf : ∀ k, ContinuousOn (f k) (closure half))
    (hm : ∀ p ∈ closure half, Measurable fun k => f k p) :
    ∃ m : K × Curve → Curve, Measurable m ∧ ∀ k c, c.trace ⊆ closure half → m (k, c) = c.map (f k) := by
  have hg : ∀ k, Continuous fun p => f k (foldS p) := fun k => (hf k).comp_continuous foldS_cont foldS_mem
  have h1 : Measurable (Function.uncurry fun (p : Sph) (k : K) => f k (foldS p)) :=
    measurable_uncurry_of_continuous_of_measurable hg fun p => hm _ (foldS_mem p)
  let r : K × Curve → RawCurve := fun x => ⟨fun t => f x.1 (foldS (x.2.rep t)), (hg x.1).comp x.2.rep.continuous⟩
  have hr : Measurable r := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have h2 : Measurable fun x : K × Curve => x.2.rep t :=
      ((ContinuousMap.measurable_iff_eval.1 measurable_id) t).comp (CurveRepMeasurable.measurable_rep.comp measurable_snd)
    exact h1.comp (h2.prodMk measurable_fst)
  refine ⟨fun x => Curve.ofRaw (r x), CurveBorel.continuous_ofRaw.measurable.comp hr, fun k c hc => ?_⟩
  refine (N1_2.ofFun_eq_ofRaw fun t => ?_).symm
  have h2 : c.run t = c.rep t := N1_2.run_eq_rep c t
  show f k (foldS (c.rep t)) = f k (c.run t)
  rw [← h2, foldS_eq (hc ⟨t, t.2, rfl⟩)]
end

/-! ### Windows -/

theorem measurableSet_subset {A : Set ℂ} (hA : IsOpen A) : MeasurableSet {V : Window | A ⊆ points V} := by
  have h : MeasurableSet {V : Window | (A \ points V).Nonempty} := MeasurableSpace.measurableSet_generateFrom ⟨A, hA, rfl⟩
  convert h.compl using 1
  ext V; simp [not_nonempty_iff_eq_empty, sdiff_eq_empty]

theorem measurableSet_meets {A : Set ℂ} (hA : IsOpen A) : MeasurableSet {V : Window | (A ∩ points V).Nonempty} := by
  have e : {V : Window | (A ∩ points V).Nonempty} =
      ⋃ B ∈ {B | B ∈ TopologicalSpace.countableBasis ℂ ∧ B ⊆ A ∧ B.Nonempty}, {V : Window | B ⊆ points V} := by
    ext V
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨z, hz, hz'⟩
      obtain ⟨B, hB, hzB, h⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open (show z ∈ A ∩ points V from ⟨hz, hz'⟩)
        (hA.inter V.isOpen)
      exact ⟨B, ⟨hB, h.trans inter_subset_left, z, hzB⟩, h.trans inter_subset_right⟩
    · rintro ⟨B, ⟨-, h1, z, hz⟩, h2⟩; exact ⟨z, h1 hz, h2 hz⟩
  rw [e]
  refine MeasurableSet.biUnion ((TopologicalSpace.countable_countableBasis ℂ).mono fun B hB => hB.1) fun B hB => ?_
  exact measurableSet_subset ((TopologicalSpace.isBasis_countableBasis ℂ).isOpen hB.1)

/-- The complement of a window is a measurable closed set. -/
theorem setRec_compl : N78_Mct.SetRec fun V : Window => (onSphere V)ᶜ := by
  refine ⟨fun V => (OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen).isClosed_compl, fun B hB => ?_⟩
  by_cases hp : pole ∈ B
  · convert MeasurableSet.univ using 1
    refine eq_univ_of_forall fun V => ⟨pole, ?_, hp⟩
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hK : IsCompact (pt ⁻¹' B) := by
    have h1 : B ⊆ range pt := fun p hp' => by
      rcases p with _ | z
      · exact absurd hp' hp
      · exact ⟨z, rfl⟩
    exact OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff h1 |>.2 hB.isCompact
  have e : {V : Window | ((onSphere V)ᶜ ∩ B).Nonempty} = (⋃ A ∈ {A | A ∈ fins ℂ ∧ pt ⁻¹' B ⊆ A}, {V : Window | A ⊆ points V})ᶜ := by
    ext V
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨p, h1, h2⟩ A ⟨-, h3⟩ h4
      rcases p with _ | z
      · exact hp h2
      · exact h1 ⟨z, h4 (h3 h2), rfl⟩
    · intro h
      by_contra hn
      obtain ⟨A, hA, h1, h2⟩ := exists_fins hK V.isOpen (fun z hz => by
        by_contra hz'
        exact hn ⟨pt z, fun ⟨w, hw, e⟩ => hz' (OnePoint.coe_injective e ▸ hw), hz⟩)
      exact h A ⟨hA, h1⟩ h2
  rw [e]
  refine (MeasurableSet.biUnion (fins_countable.mono fun A hA => hA.1) fun A hA => ?_).compl
  exact measurableSet_subset (fins_open hA.1)

end CriticalFK.P225
