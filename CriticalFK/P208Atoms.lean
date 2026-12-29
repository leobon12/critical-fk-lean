import CriticalFK.P208Intensity
import CriticalFK.P208Resampling

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- A measure carried by a countable set is carried by its positive atoms. -/
theorem ae_atom_ne_zero_of_countable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A : Set X} (hA : A.Countable) (hμ : ∀ᵐ x ∂μ, x ∈ A) :
    ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
  have hz : μ {x | x ∈ A ∧ μ {x} = 0} = 0 :=
    (measure_null_iff_singleton (hA.mono fun _ h => h.1)).mpr (fun _ h => h.2)
  filter_upwards [hμ, measure_eq_zero_iff_ae_notMem.mp hz] with x hx hnot hzero
  exact hnot ⟨hx, hzero⟩

/-- Any positive atom satisfies every almost-everywhere predicate, including
predicates for which no Borel description has yet been established. -/
theorem property_of_atom {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {R : X → Prop} (h : ∀ᵐ x ∂μ, R x)
    {a : X} (ha : μ {a} ≠ 0) : R a := by
  by_contra hnot
  apply ha
  exact measure_mono_null (singleton_subset_iff.mpr hnot) (ae_iff.mp h)

theorem measurable_kernel_atom {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableEq Y]
    (K : Kernel X Y) [IsSFiniteKernel K] :
    Measurable (fun x : X × Y => K x.1 {x.2}) := by
  have hm := Kernel.measurable_kernel_prodMk_left
    (κ := K.comap Prod.fst measurable_fst)
    (measurableSet_eq_fun (measurable_fst.snd : Measurable (fun x : (X × Y) × Y => x.1.2))
      measurable_snd)
  convert hm using 1
  funext x
  congr 1
  ext y
  exact eq_comm

/-- A directed component is present exactly when its conditional counting
intensity has a positive atom there. This is not a topological support claim. -/
theorem arcIntensity_atoms_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    (p : Bool) (B : Window) (hB : CoordinateBall B) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ a,
      CountedArc B (walls p J) a ↔ arcIntensity p B J {a} ≠ 0 := by
  let := P206.arc_standardBorel
  let : IsSFiniteKernel (arcIntensity p B) := (hl.1 p B hB).2.1.1
  have hs : ∀ᵐ x ∂auxiliaryLaw.compProd (arcIntensity p B),
      CountedArc B (walls p x.1) x.2 :=
    (ae_arcIntensity_iff hb hh hl p B hB _).mpr
      (Filter.Eventually.of_forall fun _ _ ha => ha)
  have hcond := Measure.ae_ae_of_ae_compProd hs
  have ha : ∀ᵐ x ∂auxiliaryLaw.compProd (arcIntensity p B),
      arcIntensity p B x.1 {x.2} ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (measurable_kernel_atom _) measurable_const).compl
    filter_upwards [hcond, (hh p).1.2.2] with J hJ hvalid
    exact ae_atom_ne_zero_of_countable _ (countedArc_countable (hl.1 p B hB).1 hvalid) hJ
  have hall := (ae_arcIntensity_iff hb hh hl p B hB _).mp ha
  filter_upwards [hcond, hall] with J hJ hpositive
  intro a
  exact ⟨hpositive a, fun ha => property_of_atom hJ ha⟩

/-- Equality of collar intensities identifies every counted directed arc in
that collar, for all pairs in the sampled countable experiment. -/
theorem resampled_countedArcs_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (U B : Window) (hB : CoordinateBall B) {J : ℕ → Ω → AuxiliaryField}
    (hJ : CountableExtensions P U J) (p : Bool) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ a : ArcData, a.arc.trace ⊆ onSphere U →
      (CountedArc B (walls p (J m ω)) a ↔ CountedArc B (walls p (J n ω)) a) := by
  let := P206.arc_standardBorel
  have hatom : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ a,
      CountedArc B (walls p (J n ω)) a ↔ arcIntensity p B (J n ω) {a} ≠ 0 := by
    apply ae_all_iff.mpr
    intro n
    have h := arcIntensity_atoms_of hb hh hl p B hB
    rw [← (hJ.1 n).2] at h
    exact ae_of_ae_map (hJ.1 n).1.aemeasurable h
  filter_upwards [hatom, (resampled_intensities_of hl U B hB hJ p).1] with ω ha heq
  intro m n a hU
  rw [ha m a, ha n a]
  have h := congrArg (fun μ : Measure ArcData => μ {a}) (heq m n)
  have hinter : {a} ∩ {b : ArcData | b.arc.trace ⊆ onSphere U} = {a} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr hU)
  simpa only [Measure.restrict_apply (measurableSet_singleton a), hinter] using
    Iff.of_eq (congrArg (fun v => v ≠ 0) h)

end CriticalFK.P208
