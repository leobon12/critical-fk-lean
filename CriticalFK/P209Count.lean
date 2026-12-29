import CriticalFK.P209Event

/-! P209: a sum over pairs of walls, organised by the first or by the second wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10

/-- The first partner. -/
def pr (R : AuxiliaryField → ℕ → ℕ → Prop) (x : AuxiliaryField × ℕ) : ℕ := sInf {m | R x.1 x.2 m}

/-- The indices with a partner. -/
def YR (R : AuxiliaryField → ℕ → ℕ → Prop) : Set (AuxiliaryField × ℕ) := {x | ∃ m, R x.1 x.2 m}

/-- The number of partners on the other side. -/
def NR (R : AuxiliaryField → ℕ → ℕ → Prop) (x : AuxiliaryField × ℕ) : ℕ∞ := {n | R x.1 n x.2}.encard

theorem pr_spec {R : AuxiliaryField → ℕ → ℕ → Prop} {x : AuxiliaryField × ℕ} (h : x ∈ YR R) : R x.1 x.2 (pr R x) :=
  Nat.sInf_mem (s := {m | R x.1 x.2 m}) h

theorem lintegral_ct {f : AuxiliaryField × ℕ → ℝ≥0∞} : ∫⁻ x, f x ∂ct = ∑' n, ∫⁻ J, f (J, n) ∂auxiliaryLaw := by
  unfold ct
  rw [lintegral_sum_measure]
  exact tsum_congr fun n => (emb n).lintegral_map _

section
variable {R : AuxiliaryField → ℕ → ℕ → Prop} (hR : ∀ n m, NullMeasurableSet {J | R J n m} auxiliaryLaw)
include hR

theorem null_yr : NullMeasurableSet (YR R) ct := null_of_sections fun n => by
  have e : {J | (J, n) ∈ YR R} = ⋃ m, {J | R J n m} := by ext J; simp [YR]
  rw [e]; exact NullMeasurableSet.iUnion fun m => hR n m

theorem aem_pr : AEMeasurable (fun x : AuxiliaryField × ℕ => (x.1, pr R x)) ct := by
  refine measurable_fst.aemeasurable.prodMk (aem_of_sections fun n => ?_)
  refine NullMeasurable.aemeasurable fun S _ => ?_
  rw [← biUnion_of_singleton S, preimage_iUnion₂]
  refine NullMeasurableSet.biUnion S.to_countable fun k _ => ?_
  have e : (fun J => pr R (J, n)) ⁻¹' {k} = ({J | R J n k} ∩ ⋂ i ∈ Finset.range k, {J | R J n i}ᶜ) ∪
      ({_J | k = 0} ∩ ⋂ i, {J | R J n i}ᶜ) := by
    ext J
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq,
      Finset.mem_range]
    constructor
    · intro h
      by_cases hx : (J, n) ∈ YR R
      · left
        refine ⟨h ▸ pr_spec hx, fun i hi hR' => ?_⟩
        have h2 : pr R (J, n) ≤ i := Nat.sInf_le hR'
        omega
      · right
        have h3 : ∀ i, ¬ R J n i := fun i hi => hx ⟨i, hi⟩
        refine ⟨?_, h3⟩
        rw [← h]
        have h4 : {m | R J n m} = ∅ := eq_empty_of_forall_notMem h3
        show sInf {m | R J n m} = 0
        rw [h4]; exact Nat.sInf_empty
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) ?_
        by_contra hlt
        exact h2 _ (not_le.1 hlt) (pr_spec (x := (J, n)) ⟨k, h1⟩)
      · have h4 : {m | R J n m} = ∅ := eq_empty_of_forall_notMem h2
        show sInf {m | R J n m} = k
        rw [h4, h1]; exact Nat.sInf_empty
  rw [e]
  refine ((hR n k).inter (NullMeasurableSet.biInter (to_countable _) fun i _ => (hR n i).compl)).union ?_
  exact (MeasurableSet.const _).nullMeasurableSet.inter (NullMeasurableSet.iInter fun i => (hR n i).compl)

omit hR in
theorem nr_eq (J : AuxiliaryField) (m : ℕ) : ((NR R (J, m) : ℕ∞) : ℝ≥0∞) =
    ∑' n, {J | R J n m}.indicator (1 : AuxiliaryField → ℝ≥0∞) J := by
  unfold NR
  rw [← ENNReal.tsum_set_one, tsum_subtype {n | R J n m} fun _ => (1 : ℝ≥0∞)]
  rfl

theorem aem_nr : AEMeasurable (fun x => ((NR R x : ℕ∞) : ℝ≥0∞)) ct := aem_of_sections fun m => by
  simp only [nr_eq]
  exact AEMeasurable.tsum fun n => aemeasurable_one.indicator₀ (hR n m)

theorem null_nr (k : ℕ∞) : NullMeasurableSet {x | NR R x = k} ct := by
  have h3 := (aem_nr hR).nullMeasurableSet_preimage (measurableSet_singleton ((k : ℕ∞) : ℝ≥0∞))
  refine h3.congr (eventuallyEqSet_iff.2 (ae_of_all _ fun J => ?_))
  exact ENat.toENNReal_inj

variable (hu : ∀ᵐ J ∂auxiliaryLaw, ∀ n m m', R J n m → R J n m' → m = m')
include hu

/-- **The two ways to count.** -/
theorem push_pr : (ct.restrict (YR R)).map (fun x => (x.1, pr R x)) = ct.withDensity fun x => (NR R x : ℝ≥0∞) := by
  have hY := null_yr hR
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply_of_aemeasurable (aem_pr hR).restrict hA, Measure.restrict_apply₀
    (((aem_pr hR).restrict).nullMeasurableSet_preimage hA), withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_ct]
  have hT : NullMeasurableSet ((fun x : AuxiliaryField × ℕ => (x.1, pr R x)) ⁻¹' A ∩ YR R) ct :=
    ((aem_pr hR).nullMeasurableSet_preimage hA).inter hY
  have e1 : ct ((fun x : AuxiliaryField × ℕ => (x.1, pr R x)) ⁻¹' A ∩ YR R) =
      ∑' n, ∑' m, auxiliaryLaw ({J | R J n m} ∩ {J | (J, m) ∈ A}) := by
    rw [← lintegral_indicator_one₀ hT, lintegral_ct]
    refine tsum_congr fun n => ?_
    have h1 : ∀ m, NullMeasurableSet ({J | R J n m} ∩ {J | (J, m) ∈ A}) auxiliaryLaw := fun m =>
      (hR n m).inter ((emb m).measurable hA).nullMeasurableSet
    have h2 : ∀ m, auxiliaryLaw ({J | R J n m} ∩ {J | (J, m) ∈ A}) =
        ∫⁻ J, ({J | R J n m} ∩ {J | (J, m) ∈ A}).indicator 1 J ∂auxiliaryLaw := fun m =>
      (lintegral_indicator_one₀ (h1 m)).symm
    simp only [h2]
    have h3 : ∀ m, AEMeasurable (({J | R J n m} ∩ {J | (J, m) ∈ A}).indicator (1 : AuxiliaryField → ℝ≥0∞)) auxiliaryLaw :=
      fun m => aemeasurable_one.indicator₀ (h1 m)
    rw [← lintegral_tsum h3]
    refine lintegral_congr_ae (hu.mono fun J hJ => ?_)
    show _ = ∑' m, _
    by_cases hx : (J, n) ∈ YR R
    · have hs := pr_spec hx
      rw [tsum_eq_single (pr R (J, n)) fun m hm => indicator_of_notMem (fun h => hm (hJ n _ _ h.1 hs)) _]
      by_cases hA' : (J, pr R (J, n)) ∈ A
      · have k1 : ((fun x : AuxiliaryField × ℕ => (x.1, pr R x)) ⁻¹' A ∩ YR R).indicator (1 : AuxiliaryField × ℕ → ℝ≥0∞) (J, n) = 1 :=
          by
          refine indicator_of_mem ?_ _; exact ⟨hA', hx⟩
        have k2 : ({J | R J n (pr R (J, n))} ∩ {J' | (J', pr R (J, n)) ∈ A}).indicator (1 : AuxiliaryField → ℝ≥0∞) J = 1 :=
          by
          refine indicator_of_mem ?_ _; exact ⟨hs, hA'⟩
        exact k1.trans k2.symm
      · refine (indicator_of_notMem ?_ _).trans (indicator_of_notMem ?_ _).symm
        · exact fun h => hA' h.1
        · exact fun h => hA' h.2
    · refine (indicator_of_notMem (fun h => hx h.2) _).trans ?_
      refine (ENNReal.tsum_eq_zero.2 fun m => indicator_of_notMem (fun h => hx ⟨m, h.1⟩) _).symm
  rw [e1, ENNReal.tsum_comm]
  refine tsum_congr fun m => ?_
  have h1 : ∀ n, NullMeasurableSet ({J | R J n m} ∩ {J | (J, m) ∈ A}) auxiliaryLaw := fun n =>
    (hR n m).inter ((emb m).measurable hA).nullMeasurableSet
  have h2 : ∀ n, auxiliaryLaw ({J | R J n m} ∩ {J | (J, m) ∈ A}) =
      ∫⁻ J, ({J | R J n m} ∩ {J | (J, m) ∈ A}).indicator 1 J ∂auxiliaryLaw := fun n =>
    (lintegral_indicator_one₀ (h1 n)).symm
  simp only [h2]
  have h3 : ∀ n, AEMeasurable (({J | R J n m} ∩ {J | (J, m) ∈ A}).indicator (1 : AuxiliaryField → ℝ≥0∞)) auxiliaryLaw :=
    fun n => aemeasurable_one.indicator₀ (h1 n)
  rw [← lintegral_tsum h3]
  refine lintegral_congr fun J => ?_
  by_cases hA' : (J, m) ∈ A
  · rw [indicator_of_mem hA', nr_eq]
    refine tsum_congr fun n => ?_
    by_cases h : R J n m
    · refine (indicator_of_mem ?_ _).trans (indicator_of_mem ?_ _).symm
      · exact ⟨h, hA'⟩
      · exact h
    · exact (indicator_of_notMem (fun h' => h h'.1) _).trans (indicator_of_notMem (show J ∉ {J | R J n m} from h) _).symm
  · rw [indicator_of_notMem hA']
    exact ENNReal.tsum_eq_zero.2 fun n => indicator_of_notMem (fun h => hA' h.2) _

/-- **Swap.** If a function of the second wall has mean zero for every number of partners, then its sum
over the first walls has mean zero. -/
theorem swap (hfin : ct (YR R) < ∞) {u : AuxiliaryField × ℕ → ℂ} (hum : AEMeasurable u ct) {C : ℝ}
    (hub : ∀ᵐ x ∂ct, ‖u x‖ ≤ C) (h0 : ∀ k : ℕ, ∫ x in {x | NR R x = k}, u x ∂ct = 0) :
    ∫ x in YR R, u (x.1, pr R x) ∂ct = 0 := by
  set ρ := ct.withDensity fun x => (NR R x : ℝ≥0∞) with hρ
  have hp : (ct.restrict (YR R)).map (fun x => (x.1, pr R x)) = ρ := push_pr hR hu
  have hac : ρ ≪ ct := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure (ct.restrict (YR R)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hfρ : IsFiniteMeasure ρ := by rw [← hp]; infer_instance
  have hN := aem_nr hR
  have h1 : ∫ x in YR R, u (x.1, pr R x) ∂ct = ∫ x, u x ∂ρ := by
    rw [← hp, integral_map (aem_pr hR).restrict]
    rw [hp]; exact (hum.mono_ac hac).aestronglyMeasurable
  have hint : Integrable u ρ := Integrable.of_bound (hum.mono_ac hac).aestronglyMeasurable C (hac.ae_le hub)
  have hun : ⋃ k : ℕ∞, {x | NR R x = k} = univ := by ext x; simp
  have hres : ∀ k : ℕ∞, ρ.restrict {x | NR R x = k} = (k : ℝ≥0∞) • ct.restrict {x | NR R x = k} := by
    intro k
    rw [hρ, restrict_withDensity' , withDensity_congr_ae (g := fun _ => (k : ℝ≥0∞)) ?_, withDensity_const]
    refine (ae_restrict_iff'₀ (null_nr hR k)).2 (ae_of_all _ fun x hx => ?_)
    show ((NR R x : ℕ∞) : ℝ≥0∞) = _
    rw [show NR R x = k from hx]
  rw [h1, ← setIntegral_univ, ← hun, integral_iUnion_ae (fun k => (null_nr hR k).mono_ac hac) ?_ hint.integrableOn]
  · refine (tsum_congr fun k : ℕ∞ => ?_).trans tsum_zero
    rw [hres k, integral_smul_measure]
    cases k using ENat.recTopCoe with
    | top => simp
    | coe k => rw [show ((k : ℕ∞) : ℕ∞) = k from rfl, h0 k, smul_zero]
  · intro a b hab
    exact (Disjoint.aedisjoint (disjoint_left.2 fun x hx hx' => hab (hx.symm.trans hx')))
end

end CriticalFK.P209
