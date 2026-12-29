import CriticalFK.S11StatementsPools
import CriticalFK.P223FiniteRange
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.MeasurableLIntegral

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P223

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Ω] [StandardBorelSpace Y]

def SampleGood (ν : Measure Y) (a : ℕ → Y) : Prop :=
  (range a).Finite ∧ ν (range a)ᶜ = 0 ∧ ∀ n, 0 < ν {a n}

theorem iid_sampleGood (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Y) [IsProbabilityMeasure ν] (Z : ℕ → Ω → Y)
    (hZ : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hlaw : ∀ n, P.map (Z n) = ν)
    (hf : ∃ s : Set Y, s.Finite ∧ ν s = 1) :
    ∀ᵐ ω ∂P, SampleGood ν (fun n => Z n ω) := by
  obtain ⟨s, hs, hmass⟩ := hf
  have hsAE : ∀ᵐ y ∂ν, y ∈ s := (mem_ae_iff_prob_eq_one hs.measurableSet).2 hmass
  have hzero : ν (s ∩ {y | ν {y} = 0}) = 0 :=
    (measure_null_iff_singleton (hs.subset inter_subset_left).countable).2
      (fun y hy => hy.2)
  have hpositive : ∀ᵐ y ∂ν, 0 < ν {y} := by
    filter_upwards [hsAE, measure_eq_zero_iff_ae_notMem.1 hzero] with y hy hz
    exact pos_iff_ne_zero.2 fun h => hz ⟨hy, h⟩
  have hsample : ∀ᵐ ω ∂P, ∀ n, Z n ω ∈ s ∧ 0 < ν {Z n ω} := by
    apply ae_all_iff.2
    intro n
    apply ae_of_ae_map (p := fun y => y ∈ s ∧ 0 < ν {y}) (hZ n).aemeasurable
    rw [hlaw n]
    exact hsAE.and hpositive
  haveI : Countable s := hs.countable.to_subtype
  have hhit : ∀ᵐ ω ∂P, ∀ y : s, 0 < ν {y.val} → ∃ n, Z n ω = y.val := by
    apply ae_all_iff.2
    intro y
    by_cases hy : 0 < ν {y.val}
    · filter_upwards [P04.iid_ae_hits P ν Z hZ hind hlaw (measurableSet_singleton _)
        hy.ne'] with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun _ h => (hy h).elim
  filter_upwards [hsample, hhit] with ω hω hh
  refine ⟨hs.subset (range_subset_iff.2 fun n => (hω n).1), ?_, fun n => (hω n).2⟩
  change ∀ᵐ y ∂ν, y ∈ range (fun n => Z n ω)
  filter_upwards [hsAE, hpositive] with y hy hp
  exact hh ⟨y, hy⟩ hp

theorem measurableSet_sampleGood (κ : Kernel X Y) [IsMarkovKernel κ] :
    MeasurableSet {p : X × (ℕ → Y) | SampleGood (κ p.1) p.2} := by
  let η : Kernel (X × (ℕ → Y)) Y :=
    ⟨fun p => κ p.1, κ.measurable.comp measurable_fst⟩
  haveI : IsMarkovKernel η := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (κ p.1))⟩
  have hr : MeasurableSet {p : (X × (ℕ → Y)) × Y | p.2 ∈ range p.1.2} := by
    simp only [mem_range, setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun
      (by fun_prop) measurable_snd
  have hm : Measurable fun p : X × (ℕ → Y) => κ p.1 (range p.2)ᶜ :=
    Kernel.measurable_kernel_prodMk_left (κ := η) hr.compl
  have hp (n : ℕ) : Measurable fun p : X × (ℕ → Y) => κ p.1 {p.2 n} := by
    exact Kernel.measurable_kernel_prodMk_left (κ := η)
      (t := {p : (X × (ℕ → Y)) × Y | p.2 = p.1.2 n})
      (measurableSet_eq_fun measurable_snd (by fun_prop))
  simp only [SampleGood, setOf_and, setOf_forall]
  exact (measurableSet_finite_range.preimage measurable_snd).inter
    ((measurableSet_eq_fun hm measurable_const).inter
      (MeasurableSet.iInter fun n => measurableSet_lt measurable_const (hp n)))

theorem sampleGood_list (ν : Measure Y) (a : ℕ → Y) (ha : SampleGood ν a) :
    (finiteRangeList a).Nodup ∧ ν {y | y ∉ finiteRangeList a} = 0 ∧
      ∀ y, y ∈ finiteRangeList a ↔ 0 < ν {y} := by
  have hl := finiteRangeList_spec a ha.1
  refine ⟨hl.1, ?_, fun y => ?_⟩
  · have he : {y | y ∉ finiteRangeList a} = (range a)ᶜ := by
      ext y; exact not_congr (hl.2 y)
    rw [he]
    exact ha.2.1
  · rw [hl.2]
    constructor
    · rintro ⟨n, rfl⟩; exact ha.2.2 n
    · intro hy
      by_contra hn
      exact hy.ne' (measure_mono_null (singleton_subset_iff.2 hn) ha.2.1)

theorem U6_localVersions_atoms_of : S11.U6_localVersions_atoms := by
  intro X Y _ _ _ μ κ hμ hκ hf
  letI := hμ
  obtain ⟨η, hη, hηprob⟩ := Kernel.exists_ae_eq_isMarkovKernel hκ (IsProbabilityMeasure.ne_zero μ)
  letI := hηprob
  obtain ⟨x, hx⟩ := hη.exists
  letI : Nonempty Y := nonempty_of_isProbabilityMeasure (η x)
  obtain ⟨f, hfm, hflaw⟩ := η.exists_measurable_map_eq_unitInterval
  let R : Measure (ℕ → unitInterval) := Measure.infinitePi (fun _ : ℕ => volume)
  haveI : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  let a : X → (ℕ → unitInterval) → ℕ → Y := fun x r n => f x (r n)
  have ha : Measurable (fun p : X × (ℕ → unitInterval) => (p.1, a p.1 p.2)) := by
    refine measurable_fst.prodMk (measurable_pi_iff.2 fun n => ?_)
    exact hfm.comp (measurable_fst.prodMk (by fun_prop))
  have hm : MeasurableSet {p : X × (ℕ → unitInterval) | SampleGood (η p.1) (a p.1 p.2)} :=
    (measurableSet_sampleGood η).preimage ha
  have hgood : ∀ᵐ x ∂μ, ∀ᵐ r ∂R, SampleGood (η x) (a x r) := by
    filter_upwards [hη, hf] with x he hf
    rw [he] at hf
    have hfinite := (P04.iid_finite_range_iff (Measure.infinitePi (fun _ : ℕ => η x))
      (η x) (fun n b => b n) measurable_pi_apply
      (iIndepFun_infinitePi (X := fun _ y => y) (by fun_prop))
      (fun n => Measure.infinitePi_map_eval _ n)).1 hf
    apply iid_sampleGood R (η x) (fun n r => f x (r n)) (fun n => ?_)
      (iIndepFun_infinitePi (X := fun _ y => f x y) (fun _ => hfm.of_uncurry_left))
      (fun n => ?_) hfinite
    · exact hfm.comp (measurable_const.prodMk (measurable_pi_apply n))
    · change R.map ((f x) ∘ (fun r => r n)) = _
      rw [← Measure.map_map hfm.of_uncurry_left (measurable_pi_apply n),
        Measure.infinitePi_map_eval, hflaw]
  obtain ⟨r, hr⟩ := ((Measure.ae_ae_comm hm).1 hgood).exists
  refine ⟨fun x => finiteRangeList (a x r), ?_, ?_⟩
  · exact measurable_finiteRangeList.comp
      ((measurable_snd.comp ha).comp measurable_prodMk_right)
  · filter_upwards [hη, hr] with x he hx
    rw [he]
    exact sampleGood_list (η x) (a x r) hx

end CriticalFK.P223

#print axioms CriticalFK.P223.U6_localVersions_atoms_of
