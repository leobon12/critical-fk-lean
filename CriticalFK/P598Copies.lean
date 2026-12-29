import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.CondDistrib

/-! Independent copies of one law and a transitive relation with finitely many
classes among the copies: a new sample is related to one of the copies. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P598

/-- A countable product of Markov kernels depends measurably on the parameter. -/
theorem measurable_product {A : Type} [MeasurableSpace A] {X : ℕ → Type}
    [∀ i, MeasurableSpace (X i)] (κ : ∀ i, Kernel A (X i)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable fun a => Measure.infinitePi fun i => κ i a := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := squareCylinders fun i => {s : Set (X i) | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet)
      fun i => MeasurableSet.univ) ?_
  rintro _ ⟨s,t,ht,rfl⟩
  have hm : ∀ i ∈ s, MeasurableSet (t i) := fun i _ => ht i (mem_univ i)
  have e : (fun a => Measure.infinitePi (fun i => κ i a) ((s : Set ℕ).pi t)) =
      fun a => ∏ i ∈ s, κ i a (t i) :=
    funext fun a => Measure.infinitePi_pi (μ := fun i => κ i a) hm
  rw [e]
  exact Finset.measurable_prod s fun i hi => (κ i).measurable_coe (hm i hi)

/-- The product kernel. -/
def product {A : Type} [MeasurableSpace A] {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel A (X i)) [∀ i, IsMarkovKernel (κ i)] : Kernel A ((i : ℕ) → X i) :=
  ⟨fun a => Measure.infinitePi fun i => κ i a,measurable_product κ⟩

instance {A : Type} [MeasurableSpace A] {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel A (X i)) [∀ i, IsMarkovKernel (κ i)] : IsMarkovKernel (product κ) :=
  ⟨fun a => by change IsProbabilityMeasure (Measure.infinitePi fun i => κ i a); infer_instance⟩

/-- Least n with property p, or 0. -/
def least (p : ℕ → Prop) : ℕ := if h : ∃ n, p n then Nat.find h else 0

theorem least_spec {p : ℕ → Prop} (h : ∃ n, p n) : p (least p) := by
  rw [least, dite_eq_left h]; exact Nat.find_spec h

theorem least_le {p : ℕ → Prop} {n : ℕ} (h : p n) : least p ≤ n := by
  rw [least, dite_eq_left ⟨n,h⟩]; exact Nat.find_min' _ h

theorem measurable_least {A : Type*} [MeasurableSpace A] {p : A → ℕ → Prop}
    (h : ∀ n, MeasurableSet {a | p a n}) : Measurable fun a => least (p a) := by
  have hE : MeasurableSet {a | ∃ n, p a n} := by
    have : {a | ∃ n, p a n} = ⋃ n, {a | p a n} := by ext; simp
    rw [this]; exact .iUnion h
  refine measurable_to_countable' fun n => ?_
  have e : (fun a => least (p a)) ⁻¹' {n} =
      ({a | p a n} ∩ ⋂ k ∈ Iio n, {a | p a k}ᶜ) ∪ ({a | ∃ n, p a n}ᶜ ∩ {_a | n = 0}) := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      mem_compl_iff, mem_Iio]
    constructor
    · intro ha
      by_cases hx : ∃ n, p a n
      · refine .inl ⟨ha ▸ least_spec hx,fun k hk hp => ?_⟩
        exact absurd (least_le hp) (by omega)
      · refine .inr ⟨hx,?_⟩
        rw [← ha, least, dite_eq_right hx]
    · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · refine le_antisymm (least_le h1) ?_
        by_contra hlt
        exact h2 _ (not_le.1 hlt) (least_spec ⟨n,h1⟩)
      · rw [least, dite_eq_right h1, h2]
  rw [e]
  exact ((h n).inter (.biInter (to_countable _) fun k _ => (h k).compl)).union
    (hE.compl.inter (.const _))

variable {V : Type} [MeasurableSpace V]

abbrev copies (ν : Measure V) : Measure (ℕ → V) := Measure.infinitePi fun _ => ν

theorem copies_eval (ν : Measure V) [IsProbabilityMeasure ν] (n : ℕ) :
    (copies ν).map (fun ω => ω n) = ν :=
  Measure.infinitePi_map_eval (μ := fun _ : ℕ => ν) n

theorem copies_all (ν : Measure V) [IsProbabilityMeasure ν] {p : V → Prop} (h : ∀ᵐ v ∂ν, p v) :
    ∀ᵐ ω ∂copies ν, ∀ n, p (ω n) := by
  refine ae_all_iff.2 fun n => ?_
  have h1 : ∀ᵐ v ∂(copies ν).map (fun ω => ω n), p v := by rwa [copies_eval]
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h1

theorem copies_pair (ν : Measure V) [IsProbabilityMeasure ν] {k n : ℕ} (h : k ≠ n) :
    (copies ν).map (fun ω => (ω k,ω n)) = ν.prod ν := by
  have h1 : iIndepFun (fun (i : ℕ) (ω : ℕ → V) => ω i) (copies ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ v => v) fun _ => measurable_id
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
    (measurable_pi_apply n).aemeasurable).1 (h1.indepFun h)
  rw [h2, copies_eval, copies_eval]

/-- If a set has positive mass, one of the copies lies in it. -/
theorem copies_meet (ν : Measure V) [IsProbabilityMeasure ν] {B : Set V} (hB : MeasurableSet B)
    (h : ν B ≠ 0) : ∀ᵐ ω ∂copies ν, ∃ n, ω n ∈ B := by
  have h1 : ∀ N : ℕ, copies ν {ω | ¬ ∃ n, ω n ∈ B} ≤ (ν Bᶜ) ^ N := fun N => by
    refine (measure_mono (t := (Finset.range N : Set ℕ).pi fun _ => Bᶜ)
      fun ω (hω : ¬ ∃ n, ω n ∈ B) n _ hn => hω ⟨n,hn⟩).trans (le_of_eq ?_)
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ => ν) fun _ _ => hB.compl]
    simp
  have h2 : ν Bᶜ < 1 := by
    rw [prob_compl_eq_one_sub hB]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2) h1) bot_le

/-- Finitely many classes among the copies: a new sample is above one of the copies. -/
theorem dominated (ν : Measure V) [IsProbabilityMeasure ν] {R : Set (V × V)} (hR : MeasurableSet R)
    (h : ∀ᵐ ω ∂copies ν, ∃ M, ∀ n, ∃ k < M, (ω k,ω n) ∈ R) :
    ∀ᵐ v ∂ν, ∀ᵐ ω ∂copies ν, ∃ n, (ω n,v) ∈ R := by
  let A : Set V := {v | ν ((fun a => (a,v)) ⁻¹' R) = 0}
  have hA : MeasurableSet A := measurable_measure_prodMk_right hR (measurableSet_singleton 0)
  have hpair : ∀ k n, k ≠ n → copies ν {ω | ω n ∈ A ∧ (ω k,ω n) ∈ R} = 0 := fun k n hkn => by
    have hm : MeasurableSet {q : V × V | q.2 ∈ A ∧ q ∈ R} := (measurable_snd hA).inter hR
    have h1 : (ν.prod ν) {q : V × V | q.2 ∈ A ∧ q ∈ R} = 0 := by
      rw [Measure.prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)]
      refine ae_of_all _ fun v => ?_
      by_cases hv : v ∈ A
      · exact measure_mono_null (fun a ha => ha.2) hv
      · have : (fun a => (a,v)) ⁻¹' {q : V × V | q.2 ∈ A ∧ q ∈ R} = ∅ := by
          ext a; simp [hv]
        change ν _ = 0
        rw [this, measure_empty]
    rw [← copies_pair ν hkn, Measure.map_apply
      ((measurable_pi_apply k).prodMk (measurable_pi_apply n)) hm] at h1
    exact h1
  let B : ℕ → Set (ℕ → V) := fun n => {ω | ∀ k < n, (ω k,ω n) ∉ R}
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    have : B n = ⋂ k ∈ Iio n, ((fun ω : ℕ → V => (ω k,ω n)) ⁻¹' R)ᶜ := by ext; simp [B]
    rw [this]
    exact .biInter (to_countable _) fun k _ =>
      (((measurable_pi_apply k).prodMk (measurable_pi_apply n)) hR).compl
  let C : ℕ → Set (ℕ → V) := fun n => ⋃ m ∈ Ici n, B m
  have hAB : ∀ n, ν A ≤ copies ν (C n) := fun n => by
    have h1 : ν A = copies ν ((fun ω => ω n) ⁻¹' A) := by
      conv_lhs => rw [← copies_eval ν n]
      exact Measure.map_apply (measurable_pi_apply n) hA
    rw [h1]
    refine measure_mono_ae ?_
    have h2 : ∀ᵐ ω ∂copies ν, ∀ k < n, ¬ (ω n ∈ A ∧ (ω k,ω n) ∈ R) :=
      ae_all_iff.2 fun k => (em (k < n)).elim
        (fun hk => (measure_eq_zero_iff_ae_notMem.1 (hpair k n hk.ne)).mono fun ω hω _ => hω)
        fun hk => ae_of_all _ fun _ h => absurd h hk
    filter_upwards [h2] with ω hω hωA
    exact mem_biUnion (show n ∈ Ici n from le_refl n) fun k hk hkR => hω k hk ⟨hωA,hkR⟩
  have hC0 : copies ν (⋂ n, C n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    rintro ⟨M,hM⟩
    obtain ⟨m,hm,hb⟩ := mem_iUnion₂.1 (mem_iInter.1 hω M)
    obtain ⟨k,hk,hr⟩ := hM m
    exact hb k (hk.trans_le hm) hr
  have hlim := tendsto_measure_iInter_atTop (μ := copies ν) (s := C)
    (fun n => (MeasurableSet.biUnion (to_countable _) fun m _ => hBm m).nullMeasurableSet)
    (fun a b hab => biUnion_subset_biUnion_left fun m hm => le_trans hab hm)
    ⟨0,measure_ne_top _ _⟩
  rw [hC0] at hlim
  have hA0 : ν A = 0 := le_antisymm (ge_of_tendsto' hlim hAB) bot_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with v hv
  exact copies_meet ν (measurable_prodMk_right hR) hv

end CriticalFK.P598
