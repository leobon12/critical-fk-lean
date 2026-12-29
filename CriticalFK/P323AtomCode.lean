import CriticalFK.S14DefsKernels
import ChargeContinuity.A5Proj

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P323

abbrev AtomCode (Y : Type*) := ℕ × (ℕ → Y)

def carrier {Y : Type*} (a : AtomCode Y) : Set Y :=
  {y | ∃ j, j < a.1 ∧ a.2 j = y}

def GoodCode {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (a : AtomCode Y) : Prop :=
  0 < a.1 ∧ Set.InjOn a.2 (Set.Iio a.1) ∧
    (∀ j, j < a.1 → 0 < ν {a.2 j}) ∧ ν (carrier a) = 1

variable {L Y : Type*} [MeasurableSpace L] [MeasurableSpace Y]
    [StandardBorelSpace Y]

theorem measurable_carrier {n : L → ℕ} {f : L → ℕ → Y}
    (hn : Measurable n) (hf : ∀ j, Measurable fun l => f l j) :
    MeasurableSet {p : L × Y | p.2 ∈ carrier (n p.1, f p.1)} := by
  change MeasurableSet {p : L × Y | ∃ j, j < n p.1 ∧ f p.1 j = p.2}
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun j =>
    (measurableSet_lt measurable_const (hn.comp measurable_fst)).inter
      (measurableSet_eq_fun ((hf j).comp measurable_fst) measurable_snd)

theorem measurable_singleton_mass (ν : Kernel L Y) [IsSFiniteKernel ν]
    {f : L → Y} (hf : Measurable f) : Measurable fun l => ν l {f l} := by
  have h := Kernel.measurable_kernel_prodMk_left (κ := ν)
    (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
  convert h using 1
  ext l
  congr 1
  ext y
  simp only [mem_singleton_iff, mem_preimage, mem_ofPred_eq]
  exact eq_comm

theorem measurable_carrier_mass (ν : Kernel L Y) [IsSFiniteKernel ν]
    {n : L → ℕ} {f : L → ℕ → Y}
    (hn : Measurable n) (hf : ∀ j, Measurable fun l => f l j) :
    Measurable fun l => ν l (carrier (n l, f l)) :=
  Kernel.measurable_kernel_prodMk_left (measurable_carrier hn hf)

theorem measurableSet_goodCode (ν : Kernel L Y) [IsSFiniteKernel ν] :
    MeasurableSet {p : L × AtomCode Y | GoodCode (ν p.1) p.2} := by
  have hn : Measurable fun p : L × AtomCode Y => p.2.1 := measurable_snd.fst
  have hf (j : ℕ) : Measurable fun p : L × AtomCode Y => p.2.2 j :=
    (measurable_pi_apply j).comp measurable_snd.snd
  have hp (j : ℕ) : Measurable fun p : L × AtomCode Y => ν p.1 {p.2.2 j} :=
    measurable_singleton_mass (ν.comap Prod.fst measurable_fst) (hf j)
  have hm : Measurable fun p : L × AtomCode Y => ν p.1 (carrier p.2) :=
    measurable_carrier_mass (ν.comap Prod.fst measurable_fst) hn hf
  have hi : MeasurableSet {p : L × AtomCode Y |
      ∀ i j, i < p.2.1 → j < p.2.1 → p.2.2 i = p.2.2 j → i = j} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.imp (measurableSet_lt measurable_const hn)
        (MeasurableSet.imp (measurableSet_lt measurable_const hn)
          (MeasurableSet.imp (measurableSet_eq_fun (hf i) (hf j)) (.const _)))
  have hpos : MeasurableSet {p : L × AtomCode Y |
      ∀ j, j < p.2.1 → 0 < ν p.1 {p.2.2 j}} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      MeasurableSet.imp (measurableSet_lt measurable_const hn)
        (measurableSet_lt measurable_const (hp j))
  convert (measurableSet_lt (measurable_const (a := 0)) hn).inter
    (hi.inter (hpos.inter (measurableSet_eq_fun hm (measurable_const (a := 1))))) using 1
  ext p
  simp only [GoodCode, mem_inter_iff, mem_ofPred_eq, Set.InjOn, mem_Iio]
  constructor
  · rintro ⟨h0, hi, hp, hm⟩
    exact ⟨h0, fun i j hi' hj' => hi hi' hj', hp, hm⟩
  · rintro ⟨h0, hi, hp, hm⟩
    exact ⟨h0, fun i hi' j hj' => hi i j hi' hj', hp, hm⟩

#print axioms ChargeContinuity.A5.exists_selection
end CriticalFK.P323
