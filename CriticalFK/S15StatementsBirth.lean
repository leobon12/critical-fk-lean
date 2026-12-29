import CriticalFK.S15StatementsGerms

noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S15

/-- U8.4-birth, p.144. The pair of full inputs really is conditionally iid over
the LOCAL field pair. Its marginal is the actual extraction law. This identity
is a conclusion on the owner-supplied pair laws, not a field of the data record.
The later kernel comparison retains the full primary and embedded inputs.
from: P6.1, P5.16; disintegration on the fixed uncompleted Borel model. -/
def U8_4_birth_conditioning {Ω D E L V : Type} [MeasurableSpace Ω]
    [MeasurableSpace L] [MeasurableSpace V]
    (d : GermData Ω) (b : FreshKernelComparison Ω D E L V) : Prop :=
  IsProbabilityMeasure d.law ∧ Measurable d.fields ∧
  ∀ (x : ℂ) (n : ℕ),
    Measurable (d.localFields x n) ∧
    ∃ κ : Kernel (LocalPair (germWindow x n)) Ω,
      IsMarkovKernel κ ∧
      d.law.map (fun ω => (d.localFields x n ω, ω)) =
        (d.law.map (d.localFields x n)) ⊗ₘ κ ∧
      b.pairLaw x n =
        (d.law.map (d.localFields x n)).bind (fun f => (κ f).prod (κ f))

/-- U8.4-birth, p.144. A JOINT marked projection/payload reroot identity gives
the same supported conditional kernel after rerooting. This general uniqueness
lemma is used only after the exact-size identity has been proved for real atoms.
It does not infer a conditional independence from marginal cyclic symmetry.
from: exact joint reroot identity; uniqueness of disintegration. -/
def U8_4_birth_disintegration : Prop :=
  ∀ (L V : Type) [MeasurableSpace L] [MeasurableSpace V] [StandardBorelSpace V]
    (P : Measure V) [IsProbabilityMeasure P]
    (G : V → L) (r : V → V) (κ κr : Kernel L V)
    [IsMarkovKernel κ] [IsMarkovKernel κr],
    Measurable G → Measurable r →
    P.map (fun v => (G (r v), r v)) = P.map (fun v => (G v, v)) →
    P.map (fun v => (G v, v)) = (P.map G) ⊗ₘ κ →
    P.map (fun v => (G (r v), r v)) = (P.map G) ⊗ₘ κr →
    ∀ᵐ l ∂P.map G, κ l = κr l

end CriticalFK.S15
