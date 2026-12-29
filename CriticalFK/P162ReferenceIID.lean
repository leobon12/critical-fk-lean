import CriticalFK.P162Reference
import CriticalFK.P162CauchyGrid

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma eq_infinitePi_of_prefix {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {μ : Measure (ℕ → X)}
    (hm : ∀ n, μ.map (fun w (i : Fin n) => w i) = Measure.pi (fun _ : Fin n => ρ)) :
    μ = Measure.infinitePi (fun _ : ℕ => ρ) := by
  have hμ : IsProjectiveLimit μ (fun I : Finset ℕ => Measure.pi (fun _ : I => ρ)) := by
    intro I
    let N := I.sup id + 1
    let j : I → Fin N := fun i => ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
    have hj : Function.Injective j := by
      intro i k h
      exact Subtype.ext (congrArg Fin.val h)
    let f : (Fin N → X) → I → X := fun w i => w (j i)
    have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have hp : Measurable (fun w : ℕ → X => fun i : Fin N => w i) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    calc
      μ.map I.restrict = (μ.map (fun w (i : Fin N) => w i)).map f := by
        rw [Measure.map_map hf hp]
        rfl
      _ = Measure.pi (fun _ : I => ρ) := by
        rw [hm N, ← Measure.infinitePi_eq_pi]
        change (Measure.infinitePi (fun _ : Fin N => ρ)).map (fun w i => w (j i)) = _
        rw [Measure.map_infinitePi_infinitePi_of_inj hj, Measure.infinitePi_eq_pi]
  apply hμ.unique
  intro I
  exact Measure.infinitePi_map_restrict (I := I) _

lemma rawSequence_eq_infinitePi (h : S08.E5_1) :
    rawSequenceLaw = Measure.infinitePi
      (fun _ : ℕ => rawMoveLaw S03.cStar S03.f S03.gTilde) := by
  let _ := rawMove_probability h
  exact eq_infinitePi_of_prefix _ (rawSequence_spec h).2

def scaledMove (P : ℝ) (a : RawMove) : ℝ × ℝ :=
  ((rawVector a).1 / P, (rawVector a).2 / P)

def scaledMoveLaw (P : ℝ) : Measure (ℝ × ℝ) :=
  (rawMoveLaw S03.cStar S03.f S03.gTilde).map (scaledMove P)

lemma measurable_scaledMove (P : ℝ) : Measurable (scaledMove P) := measurable_of_countable _

lemma reference_sumPath (P : ℝ) (z : ℝ × ℝ) (w : RawSequence) :
    rawSequencePath P z w = sumPath (Real.toNNReal (1 / F05.peelingTime P)) z
      (fun i => scaledMove P (w i)) := by
  unfold rawSequencePath sumPath
  congr 1
  funext j
  congr 1
  ext i
  fin_cases i <;> simp [pairVector, scaledMove, Finset.sum_div, Prod.fst_sum, Prod.snd_sum]

theorem reference_path_iid_law (h : S08.E5_1) (P : ℝ) (z : ℝ × ℝ) :
    rawSequenceLaw.map (rawSequencePath P z) =
      (Measure.infinitePi (fun _ : ℕ => scaledMoveLaw P)).map
        (sumPath (Real.toNNReal (1 / F05.peelingTime P)) z) := by
  let _ := rawMove_probability h
  rw [rawSequence_eq_infinitePi h]
  have hs : Measurable (fun w : RawSequence => fun i => scaledMove P (w i)) :=
    measurable_pi_iff.mpr fun i => (measurable_scaledMove P).comp (measurable_pi_apply i)
  rw [show (fun _ : ℕ => scaledMoveLaw P) =
      (fun _ : ℕ => (rawMoveLaw S03.cStar S03.f S03.gTilde).map (scaledMove P)) from rfl,
    ← Measure.infinitePi_map_pi _ (fun _ => measurable_scaledMove P),
    Measure.map_map (measurable_sumPath _ z) hs]
  congr 1
  funext w
  exact reference_sumPath P z w

end CriticalFK.P162
