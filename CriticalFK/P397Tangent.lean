import CriticalFK.S20StatementsLaws

/-! The sigma algebra of the tangent records is the Borel algebra, and the
observation of a tangent record on an integer path is measurable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P397
open S20

instance tangent_borel : BorelSpace TangentRecord := by
  refine ⟨?_⟩
  refine Eq.trans ?_ (borel_comap (f := fun w : TangentRecord =>
    (w.windows, w.offsets, w.oscillation))).symm
  rw [← BorelSpace.measurable_eq (α := (ℕ → Bool → S08.VectorPath) ×
    (ℕ → Bool → Fin 2 → EReal) × (ℕ → ℝ≥0∞))]
  rfl

lemma measurable_coord (t : ℤ) (a : Fin 2) : Measurable (fun X : IntegerPath => X t a) :=
  (measurable_pi_apply (X := fun _ : Fin 2 => ℤ) a).comp
    (measurable_pi_apply (X := fun _ : ℤ => Fin 2 → ℤ) t)

lemma measurable_window (t : ℤ) (r P : ℝ) (j : ℕ) (b : Bool) :
    Measurable (fun X : IntegerPath => (observeTangent X t r P).windows j b) := by
  unfold observeTangent
  dsimp only
  apply (GMCTilings.CadlagPath.measurable_stepPath _).comp
  apply Measurable.of_eval
  intro k
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp (Measurable.of_eval fun a => ?_)
  exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    ((measurable_coord _ a).sub (measurable_coord _ a))).div_const P

lemma measurable_offset (t : ℤ) (r P : ℝ) (j : ℕ) (b : Bool) (a : Fin 2) :
    Measurable (fun X : IntegerPath => (observeTangent X t r P).offsets j b a) :=
  measurable_coe_real_ereal.comp (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    ((measurable_coord _ a).sub (measurable_coord _ a))).div_const P)

lemma measurable_sup {ι : Type*} (s : Finset ι) (f : ι → IntegerPath → ℕ)
    (h : ∀ i, Measurable (f i)) : Measurable (fun X => s.sup fun i => f i X) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp only [Finset.sup_insert]; exact (h i).sup ih

lemma measurable_oscillation (t : ℤ) (r P : ℝ) (j : ℕ) :
    Measurable (fun X : IntegerPath => (observeTangent X t r P).oscillation j) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ P)
  refine (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp ?_
  refine measurable_sup _ _ fun k => measurable_sup _ _ fun a => ?_
  exact (measurable_of_countable Int.natAbs).comp
    ((measurable_coord _ a).sub (measurable_coord _ a))

theorem TangentMeasurability_of : CriticalFK.S20.TangentMeasurability := by
  refine ⟨inferInstance, fun t r P => ?_⟩
  refine measurable_comap_iff.mpr ?_
  exact (Measurable.of_eval fun j => Measurable.of_eval fun b => measurable_window t r P j b).prodMk
    ((Measurable.of_eval fun j => Measurable.of_eval fun b => Measurable.of_eval fun a =>
      measurable_offset t r P j b a).prodMk
      (Measurable.of_eval fun j => measurable_oscillation t r P j))

end CriticalFK.P397
