import CriticalFK.P166Cells
import CriticalFK.P166JumpTests
import CriticalFK.P166System
import CriticalFK.S08DefsFamilies

/-! Families of routes as a system of tests. The index set is finite or countable. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166
open S08 F14

section
variable {W V B Z : Type} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B]
  [MeasurableSpace Z] (S : Sys W V B Z)

lemma Sys.measurableSet_marked (P : ℕ → ℝ) (b : ℕ → B) :
    MeasurableSet {x : (ℕ → W) × V | S.Marked P b x.1 x.2} := by
  unfold Sys.Marked
  simp only [eventually_atTop, ofPred_forall, ofPred_exists]
  refine .iInter fun τ => .iUnion fun N => .iInter fun n => .iInter fun _ => ?_
  have hr : MeasurableSet {q : W × ℕ | S.rel τ (P n) (b n) q.1 q.2} := by
    have : Measurable fun q : W × ℕ => S.rel τ (P n) (b n) q.1 q.2 :=
      measurable_from_prod_countable_left fun i => measurableSet_setOfPred.1 (S.rel_meas τ (P n) (b n) i)
    exact measurableSet_setOfPred.2 this
  have hm : Measurable fun x : (ℕ → W) × V => (x.1 n, S.cell τ x.2) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((S.cell_meas τ).comp measurable_snd)
  exact hr.preimage hm
end

variable {J : Type} [Encodable J]

def famCell (τ : ℕ) (v : J → S07.CornerPath) : ℕ :=
  match Encodable.decode (α := J × Bool × ℕ × ℕ) τ with
  | none => 0
  | some (j, false, m) => pathCell m (v j)
  | some (j, true, m) => jumpCell m (v j)

def famRel (τ : ℕ) (P : ℝ) (b : J → SideLengths) (w : J → PeelingSequence) (i : ℕ) : Prop :=
  match Encodable.decode (α := J × Bool × ℕ × ℕ) τ with
  | none => True
  | some (j, false, m) => 1 < P → PathRel m P (b j) (w j) i
  | some (j, true, m) => JumpRel m P (b j) (w j) i

lemma measurable_famCell (τ : ℕ) : Measurable (famCell (J := J) τ) := by
  unfold famCell
  rcases Encodable.decode (α := J × Bool × ℕ × ℕ) τ with _ | ⟨j, _ | _, m⟩
  · exact measurable_const
  · exact (measurable_pathCell m).comp (measurable_pi_apply j)
  · exact (measurable_jumpCell m).comp (measurable_pi_apply j)

lemma measurableSet_famRel (τ : ℕ) (P : ℝ) (b : J → SideLengths) (i : ℕ) :
    MeasurableSet {w | famRel τ P b w i} := by
  unfold famRel
  rcases Encodable.decode (α := J × Bool × ℕ × ℕ) τ with _ | ⟨j, _ | _, m⟩
  · exact MeasurableSet.const _
  · by_cases hP : 1 < P
    · simp only [hP, true_imp_iff]
      exact (measurableSet_pathRel m hP (b j) i).preimage (measurable_pi_apply j)
    · simp only [hP, false_imp_iff]; exact MeasurableSet.const _
  · exact (measurableSet_jumpRel m P (b j) i).preimage (measurable_pi_apply j)

/-- All tests of a family succeed exactly if every route is marked. -/
theorem famRel_iff {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) {b : ℕ → J → SideLengths}
    {w : ℕ → J → PeelingSequence} {v : J → S07.CornerPath} :
    (∀ τ, ∀ᶠ n in atTop, famRel τ (P n) (b n) (w n) (famCell τ v)) ↔
      ∀ j, MarkedPreterminal P (fun n => b n j) (fun n => w n j) (v j) := by
  constructor
  · intro H j
    refine ⟨preterminal_iff.2 fun m => ?_, jumps_iff.2 fun m => ?_⟩
    · have := H (Encodable.encode (j, false, m))
      simp only [famRel, famCell, Encodable.encodek] at this
      exact this.mono fun n hn => hn (hP n)
    · have := H (Encodable.encode (j, true, m))
      simpa only [famRel, famCell, Encodable.encodek] using this
  · intro H τ
    unfold famRel famCell
    rcases Encodable.decode (α := J × Bool × ℕ × ℕ) τ with _ | ⟨j, _ | _, m⟩
    · exact .of_forall fun _ => trivial
    · exact (preterminal_iff.1 (H j).1 m).mono fun n hn _ => hn
    · exact jumps_iff.1 (H j).2 m

/-- A system of route families; `start b j` are the side lengths of the route `j`. -/
def famSys {B Z : Type} [MeasurableSpace B] [MeasurableSpace Z] (start : B → J → SideLengths)
    (κ : B → Measure (J → PeelingSequence)) (κ' : Z → Measure (J → S07.CornerPath))
    (prob : ∀ b, IsProbabilityMeasure (κ b)) (prob' : ∀ z, IsProbabilityMeasure (κ' z))
    (meas' : Measurable κ') (Conv : (ℕ → ℝ) → (ℕ → B) → Z → Prop)
    (sub : ∀ {P b z ι}, StrictMono ι → Conv P b z → Conv (P ∘ ι) (b ∘ ι) z) :
    Sys (J → PeelingSequence) (J → S07.CornerPath) B Z where
  κ := κ
  κ' := κ'
  prob := prob
  prob' := prob'
  meas' := meas'
  cell := famCell
  cell_meas := measurable_famCell
  rel := fun τ P b w i => famRel τ P (start b) w i
  rel_meas := fun τ P b i => measurableSet_famRel τ P (start b) i
  Conv := Conv
  sub := sub

/-- A dead route is marked by every sequence. -/
lemma empty_marked (P : ℕ → ℝ) (b : ℕ → SideLengths) (w : ℕ → PeelingSequence) :
    MarkedPreterminal P b w emptyCorner :=
  ⟨fun h hh => absurd hh (by simp [emptyCorner]), fun t _ ht => absurd ht.2.1 (by simp [emptyCorner])⟩

end CriticalFK.P166
