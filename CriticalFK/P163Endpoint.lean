import CriticalFK.P163WordLengths

/-! The endpoint density is a measurable function of the stopped path.
On compact survival events, every discrete prefix is admissible. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

instance countable_lengths : Countable SideLengths :=
  Function.Injective.countable (f := fun b : SideLengths => (b.left, b.right))
    (by rintro ⟨a,b⟩ ⟨c,d⟩ h; cases h; rfl)

def scaledStart (P : ℝ) (b : SideLengths) : ℝ × ℝ :=
  ((b.left : ℝ) / P, (b.right : ℝ) / P)

lemma scaledWord_eval {n : ℕ} {P : ℝ} (hP : 1 < P) (z : ℝ × ℝ)
    (w : Fin n → RawMove) (t : ℝ≥0) :
    vectorEval (scaledWordPath P z w) t =
      (z.1 + (wordVector w ⌊t / clockMesh P⌋₊).1 / P,
       z.2 + (wordVector w ⌊t / clockMesh P⌋₊).2 / P) := by
  have hm := clockMesh_pos hP
  simp only [vectorEval, scaledWordPath, GMCTilings.stepPath, clockMesh] at *
  simp only [dite_eq_left hm, GMCTilings.stepFun]
  rfl

lemma scaledWord_grid {n : ℕ} {P : ℝ} (hP : 1 < P) (z : ℝ × ℝ)
    (w : Fin n → RawMove) (j : ℕ) :
    vectorEval (scaledWordPath P z w) ((j : ℝ≥0) * clockMesh P) =
      (z.1 + (wordVector w j).1 / P, z.2 + (wordVector w j).2 / P) := by
  rw [scaledWord_eval hP, mul_div_cancel_right₀ _ (ne_of_gt (clockMesh_pos hP))]
  simp

lemma grid_le_cut {P : ℝ} (hP : 1 < P) (h : ℝ≥0)
    {j : ℕ} (hj : j ≤ ⌊F05.peelingTime P * (h : ℝ)⌋₊) :
    (j : ℝ≥0) * clockMesh P ≤ h := by
  rw [← floor_clock hP h] at hj
  exact (le_div_iff₀ (clockMesh_pos hP)).mp
    ((Nat.cast_le.mpr hj).trans (Nat.floor_le (show 0 ≤ h / clockMesh P from zero_le)))

lemma compact_wordEndpoint {P : ℝ} (hP : 1 < P) (b : SideLengths)
    (h : ℝ≥0) (δ M : ℝ) (hδ : 0 < δ)
    (w : Fin ⌊F05.peelingTime P * (h : ℝ)⌋₊ → RawMove)
    (hw : CompactSurvival h δ M (scaledWordPath P (scaledStart P b) w)) :
    ∃ c, wordEndpoint b w = some c := by
  apply wordEndpoint_exists
  intro j hj
  have hl := (hw _ (grid_le_cut hP h hj) 0).1
  have hr := (hw _ (grid_le_cut hP h hj) 1).1
  have he := scaledWord_grid hP (scaledStart P b) w j
  have he₀ := congrArg Prod.fst he
  have he₁ := congrArg Prod.snd he
  simp only [vectorEval] at he₀ he₁
  change _ = (b.left : ℝ) / P + (wordVector w j).1 / P at he₀
  change _ = (b.right : ℝ) / P + (wordVector w j).2 / P at he₁
  rw [he₀, ← add_div] at hl
  rw [he₁, ← add_div] at hr
  have hp : 0 < P := by linarith
  constructor
  · have hh := (le_div_iff₀ hp).mp (hδ.le.trans hl)
    simpa only [zero_mul, lengthPair, Prod.fst_add] using hh
  · have hh := (le_div_iff₀ hp).mp (hδ.le.trans hr)
    simpa only [zero_mul, lengthPair, Prod.snd_add] using hh

lemma endpoint_at_cut {P : ℝ} (hP : 1 < P) (b : SideLengths)
    (h : ℝ≥0) (w : Fin ⌊F05.peelingTime P * (h : ℝ)⌋₊ → RawMove)
    {c : SideLengths} (hc : wordEndpoint b w = some c) :
    vectorEval (scaledWordPath P (scaledStart P b) w) h = scaledStart P c := by
  rw [scaledWord_eval hP, floor_clock hP h]
  have he := wordEndpoint_eval b w hc
  have hl := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  simp only [lengthPair, Prod.fst_add, Prod.snd_add] at hl hr
  simp only [scaledStart, ← add_div, ← hl, ← hr]

def pathEndpoint (P : ℝ) (h : ℝ≥0) (p : VectorPath) : SideLengths :=
  ⟨⌊P * p h 0⌋₊, ⌊P * p h 1⌋₊⟩

lemma measurable_pathEndpoint (P : ℝ) (h : ℝ≥0) : Measurable (pathEndpoint P h) := by
  have hpair : Measurable (fun p : VectorPath => (⌊P * p h 0⌋₊, ⌊P * p h 1⌋₊)) :=
    ((measurable_const.mul ((PiLp.continuous_apply 2 _ 0).measurable.comp
      (GMCTilings.CadlagPath.measurable_eval h))).nat_floor).prodMk
      ((measurable_const.mul ((PiLp.continuous_apply 2 _ 1).measurable.comp
        (GMCTilings.CadlagPath.measurable_eval h))).nat_floor)
  exact (measurable_of_countable (fun q : ℕ × ℕ => (⟨q.1, q.2⟩ : SideLengths))).comp hpair

lemma pathEndpoint_eq {P : ℝ} (hP : 1 < P) (b : SideLengths)
    (h : ℝ≥0) (w : Fin ⌊F05.peelingTime P * (h : ℝ)⌋₊ → RawMove)
    {c : SideLengths} (hc : wordEndpoint b w = some c) :
    pathEndpoint P h (scaledWordPath P (scaledStart P b) w) = c := by
  have he := endpoint_at_cut hP b h w hc
  have hl := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  simp only [vectorEval] at hl hr
  change _ = (c.left : ℝ) / P at hl
  change _ = (c.right : ℝ) / P at hr
  have hp : P ≠ 0 := ne_of_gt (lt_trans zero_lt_one hP)
  simp only [pathEndpoint, hl, hr, mul_div_cancel₀ _ hp, Nat.floor_natCast]

def pathLikelihood (P : ℝ) (b : SideLengths) (h : ℝ≥0) (p : VectorPath) : ℝ≥0∞ :=
  ENNReal.ofReal (S03.f (pathEndpoint P h p).perimeter / S03.f b.perimeter)

lemma measurable_pathLikelihood (P : ℝ) (b : SideLengths) (h : ℝ≥0) :
    Measurable (pathLikelihood P b h) := by
  exact (measurable_of_countable
    (fun c : SideLengths => ENNReal.ofReal (S03.f c.perimeter / S03.f b.perimeter))).comp
      (measurable_pathEndpoint P h)

lemma wordLikelihood_on_compact {P : ℝ} (hP : 1 < P) (b : SideLengths)
    (h : ℝ≥0) (δ M : ℝ) (hδ : 0 < δ)
    (w : Fin ⌊F05.peelingTime P * (h : ℝ)⌋₊ → RawMove)
    (hw : CompactSurvival h δ M (scaledWordPath P (scaledStart P b) w)) :
    wordLikelihood S03.f b w = pathLikelihood P b h (scaledWordPath P (scaledStart P b) w) := by
  obtain ⟨c, hc⟩ := compact_wordEndpoint hP b h δ M hδ w hw
  simp only [wordLikelihood, hc, pathLikelihood, pathEndpoint_eq hP b h w hc]

#print axioms wordLikelihood_on_compact
end CriticalFK.P163
