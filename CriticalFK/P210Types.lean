import IGBlueprint.Lib.N15_5LeftFree
import IGBlueprint.Lib.N15_5FinWeight
import IGBlueprint.Lib.N15_5FinContact
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N7_3Pocket

/-! P210 (Lemma 6.5): the types of the nodes of the pocket tree at `κ = 4`, with their explicit
boundary data and means.

`root`: zero data, word `(-1; -1)`. `side s`: data zero on the ray of `s`, and `λ` with the sign of
the other side on the other ray; the level line touches the ray of `s` only. `cell s`: the
constant `s.sign * λ`; nothing is drawn. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint InteractingSLE.Impl

inductive Ty | root | side (s : Side) | cell (s : Side)

namespace Ty

/-- Something is drawn in the node. -/
def live : Ty → Prop
  | cell _ => False
  | _ => True

def word : Ty → Word
  | root => .adjacent (-1) (-1)
  | side .left => .adjacent (-1) 0
  | side .right => .adjacent 0 (-1)
  | cell _ => .adjacent 0 0

/-- The boundary data off zero. -/
def bd : Ty → ℝ → ℝ
  | root => fun _ => 0
  | side .left => fun x => if x < 0 then 0 else lam 4
  | side .right => fun x => if x < 0 then -lam 4 else 0
  | cell s => fun _ => s.sign * lam 4

/-- The bounded harmonic function with these data. -/
def mean : Ty → ℂ → ℝ
  | root => fun _ => 0
  | side .left => fun z => lam 4 * jumpExt 0 z
  | side .right => fun z => lam 4 * jumpExt 0 z + -lam 4
  | cell s => fun _ => s.sign * lam 4

/-- The law of the field of the node, in its chart. -/
def law (τ : Ty) : Measure HField := gffLaw hWin τ.mean

/-- The type of the pocket on the side `σ` of the curve of a node. -/
def ct : Ty → Side → Ty
  | root, σ => side σ.opp
  | side s, σ => if σ = s then side s.opp else cell σ
  | cell s, _ => cell s

theorem word_ready (τ : Ty) : τ.word.ready := by
  rcases τ with _ | s | s
  · exact Lib.N37_3.adjacent_ready (by norm_num) (by norm_num)
  · cases s <;> exact Lib.N37_3.adjacent_ready (by norm_num) (by norm_num)
  · exact Lib.N37_3.adjacent_ready (by norm_num) (by norm_num)

theorem word_legal (τ : Ty) : τ.word.legal := by
  rcases τ with _ | s | s
  · exact Lib.N15_5.legal_adjacent (by norm_num) (by norm_num)
  · cases s <;> exact Lib.N15_5.legal_adjacent (by norm_num) (by norm_num)
  · exact Lib.N15_5.legal_adjacent (by norm_num) (by norm_num)

theorem ordinary_four : ordinary 4 := ⟨by norm_num, le_rfl⟩

theorem lam_four : lam 4 = π / 2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  show Real.pi / Real.sqrt 4 = _
  rw [h]

theorem lam_pos : 0 < lam 4 := by rw [lam_four]; positivity

theorem chi_four : chi 4 = 0 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  show 2 / Real.sqrt 4 - Real.sqrt 4 / 2 = 0
  rw [h]; norm_num

/-- The word of a live node has the data of its type. -/
theorem heights_eq {τ : Ty} (h : τ.live) {x : ℝ} (hx : x ≠ 0) : τ.word.heights 4 x = τ.bd x := by
  rcases τ with _ | s | s
  · show (Word.adjacent (-1) (-1)).heights 4 x = 0
    rw [Lib.N15_5Fin.heights_adjacent 4 _ _ hx]; split_ifs <;> ring
  · cases s
    · show (Word.adjacent (-1) 0).heights 4 x = if x < 0 then 0 else lam 4
      rw [Lib.N15_5Fin.heights_adjacent 4 _ _ hx]; split_ifs <;> ring
    · show (Word.adjacent 0 (-1)).heights 4 x = if x < 0 then -lam 4 else 0
      rw [Lib.N15_5Fin.heights_adjacent 4 _ _ hx]; split_ifs <;> ring
  · exact h.elim

theorem word_marks (τ : Ty) : τ.word.marks = {0} := by
  have h : ∀ l q : ℝ, (Word.adjacent l q).marks = {0} := fun l q =>
    Subset.antisymm (Lib.N15_5Fin.adjacent_marks l q) (singleton_subset_iff.2 (Or.inl rfl))
  rcases τ with _ | s | s
  · exact h _ _
  · cases s <;> exact h _ _
  · exact h _ _

theorem mean_ext (τ : Ty) :
    InteractingSLE.IsBoundedHarmonicExtension τ.bd {0} τ.mean := by
  have hJ := harmonicOnNhd_jumpExt 0
  have hL : ∀ x : ℝ, x ∉ ({0} : Set ℝ) →
      Tendsto (jumpExt 0) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (if 0 ≤ x then 1 else 0)) :=
    fun x hx => tendsto_jumpExt fun h => hx h.symm
  have hb : ∀ z ∈ QuantumZipper.H, |lam 4 * jumpExt 0 z| ≤ lam 4 := fun z hz => by
    rw [abs_mul, abs_of_pos lam_pos]
    exact mul_le_of_le_one_right lam_pos.le (abs_jumpExt_le 0 hz)
  rcases τ with _ | s | s
  · exact ⟨InnerProductSpace.harmonicOnNhd_const 0, ⟨0, fun z _ => by simp [mean]⟩,
      fun x _ => tendsto_const_nhds⟩
  · cases s
    · refine ⟨harmonicOnNhd_const_mul _ hJ, ⟨_, hb⟩, fun x hx => ?_⟩
      have h := (hL x hx).const_mul (lam 4)
      refine (h.congr fun _ => rfl).trans (le_of_eq ?_)
      show 𝓝 _ = 𝓝 (if x < 0 then 0 else lam 4)
      by_cases h0 : x < 0
      · rw [ite_eq_left h0, ite_eq_right (not_le.2 h0), mul_zero]
      · rw [ite_eq_right h0, ite_eq_left (not_lt.1 h0), mul_one]
    · refine ⟨(harmonicOnNhd_const_mul _ hJ).add (InnerProductSpace.harmonicOnNhd_const _),
        ⟨lam 4 + lam 4, fun z hz => ?_⟩, fun x hx => ?_⟩
      · refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_pos lam_pos]
        exact add_le_add (hb z hz) le_rfl
      · have h := ((hL x hx).const_mul (lam 4)).add_const (-lam 4)
        refine (h.congr fun _ => rfl).trans (le_of_eq ?_)
        show 𝓝 _ = 𝓝 (if x < 0 then -lam 4 else 0)
        by_cases h0 : x < 0
        · rw [ite_eq_left h0, ite_eq_right (not_le.2 h0), mul_zero, zero_add]
        · rw [ite_eq_right h0, ite_eq_left (not_lt.1 h0), mul_one, add_neg_cancel]
  · exact ⟨InnerProductSpace.harmonicOnNhd_const _, ⟨|s.sign * lam 4|, fun z _ => le_rfl⟩,
      fun x _ => tendsto_const_nhds⟩

theorem mean_harm (τ : Ty) : Harmonic H τ.mean := τ.mean_ext.1

theorem mean_cont (τ : Ty) : ContinuousOn τ.mean H := fun z hz =>
  (τ.mean_harm z hz).1.continuousAt.continuousWithinAt

theorem mean_loc (τ : Ty) : LocallyIntegrableOn τ.mean (points hWin) :=
  (show ContinuousOn τ.mean (points hWin) from τ.mean_cont).locallyIntegrableOn
    hWin.isOpen.measurableSet

/-- `|mean| ≤ λ`. -/
theorem abs_mean_le (τ : Ty) {z : ℂ} (hz : z ∈ H) : |τ.mean z| ≤ lam 4 := by
  obtain ⟨h0, h1⟩ := jumpExt_mem_Icc 0 hz
  have hl := lam_pos
  rcases τ with _ | s | s
  · simpa [mean] using hl.le
  · cases s
    · show |lam 4 * jumpExt 0 z| ≤ lam 4
      rw [abs_le]; constructor <;> nlinarith
    · show |lam 4 * jumpExt 0 z + -lam 4| ≤ lam 4
      rw [abs_le]; constructor <;> nlinarith
  · show |s.sign * lam 4| ≤ lam 4
    cases s <;> simp [Side.sign, abs_of_pos hl]

/-- A live node has the field of its word. -/
theorem word_field {τ : Ty} (h : τ.live) : τ.word.field 4 = τ.law := by
  have h1 := Lib.N37_3.mean_spec 4 τ.word
  have h2 : InteractingSLE.IsBoundedHarmonicExtension (τ.word.heights 4) τ.word.marks τ.mean := by
    refine ⟨τ.mean_ext.1, τ.mean_ext.2.1, fun x hx => ?_⟩
    rw [word_marks] at hx
    rw [heights_eq h hx]
    exact τ.mean_ext.2.2 x hx
  refine Lib.N7_3Pocket.gffLaw_congr fun z hz => ?_
  exact InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
    (by rw [word_marks]; exact finite_singleton 0) h2 h1 hz

instance (τ : Ty) : IsProbabilityMeasure τ.law :=
  (Lib.N25_2.gff_gffLaw Lib.N4_1.hWin_adm' τ.mean_loc).1

end Ty
end CriticalFK.P210
