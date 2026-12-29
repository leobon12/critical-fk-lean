import CriticalFK.P469Unique
import CriticalFK.P156Sums

/-! P608: odd cells of a traced nest inject into the negative jumps. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P608
open S07

abbrev Address := IGBlueprint.Side × List ℕ

def JumpsInside (v : CornerPath) : Prop :=
  ∀ (t : ℝ≥0) (s : Side), sideJump v s t ≠ 0 → IsJump v (t, s)

def oddSquare (N : IGBlueprint.Side → S42.Nest) (j : Address) : ℝ≥0∞ :=
  if Even j.2.length then 0 else
    (N j.1 j.2).elim 0 fun _ =>
      ENNReal.ofReal ((S44.cellLens j.1 (N j.1) j.2).1 +
        (S44.cellLens j.1 (N j.1) j.2).2) ^ 2

def LiveOdd (N : IGBlueprint.Side → S42.Nest) : Set Address :=
  {j | ¬ Even j.2.length ∧ ∃ p, N j.1 j.2 = some p}

def jumpOf (N : IGBlueprint.Side → S42.Nest) (j : Address) : ℝ≥0 × Side :=
  ((2 / Real.pi * S44.foundAt (N j.1) j.2).toNNReal, S44.side7 j.1)

lemma odd_ne_nil {σ : List ℕ} (h : ¬ Even σ.length) : σ ≠ [] := by
  rintro rfl
  exact h (by simp)

lemma live_jump {N : IGBlueprint.Side → S42.Nest} {v : CornerPath}
    (hF : ∀ s, S42.Fills (N s))
    (hT : ∀ s, S42.Traces (N s) (S42.trunkPath v (S44.side7 s)))
    (hv : JumpsInside v) {j : Address} (hj : j ∈ LiveOdd N) :
    IsJump v (jumpOf N j) ∧ 0 < P156.sg false * sideJump v (jumpOf N j).2 (jumpOf N j).1 ∧
      P156.tm false 2 v (jumpOf N j) = oddSquare N j := by
  obtain ⟨he, p, hp⟩ := hj
  have hh := P469.traces_jump (hT j.1) j.1 (odd_ne_nil he) hp
  rw [P469.trunkPath_jump, if_neg he] at hh
  have hpos := P469.cellLens_sum_pos (hF j.1) j.1 hp
  have hn : sideJump v (jumpOf N j).2 (jumpOf N j).1 < 0 := by
    change sideJump v (S44.side7 j.1) (2 / Real.pi * S44.foundAt (N j.1) j.2).toNNReal < 0
    rw [hh]
    exact neg_neg_of_pos hpos
  have hi := hv _ _ hn.ne
  have hs : 0 < P156.sg false * sideJump v (jumpOf N j).2 (jumpOf N j).1 := by
    simpa [P156.sg] using neg_pos.2 hn
  refine ⟨hi, hs, ?_⟩
  rw [P156.tm, if_pos ⟨hi, hs⟩, oddSquare, if_neg he, hp]
  simp only [Option.elim_some, Real.rpow_two, jumpOf, hh, abs_neg,
    abs_of_pos hpos, ENNReal.ofReal_pow (le_of_lt hpos)]

lemma jumpOf_injective {N : IGBlueprint.Side → S42.Nest} {v : CornerPath}
    (hF : ∀ s, S42.Fills (N s))
    (hT : ∀ s, S42.Traces (N s) (S42.trunkPath v (S44.side7 s)))
    (hv : JumpsInside v) :
    Function.Injective (fun j : LiveOdd N => jumpOf N j.1) := by
  rintro ⟨⟨s, σ⟩, hσ⟩ ⟨⟨t, τ⟩, hτ⟩ he
  have hs : s = t := by
    have := congrArg Prod.snd he
    cases s <;> cases t <;> simp_all [jumpOf, S44.side7, IGBlueprint.Side.select]
  subst t
  have h1 := (live_jump hF hT hv hσ).1.1
  have h2 := (live_jump hF hT hv hτ).1.1
  have ht := congrArg (fun j : ℝ≥0 × Side => (j.1 : ℝ)) he
  dsimp [jumpOf] at h1 h2 ht
  rw [Real.toNNReal_pos] at h1 h2
  rw [max_eq_left h1.le, max_eq_left h2.le] at ht
  have ht' := (mul_left_cancel₀ P469.clockFactor_pos.ne') ht
  obtain ⟨p, hp⟩ := hσ.2
  obtain ⟨q, hq⟩ := hτ.2
  have := P469.foundAt_injective (hF s) (hT s)
    (odd_ne_nil hσ.1) (odd_ne_nil hτ.1) hp hq ht'
  change σ = τ at this
  subst τ
  rfl

theorem oddSquares_le_offspring {N : IGBlueprint.Side → S42.Nest} {v : CornerPath}
    (hF : ∀ s, S42.Fills (N s))
    (hT : ∀ s, S42.Traces (N s) (S42.trunkPath v (S44.side7 s)))
    (hv : JumpsInside v) :
    (∑' j, oddSquare N j) ≤ offspringPower false 2 v := by
  rw [← tsum_subtype_eq_of_support_subset (s := LiveOdd N) (f := oddSquare N)]
  · calc
      (∑' j : LiveOdd N, oddSquare N j.1) =
          ∑' j : LiveOdd N, P156.tm false 2 v (jumpOf N j.1) :=
        tsum_congr fun j => (live_jump hF hT hv j.2).2.2.symm
      _ ≤ ∑' j, P156.tm false 2 v j :=
        ENNReal.tsum_comp_le_tsum_of_injective (jumpOf_injective hF hT hv) _
      _ = _ := (P156.offspring_tm false 2 v).symm
  · intro j hj
    have hn : oddSquare N j ≠ 0 := hj
    have he : ¬ Even j.2.length := by
      intro he
      exact hn (by simp [oddSquare, he])
    refine ⟨he, ?_⟩
    cases hp : N j.1 j.2 with
    | none => exact (hn (by simp [oddSquare, he, hp])).elim
    | some p => exact ⟨p, rfl⟩

end CriticalFK.P608

#print axioms CriticalFK.P608.oddSquares_le_offspring
