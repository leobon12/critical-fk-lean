import CriticalFK.P1348Facts
import CriticalFK.P1247Plan

/-! P1348: **the reversal of one label on the sphere** (`CriticalFK.P1247.Gap3`). A piece is a side
`s`, a window of `P1207.exists_half`, the level of the marked wall, and the first rational point of a
bounded cell of the children of that wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 P801 P1018 P1065 P1207

/-- The names of the pieces. -/
abbrev Idx : Type := Bool × (ℕ × ℕ × ℕ) × ℤ × ℕ

def sd (b : Bool) : Side := if b then .left else .right

theorem sd_surj (s : Side) : ∃ b, sd b = s := by
  cases s
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- **The exact target.** -/
theorem Gap3_of : CriticalFK.P1247.Gap3 := by
  intro hF hf a ρ hρ hp
  have := hρ.probability
  choose H hH using fun s => exists_half hρ s
  obtain ⟨e, he⟩ := exists_surjective_nat Idx
  let h : (n : ℕ) → Half ρ (sd (e n).1) := fun n => H (sd (e n).1) (e n).2.1
  let l : ℕ → ℤ := fun n => (e n).2.2.1
  let i : ℕ → ℕ := fun n => (e n).2.2.2
  let q : ℕ → WallSample → S10.Wall × Side := fun n x =>
    child x.2 ((h n).wall x) (sd (e n).1) (i n)
  refine ⟨fun n => Ev a (h n) (l n) (i n), fun n => Uv (h n) (l n) (i n), fun n => (h n).K,
    fun n x => low ((h n).K x) (cel ((h n).OC x) (i n)), fun n x => cel ((h n).OC x) (i n),
    fun n => (h n).wall, fun n x => (q n x).1, fun n x => (q n x).2, fun n => sd (e n).1,
    fun n => hgt (l n) (sd (e n).1), fun n => ⟨m_Ev _ _ _, m_Uv _ _ _, (h n).mK,
      measurable_low (h n).mK (mV _ _), mV _ _⟩, ?_, ?_, fun n => piece_law _ _ _ hρ hp hF hf⟩
  · exact ae_all_iff.2 fun n => piece_facts (h n) (l n) (i n) hρ hp
  · have h1 : ∀ᵐ x ∂ρ, ∀ b, ∀ j, x ∈ (H (sd b) j).B → a ∉ ((H (sd b) j).wall x).side (sd b) →
        ∀ (Y : S10.Wall) (u : Side), DirectChild x.2 ((H (sd b) j).wall x) (sd b) Y →
        Y.side u ⊆ ((H (sd b) j).wall x).side (sd b) → pole ∉ closure (Y.side u) →
        ∃ k, x ∈ Ev a (H (sd b) j) ((H (sd b) j).wall x).level k ∧
          child x.2 ((H (sd b) j).wall x) (sd b) k = (Y, u) :=
      ae_all_iff.2 fun b => ae_all_iff.2 fun j => piece_cover (H (sd b) j) hρ hp
    have h2 : ∀ᵐ x ∂ρ, ∀ b, ∀ W, Occurs x.2 W → a ∉ W.side (sd b) →
        ∃ j, x ∈ (H (sd b) j).B ∧ (H (sd b) j).wall x = W := ae_all_iff.2 fun b => hH (sd b)
    filter_upwards [h1, h2] with x g1 g2 Q Y s u hQ ha hY hsub hoff
    obtain ⟨b, rfl⟩ := sd_surj s
    obtain ⟨j, hj, rfl⟩ := g2 b Q hQ ha
    obtain ⟨k, hk, hc⟩ := g1 b j hj ha Y u hY hsub hoff
    obtain ⟨n, hn⟩ := he (b, j, ((H (sd b) j).wall x).level, k)
    refine ⟨n, ?_⟩
    show (fun m : Idx => x ∈ Ev a (H (sd m.1) m.2.1) m.2.2.1 m.2.2.2 ∧ sd m.1 = sd b ∧
      (H (sd m.1) m.2.1).wall x = (H (sd b) j).wall x ∧
      (child x.2 ((H (sd m.1) m.2.1).wall x) (sd m.1) m.2.2.2).1 = Y ∧
      (child x.2 ((H (sd m.1) m.2.1).wall x) (sd m.1) m.2.2.2).2 = u) (e n)
    rw [hn]
    exact ⟨hk, rfl, rfl, congrArg Prod.fst hc, congrArg Prod.snd hc⟩

#print axioms Gap3_of

end CriticalFK.P1348
