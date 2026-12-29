import CriticalFK.P163MarkSystem
import CriticalFK.P163Endpoint
import CriticalFK.P163Projective
import CriticalFK.P166Couple
import CriticalFK.F04StandardBorel

/-! The auxiliary total corner kernel agrees with the original kernel at
every fresh stage. Positivity is established under the actual history law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma fresh_scales {P : ℕ → ℝ} {b : ℕ → ℕ → (ℕ → PeelingSequence) → SideLengths}
    {z : ℕ → (ℕ → S07.CornerPath) → ℝ × ℝ} (hs : FreshStarts P b z) :
    ∀ n, 1 < P n := by
  have hp : IsProbabilityMeasure (sequentialLaw emptyCorner (fun i v => S07.cornerLaw (z i v)) 0) := by
    dsimp only [sequentialLaw]; infer_instance
  obtain ⟨v, hv⟩ := (hs.2.2.2.2 0).exists
  exact (hv id strictMono_id (fun _ _ _ => none) (fun j hj => (Nat.not_lt_zero _ hj).elim)).1

lemma fresh_steps (h1 : S07.L5_1) (h2 : S08.L5_10b)
    {P : ℕ → ℝ} {b : ℕ → ℕ → (ℕ → PeelingSequence) → SideLengths}
    {z : ℕ → (ℕ → S07.CornerPath) → ℝ × ℝ} (hs : FreshStarts P b z) (k : ℕ)
    (he : ∀ i < k, sequentialLaw emptyCorner (fun j v => positiveCorner (z j v)) i =
      sequentialLaw emptyCorner (fun j v => S07.cornerLaw (z j v)) i) :
    P166.StepsConverge (routeSys h1 h2) emptyCorner (k : ℕ∞) P b z := by
  intro i hi
  have hik : i < k := by exact_mod_cast hi
  change ∀ᵐ v ∂sequentialLaw emptyCorner (fun j v => positiveCorner (z j v)) i, _
  rw [he i hik]
  filter_upwards [hs.2.2.2.2 i] with v hv
  intro ι hι w hw
  apply hv ι hι w
  intro j hj
  exact (routeSys_marked h1 h2 (fun n => fresh_scales hs (ι n))).1 (hw j hj)

theorem fresh_laws_eq (h1 : S07.L5_1) (h2 : S08.L5_10b)
    (H : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z)
    {P : ℕ → ℝ} {b : ℕ → ℕ → (ℕ → PeelingSequence) → SideLengths}
    {z : ℕ → (ℕ → S07.CornerPath) → ℝ × ℝ} (hs : FreshStarts P b z) :
    ∀ k, sequentialLaw emptyCorner (fun i v => positiveCorner (z i v)) k =
      sequentialLaw emptyCorner (fun i v => S07.cornerLaw (z i v)) k := by
  have := countable_step
  have := countable_lengths
  have hA := routeSys_approx h1 h2 H
  have hPast : P166.Past P b z := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rfl
    | succ i =>
      have hei := ih i (Nat.lt_succ_self i)
      have hsteps := fresh_steps h1 h2 hs i (fun j hj => ih j (hj.trans (Nat.lt_succ_self i)))
      obtain ⟨ι, hι, μ, hμ, hw, hv, hm⟩ := P166.coupling (routeSys h1 h2) hA
        (fun _ => none) emptyCorner hPast hsteps
      dsimp only [routeSys] at hv
      have htr : Measurable fun x : (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) =>
          P166.trunc emptyCorner i x.2 := (P166.measurable_trunc _ _).comp measurable_snd
      have hF := hs.2.2.2.2 i
      rw [← hei, ← hv i] at hF
      have hF' := ae_of_ae_map htr.aemeasurable hF
      have hpos : ∀ᵐ x ∂μ, z i (P166.trunc emptyCorner i x.2) ∈ F04.positiveQuadrant := by
        filter_upwards [hF', hm] with x hx hm
        have hc := hx ι hι x.1 (fun j hj => by
          rw [P166.trunc_apply emptyCorner hj]
          exact (routeSys_marked h1 h2 (fun n => fresh_scales hs (ι n))).1
            (hm j (by exact_mod_cast hj)))
        exact ⟨hc.2.2.1, hc.2.2.2.1⟩
      have hpos' : ∀ᵐ v ∂sequentialLaw emptyCorner (fun j v => positiveCorner (z j v)) i,
          z i v ∈ F04.positiveQuadrant := by
        rw [← hv i]
        exact (ae_map_iff htr.aemeasurable
          ((hs.2.2.2.1 i) F04.measurableSet_positiveQuadrant)).2 hpos
      rw [hei] at hpos'
      simp only [sequentialLaw]
      rw [hei]
      apply Measure.bind_congr_right
      filter_upwards [hpos'] with v hv
      rw [positiveCorner_eq hv]

#print axioms P166.coupling
#print axioms fresh_laws_eq
end CriticalFK.P163
