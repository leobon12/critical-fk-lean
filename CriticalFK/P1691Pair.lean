import CriticalFK.P1691Labels
import CriticalFK.P1691Apart

/-! P1691: the free pair is fine. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1691
open S48 S07 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem per_fan {z : Z} (h : Tame Φ z) (r : ℝ) (a : List ℕ) : per (fanSide Φ r z) a = r * walk T (Φ.node z) a := by
  have h1 : S07.perimeter (Φ.path z a) 0 = 1 := (h.good a).1.2.2.2.2.2.2.2.1
  change r * Φ.size z a * S07.perimeter (Φ.path z a) 0 = _
  rw [h1, mul_one, size_walk h.rank]

/-- **One fan is fine.** -/
theorem fan_fine [StandardBorelSpace Ω] [StandardBorelSpace Z] (h : IsFan Φ) (h0 : Φ.start = none) :
    ∀ᵐ z ∂Φ.law, Tame Φ z ∧ ∀ r : ℝ, 0 < r → SideFine (fanSide Φ r z) := by
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a b, a ≠ b → walk T (Φ.node z) a ≠ walk T (Φ.node z) b := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a = b
    · exact .of_forall fun z hn => absurd hab hn
    · exact (walk_apart a b hab Z Φ h).mono fun z hz _ => hz
  filter_upwards [tame_ae h, P1456.whole_ae h, h1] with z g1 g2 g3
  refine ⟨g1, fun r hr => ⟨fun a => (P1456.node_mass g2 r a).symm, fun a b hab he => ?_, g1.labels h0⟩⟩
  rw [per_fan g1, per_fan g1] at he
  exact g3 a b hab (mul_left_cancel₀ hr.ne' he)

theorem pairBoth : PairBoth := by
  intro Ω _ _ T Z _ _ Φ h h0
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have side : ∀ s : Bool, ∀ᵐ q ∂Measure.pi (fun _ : Bool => Φ.law), Tame Φ (q s) ∧ ∀ r : ℝ, 0 < r → SideFine (fanSide Φ r (q s)) := fun s =>
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (fan_fine h h0)
  have cross : ∀ᵐ q ∂Measure.pi (fun _ : Bool => Φ.law), ∀ a b, ¬ (a = [] ∧ b = []) → walk T (Φ.node (q false)) a ≠ walk T (Φ.node (q true)) b := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a = [] ∧ b = []
    · exact .of_forall fun z hn => absurd hab hn
    · exact (walk_cross h a b hab).mono fun z hz _ => hz
  have key : ∀ᵐ q ∂Measure.pi (fun _ : Bool => Φ.law), ∀ r : ℝ, 0 < r → Both fun s => fanSide Φ r (q s) := by
    filter_upwards [ae_all_iff.2 side, cross] with q h1 h2 r hr
    refine ⟨fun s => (h1 s).2 r hr, fun a b hab he => h2 a b hab ?_⟩
    rw [per_fan (h1 _).1, per_fan (h1 _).1] at he
    exact mul_left_cancel₀ hr.ne' he
  exact Measure.quasiMeasurePreserving_snd.ae (key.mono fun q h => h) |>.mono fun q h hq => h q.1 hq

end CriticalFK.P1691
