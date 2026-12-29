import CriticalFK.P208Systems
import IGBlueprint.Lib.N34_2_Eval

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P208
open S10

def slotLoop (S : WallSystem) (n : ℕ) : ST3.Loop :=
  (S n).elim defaultWall.loop Wall.loop

def FirstLoop (S : WallSystem) (n : ℕ) : Prop :=
  ∀ m, m < n → S m ≠ none → slotLoop S m ≠ slotLoop S n

/-- Keep the first occurrence of each unrooted loop, leaving empty slots. -/
def cleanSystem (S : WallSystem) : WallSystem :=
  fun n => if FirstLoop S n then S n else none

theorem cleanSystem_eq_some {S : WallSystem} {n : ℕ} {W : Wall} :
    cleanSystem S n = some W ↔ S n = some W ∧ FirstLoop S n := by
  by_cases hn : FirstLoop S n <;> simp [cleanSystem, hn]

theorem cleanSystem_unique (S : WallSystem) : UniqueLoops (cleanSystem S) := by
  intro n m W V hn hm hloop
  obtain ⟨hn, hnfirst⟩ := cleanSystem_eq_some.mp hn
  obtain ⟨hm, hmfirst⟩ := cleanSystem_eq_some.mp hm
  rcases lt_trichotomy n m with hnm | hnm | hnm
  · exact False.elim ((hmfirst n hnm (by simp [hn])) (by simp [slotLoop, hn, hm, hloop]))
  · exact hnm
  · exact False.elim ((hnfirst m hnm (by simp [hm])) (by simp [slotLoop, hn, hm, hloop]))

theorem cleanSystem_first (S : WallSystem) {W : Wall} (hW : Occurs S W) :
    ∃ V, Occurs (cleanSystem S) V ∧ V.loop = W.loop := by
  have hex : ∃ n, ∃ V, S n = some V ∧ V.loop = W.loop := by
    obtain ⟨n, hn⟩ := hW
    exact ⟨n, W, hn, rfl⟩
  obtain ⟨V, hn, hVW⟩ := Nat.find_spec hex
  refine ⟨V, ⟨Nat.find hex, cleanSystem_eq_some.mpr ⟨hn, ?_⟩⟩, hVW⟩
  intro m hm hsome heq
  cases hval : S m with
  | none => exact hsome hval
  | some X =>
    have hXV : X.loop = V.loop := by simpa [slotLoop, hval, hn] using heq
    exact Nat.find_min hex hm ⟨X, hval, hXV.trans hVW⟩

theorem sameSystem_clean {p : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (h : SameSystem S T) : SameSystem T (cleanSystem T) := by
  constructor
  · intro W hW
    obtain ⟨V, hV, hVW⟩ := cleanSystem_first T hW
    have hVT : Occurs T V := by
      obtain ⟨n, hn⟩ := hV
      exact ⟨n, (cleanSystem_eq_some.mp hn).1⟩
    exact ⟨V, hV, sameSystem_consistent hS h hW hVT hVW.symm⟩
  · intro V hV
    obtain ⟨n, hn⟩ := hV
    exact ⟨V, ⟨n, (cleanSystem_eq_some.mp hn).1⟩, sameWall_refl V⟩

theorem cleanSystem_valid {p : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (h : SameSystem S T) : ValidSystem p (cleanSystem T) :=
  validSystem_of_sameSystem hS (sameSystem_trans h (sameSystem_clean hS h))
    (cleanSystem_unique T)

theorem slotLoop_measurable (n : ℕ) : Measurable (fun S => slotLoop S n) := by
  have hW : Measurable Wall.loop :=
    (comap_measurable (fun W : Wall => (W.loop, W.leftPoint, W.level))).fst
  exact (Lib.N34_2.measurable_option_elim hW _).comp (measurable_pi_apply n)

theorem firstLoop_measurable (n : ℕ) : MeasurableSet {S | FirstLoop S n} := by
  let := P12.loop_secondCountable
  simp only [FirstLoop, ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro _
  convert ((Lib.N34_2.measurableSet_option_ne_none Wall).preimage
    (measurable_pi_apply m)).compl.union
      (measurableSet_eq_fun (slotLoop_measurable m) (slotLoop_measurable n)).compl using 1
  ext S
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
  tauto

theorem cleanSystem_measurable : Measurable cleanSystem := by
  apply Measurable.of_eval
  intro n
  exact Measurable.ite (firstLoop_measurable n) (measurable_pi_apply n) measurable_const

end CriticalFK.P208
