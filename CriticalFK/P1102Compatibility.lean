import CriticalFK.P1102Counts
import CriticalFK.P1102Chain
import CriticalFK.P1102Filter

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1102
open S10 P1023

instance localState_standardBorel (n : ℕ) : StandardBorelSpace (LocalState n) := by
  letI := P203.local_auxiliary_standardBorel _ (P203.fieldBall_nonempty n)
  exact inferInstanceAs (StandardBorelSpace
    (LocalAuxiliaryField (P203.fieldBall n) × WallSystem))

theorem localPart_self (n : ℕ) (J : LocalAuxiliaryField (P203.fieldBall n)) :
    J.part (P203.fieldBall n) = J := by
  letI : Fact (points (P203.fieldBall n)).Nonempty := ⟨P203.fieldBall_nonempty n⟩
  change reduceField commonPeriod (restrictField (P203.fieldBall n) J.rep) = J
  rw [Lib.N21_2.restrictField_self]
  exact Lib.N21_2Fin.reduce_rep commonPeriod_pos J

theorem localPart_trans {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m)
    (J : LocalAuxiliaryField (P203.fieldBall m)) :
    (J.part (P203.fieldBall k)).part (P203.fieldBall n) =
      J.part (P203.fieldBall n) := by
  letI : Fact (points (P203.fieldBall k)).Nonempty := ⟨P203.fieldBall_nonempty k⟩
  change (reduceField commonPeriod (restrictField (P203.fieldBall k) J.rep)).part
    (P203.fieldBall n) = _
  rw [Lib.N21_2.part_reduce commonPeriod_pos (P203.fieldBall_mono hnk)
    Lib.N21_2Fin.mass_unitTest,
    Lib.N21_2.restrictField_trans (P203.fieldBall_mono hnk) (P203.fieldBall_mono hkm)]
  rfl

theorem jointRestriction_trans {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m)
    (y : JointLocalSpace m) :
    P203.jointLocalRestriction k n (P203.jointLocalRestriction m k y) =
      P203.jointLocalRestriction m n y := by
  apply Prod.ext
  · exact localPart_trans hnk hkm y.1
  · exact Measure.restrict_restrict_of_subset
      (fun _ h => h.trans (P203.fieldDisk_mono hnk))

theorem filterWalls_eq_self (A : Set S10.Wall) (S : WallSystem)
    (h : ∀ W, Occurs S W → W ∈ A) : filterWalls A S = S := by
  funext n
  cases he : S n with
  | none => simp [filterWalls, he]
  | some W =>
    have hw := h W ⟨n, he⟩
    simp [filterWalls, selectedWall, he, hw]

theorem jointRestriction_self {p : Bool} {n : ℕ} {x : LocalState n}
    (hx : StateGood p n x) :
    P203.jointLocalRestriction n n (stateObservation n x) = stateObservation n x := by
  apply Prod.ext
  · exact localPart_self n x.1
  · have he := counting_filterWalls {W | W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)}
      (P203.measurableSet_wallTrace_subset_open
        (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)) x.2
    have hf : filterWalls {W | W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)} x.2 = x.2 :=
      filterWalls_eq_self _ _ (fun W hW => hx.2 W hW)
    rw [hf] at he
    exact he.symm

theorem adjacent_to_all {p : Bool} {x : LocalSamples}
    (hg : ∀ n, StateGood p n (x n))
    (ha : ∀ n, P203.jointLocalRestriction (n + 1) n
      (stateObservation (n + 1) (x (n + 1))) = stateObservation n (x n)) :
    ∀ n m, n ≤ m → P203.jointLocalRestriction m n
      (stateObservation m (x m)) = stateObservation n (x n) := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => exact jointRestriction_self (hg n)
  | succ m hnm ih =>
    rw [← jointRestriction_trans hnm (Nat.le_succ m), ha m]
    exact ih

theorem CompatibleLift_of : CompatibleLift := by
  intro p ρ μ hp hm hg hc
  letI (n : ℕ) := hp n
  let j (n : ℕ) : LocalState n → CodedState n :=
    codeObservation n ∘ stateObservation n
  let r (n : ℕ) : LocalState (n + 1) → CodedState n :=
    codeObservation n ∘ P203.jointLocalRestriction (n + 1) n ∘ stateObservation (n + 1)
  have hj (n : ℕ) : Measurable (j n) :=
    (measurable_codeObservation n).comp (measurable_stateObservation n)
  have hr (n : ℕ) : Measurable (r n) :=
    (measurable_codeObservation n).comp
      ((P203.measurable_jointLocalRestriction (Nat.le_succ n)).comp
        (measurable_stateObservation (n + 1)))
  have hmatch (n : ℕ) : (μ (n + 1)).map (r n) = (μ n).map (j n) := by
    change (μ (n + 1)).map (codeObservation n ∘
      (P203.jointLocalRestriction (n + 1) n ∘ stateObservation (n + 1))) =
      (μ n).map (codeObservation n ∘ stateObservation n)
    rw [← Measure.map_map (measurable_codeObservation n)
      ((P203.measurable_jointLocalRestriction (Nat.le_succ n)).comp
        (measurable_stateObservation (n + 1))),
      ← Measure.map_map (P203.measurable_jointLocalRestriction (Nat.le_succ n))
        (measurable_stateObservation (n + 1)),
      ← Measure.map_map (measurable_codeObservation n) (measurable_stateObservation n),
      hm (n + 1), hm n, hc n (n + 1) (Nat.le_succ n)]
  obtain ⟨P, hP, hcoord, hcompat⟩ := exists_observed_chain μ j r hj hr hmatch
  letI := hP
  have hgood : ∀ᵐ x ∂P, ∀ n, StateGood p n (x n) := by
    apply ae_all_iff.2
    intro n
    have hn := hg n
    rw [← hcoord n] at hn
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hn
  refine ⟨P, hP, ?_, hgood, ?_⟩
  · intro n
    change P.map (stateObservation n ∘ fun x => x n) = _
    rw [← Measure.map_map (measurable_stateObservation n) (measurable_pi_apply n),
      hcoord n, hm n]
  · filter_upwards [hgood, hcompat] with x hx hax
    have ha (n : ℕ) : P203.jointLocalRestriction (n + 1) n
        (stateObservation (n + 1) (x (n + 1))) = stateObservation n (x n) :=
      (codeObservation_injective_at_valid (hx n).1 (hax n).symm).symm
    intro n m hnm
    have he := adjacent_to_all hx ha n m hnm
    exact ⟨congrArg (fun z : JointLocalSpace n => z.1) he,
      congrArg (fun z : JointLocalSpace n => z.2) he⟩

#print axioms CompatibleLift_of

end CriticalFK.P1102
