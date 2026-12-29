import CriticalFK.P12Frechet
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P12

variable {X Y Q : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] [MetricSpace Q]
variable (q : C(X, Y) → Q) (hq : Function.Surjective q)
  (hd : ∀ f g, dist (q f) (q g) = frechet f g)

include hd in
lemma frechet_quot_lipschitz : LipschitzWith 1 q := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [hd]
  exact (frechet_le_dist f g).trans_eq (by simp)

include hd in
lemma frechet_quot_reparam (g : C(X, Y)) (h : X ≃ₜ X) : q (reparam g h) = q g := by
  apply dist_eq_zero.mp
  rw [hd]
  exact le_antisymm (by simpa using frechet_le (reparam g h) g h)
    (frechet_nonneg _ _)

include hq hd

lemma frechet_quot_close (f : C(X, Y)) (b : Q) (r : ℝ) (h : dist (q f) b < r) :
    ∃ g : C(X, Y), q g = b ∧ dist f g < r := by
  obtain ⟨g, rfl⟩ := hq b
  rw [hd] at h
  obtain ⟨e, he⟩ := frechet_exists_lt h
  exact ⟨reparam g e, frechet_quot_reparam q hd g e, he⟩

def frechetPick (f : C(X, Y)) (b : Q) (r : ℝ) : C(X, Y) :=
  if h : dist (q f) b < r then (frechet_quot_close q hq hd f b r h).choose else (hq b).choose

lemma frechetPick_spec (f : C(X, Y)) (b : Q) (r : ℝ) :
    q (frechetPick q hq hd f b r) = b := by
  unfold frechetPick
  split_ifs with h
  · exact (frechet_quot_close q hq hd f b r h).choose_spec.1
  · exact (hq b).choose_spec

lemma frechetPick_close (f : C(X, Y)) (b : Q) (r : ℝ) (h : dist (q f) b < r) :
    dist f (frechetPick q hq hd f b r) < r := by
  rw [frechetPick, dif_pos h]
  exact (frechet_quot_close q hq hd f b r h).choose_spec.2

lemma frechet_complete [CompleteSpace Y] : CompleteSpace Q := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun c hc => ?_
  let g : ℕ → C(X, Y) := fun n => Nat.rec ((hq (c 0)).choose)
    (fun n gn => frechetPick q hq hd gn (c (n + 1)) ((1 / 2 : ℝ) ^ n)) n
  have hg (n : ℕ) : q (g n) = c n := by
    cases n with
    | zero => exact (hq (c 0)).choose_spec
    | succ n => exact frechetPick_spec q hq hd _ _ _
  have hstep (n : ℕ) : dist (g n) (g (n + 1)) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    rw [one_mul]
    apply (frechetPick_close q hq hd (g n) _ _ ?_).le
    rw [hg n]
    exact hc n n (n + 1) le_rfl (Nat.le_succ n)
  have hcs := cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) hstep
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcs
  exact ⟨q G, ((frechet_quot_lipschitz q hd).continuous.tendsto G |>.comp hG).congr hg⟩

lemma frechet_secondCountable [LocallyCompactSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology Q := by
  haveI : TopologicalSpace.SeparableSpace Q :=
    hq.denseRange.separableSpace (frechet_quot_lipschitz q hd).continuous
  infer_instance

lemma frechet_polish [LocallyCompactSpace X] [CompleteSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] :
    PolishSpace Q := by
  letI := frechet_complete q hq hd
  letI := frechet_secondCountable q hq hd
  infer_instance

end CriticalFK.P12
