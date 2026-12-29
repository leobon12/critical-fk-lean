import CriticalFK.F04ProjectiveLocalLaw

/-! # Deterministic consistency facts for compactly stopped paths. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

lemma restrictStopped_comp (z : ℝ × ℝ) (a b a' b' : ℝ) (T T' : ℝ≥0)
    (hle : ∀ w, boxExit z a b T w ≤ boxExit z a' b' T' w) (v : StoppedPath) :
    restrictStopped z a b T (restrictStopped z a' b' T' v) = restrictStopped z a b T v := by
  have ht : min (min v.1 (boxExit z a' b' T' v.2))
      (boxExit z a b T (stopPath (min v.1 (boxExit z a' b' T' v.2)) v.2)) =
      min v.1 (boxExit z a b T v.2) := by
    rw [hitting_min_stopPath, min_assoc, min_eq_right (hle v.2)]
  apply Prod.ext
  · exact ht
  · change stopPath (min (min v.1 (boxExit z a' b' T' v.2))
      (boxExit z a b T (stopPath (min v.1 (boxExit z a' b' T' v.2)) v.2)))
      (stopPath (min v.1 (boxExit z a' b' T' v.2)) v.2) = stopPath (min v.1 (boxExit z a b T v.2)) v.2
    rw [ht, stopPath_stopPath]
    have hm : min v.1 (boxExit z a b T v.2) ≤ min v.1 (boxExit z a' b' T' v.2) :=
      min_le_min le_rfl (hle v.2)
    rw [min_eq_left hm]

lemma levelRestriction_comp (z : ℝ × ℝ) {m n : ℕ} (hmn : m ≤ n) (v : StoppedPath) :
    levelRestriction z m (levelRestriction z n v) = levelRestriction z m v :=
  restrictStopped_comp z _ _ _ _ _ _ (exitLevel_mono z hmn) v

def Compatible (z : ℝ × ℝ) (N : ℕ) (v : ℕ → StoppedPath) : Prop :=
  ∀ n, levelRestriction z (N + n) (v (n + 1)) = v n

lemma Compatible.times_mono {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) : Monotone (fun n => (v n).1) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := congrArg Prod.fst (hv n)
  change min (v (n + 1)).1 _ = (v n).1 at h
  rw [← h]
  exact min_le_left _ _

lemma Compatible.restrict {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) {m n : ℕ} (hmn : m < n) :
    levelRestriction z (N + m) (v n) = v m := by
  induction n, hmn using Nat.le_induction with
  | base => exact hv m
  | succ n hn ih =>
    rw [← levelRestriction_comp z (show N + m ≤ N + n by omega) (v (n + 1)), hv n, ih]

lemma Compatible.values_eq {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) {m n : ℕ} (hmn : m ≤ n) {t : ℝ≥0} (ht : t ≤ (v m).1) :
    (v m).2.val t = (v n).2.val t := by
  rcases lt_or_eq_of_le hmn with hlt | rfl
  · have he := hv.restrict hlt
    have htime := congrArg Prod.fst he
    have hpath := congrArg (fun p : StoppedPath => p.2.val t) he
    change min (v n).1 _ = (v m).1 at htime
    change (v n).2.val (min t (min (v n).1 _)) = (v m).2.val t at hpath
    rw [htime, min_eq_left ht] at hpath
    exact hpath.symm
  · rfl

#print axioms Compatible.restrict
#print axioms Compatible.values_eq

end CriticalFK.F04.Localization
