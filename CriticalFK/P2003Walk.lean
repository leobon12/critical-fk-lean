import CriticalFK.P1948Truth
import CriticalFK.P502Interpolation

/-! P2003: a valid walk of the map as a list of flags, with the same path. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2003
open I01 P1948 P502

variable {k : ℕ} (x : FiniteSample k)

/-- The first flag of an edge which is walked along. -/
def codeFlag (k : ℕ) (d : DartCode) : ST1.Flag (ST4.size k) := (dartOf k d, false)

/-- The walk as a list of flags. -/
def toFlags (k : ℕ) (w : WalkCode) : FlagWalk k := (codeFlag k (w.at 0), w.steps.map (codeFlag k))

theorem edge_lift (d : DartCode) (s : ℝ) : edgeAlong (x := x) true (codeFlag k d) s = liftEdge x.1.1 d s := rfl

theorem at_lt {w : WalkCode} {i : ℕ} (hi : i < w.steps.length) : w.at i = w.steps[i] := by
  simp [WalkCode.at, List.getElem?_eq_getElem hi]

theorem at_end {w : WalkCode} (h : w.steps ≠ []) : w.at w.steps.length = flipCode (w.steps.getLast h) := by
  simp [WalkCode.at, List.getLast?_eq_getLast_of_ne_nil h]

theorem path_lift (w : WalkCode) (s : ℝ) : (toFlags k w).path x true s = liftWalk x.1.1 w s := by
  unfold FlagWalk.path liftWalk
  by_cases h : w.steps = []
  · have h1 : w.at 0 = w.start := by simp [WalkCode.at, h]
    simp only [toFlags, h, List.map_nil, true_or, ite_true, List.isEmpty_nil, edge_lift, liftEdge_zero, h1]
  have hm : (toFlags k w).2 ≠ [] := by simpa [toFlags] using h
  have he : w.steps.isEmpty = false := by simpa using h
  simp only [hm, false_or, he, Bool.false_eq_true, ite_false]
  split_ifs with h1 h2
  · rfl
  · have h3 : (toFlags k w).2.getLast?.getD (toFlags k w).1 = codeFlag k (w.steps.getLast h) := by
      simp [toFlags, List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil h]
    rw [h3, edge_lift, liftEdge_one, at_end h]
  · have hn : (0:ℝ) < w.steps.length := by exact_mod_cast List.length_pos_iff.2 h
    have hl : (toFlags k w).2.length = w.steps.length := by simp [toFlags]
    have hi : ⌊s * w.steps.length⌋₊ < w.steps.length := by
      rw [Nat.floor_lt (by push Not at h1; positivity)]
      push Not at h2; nlinarith
    rw [hl]
    have h3 : (toFlags k w).2[⌊s * w.steps.length⌋₊]?.getD (toFlags k w).1 = codeFlag k (w.at ⌊s * w.steps.length⌋₊) := by
      rw [at_lt hi]; simp [toFlags, List.getElem?_eq_getElem hi]
    rw [h3, edge_lift]

/-- The middle of the edge number i. -/
theorem path_middle {w : WalkCode} {i : ℕ} (hi : i < w.steps.length) : ∃ s ∈ Icc (0:ℝ) 1,
    liftWalk x.1.1 w s = ST1.flagInclusion (ST1.representative x.1.1).1.val (codeFlag k (w.at i)) (edgeTriangle 1) := by
  have hn : (0:ℝ) < w.steps.length := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hi' : (i:ℝ) + 1 ≤ w.steps.length := by exact_mod_cast hi
  have he : w.steps ≠ [] := by rintro h; simp [h] at hi
  set s : ℝ := (i + 1/2) / w.steps.length with hs
  have h0 : 0 < s := by positivity
  have h1 : s < 1 := by rw [hs, div_lt_one hn]; linarith
  have h2 : s * w.steps.length = i + 1/2 := by rw [hs]; field_simp
  have h3 : ⌊s * w.steps.length⌋₊ = i := by
    rw [h2, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  refine ⟨s, ⟨h0.le, h1.le⟩, ?_⟩
  unfold liftWalk
  simp only [List.isEmpty_iff, he, ite_false, not_le.2 h0, not_le.2 h1, h3]
  rw [h2]
  unfold liftEdge
  norm_num
  rfl

/-- If all flags which meet the path lie in the disk, the list of flags is good. -/
theorem flags_good {w : WalkCode} (hw : w.Valid x) {D : EmbeddedDisk (ST1.representative x.1.1)}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t, liftWalk x.1.1 w s ∈ range (ST1.flagInclusion (ST1.representative x.1.1).1.val t) → t ∈ D.flags) :
    (toFlags k w).Good x D true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine h 0 ⟨le_rfl, zero_le_one⟩ _ ?_
    have h1 : liftWalk x.1.1 w 0 = liftEdge x.1.1 (w.at 0) 0 := by
      rw [← path_lift, FlagWalk.path, ite_eq_left (Or.inr le_rfl)]; rfl
    rw [h1]
    unfold liftEdge
    rw [ite_eq_left (by norm_num)]
    exact ⟨_, rfl⟩
  · intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨s, hs, he⟩ := path_middle x hi
    rw [at_lt hi] at he
    refine ⟨h s hs _ ⟨_, he.symm⟩, h s hs _ ⟨edgeTriangle 1, ?_⟩⟩
    rw [he]
    exact P368.side _ 0 _ _ (by simp [ST1.barycentric, ST1.triangleCorner])
  · intro t ht
    have h1 : t = codeFlag k (w.at 0) := by
      cases hs : w.steps with
      | nil => simp [toFlags, hs] at ht
      | cons d l =>
        simp only [toFlags, hs, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ht
        rw [← ht]; simp [WalkCode.at, hs]
    rw [h1]; rfl
  · intro i t t' ht ht'
    have hi' : i + 1 < w.steps.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by simp only [toFlags, List.length_map]; omega)] at ht'
      cases ht'
    have hi : i < w.steps.length := by omega
    have e1 : t = codeFlag k (w.at i) := by
      rw [at_lt hi]; simpa [toFlags, List.getElem?_eq_getElem hi] using ht.symm
    have e2 : t' = codeFlag k (w.at (i+1)) := by
      rw [at_lt hi']; simpa [toFlags, List.getElem?_eq_getElem hi'] using ht'.symm
    rw [e1, e2, edge_lift, edge_lift, liftEdge_one, liftEdge_zero]
    exact congrArg (ST1.vertexPoint (ST1.representative x.1.1).1.val) (hw.2.2.2 i hi)

end CriticalFK.P2003
#print axioms CriticalFK.P2003.path_lift
#print axioms CriticalFK.P2003.flags_good
