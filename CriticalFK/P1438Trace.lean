import CriticalFK.P526Contact
import CriticalFK.P526Upper
import CriticalFK.P897

/-! P1438. The drawing of a valid walk with at least one step covers exactly its original edges. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1438
open I01

variable {k : ℕ}

theorem edgePoint_continuous (x : I01.FiniteSample k) (d : DartCode) : Continuous (edgePoint x d) :=
  (ST4.uniformization (ST1.representative x.1.1).1 x.1.2).continuous.comp (P502.liftEdge_continuous x.1.1 d)

/-- The first half of a drawn edge. -/
theorem edgePoint_half (x : I01.FiniteSample k) (d : DartCode) (s : unitInterval) :
    edgePoint x d (s / 2) = S19.halfEdgePoint (n := k) x.1 (dartOf k d) s := by
  have h : (s : ℝ) / 2 ≤ 1 / 2 := by linarith [s.2.2]
  unfold edgePoint S19.halfEdgePoint
  simp only [h, ite_true]
  congr 2
  apply Subtype.ext
  simp only [edgeTriangle]
  rw [show 2 * ((s : ℝ) / 2) = s by ring, min_eq_right s.2.2, max_eq_right s.2.1]

theorem edgePoint_flip (x : I01.FiniteSample k) (d : DartCode) (t : ℝ) :
    edgePoint x (flipCode d) t = edgePoint x d (1 - t) :=
  congrArg (ST4.uniformization (ST1.representative x.1.1).1 x.1.2) (P897.liftEdge_flip x.1.1 d t)

theorem edgePoint_range (x : I01.FiniteSample k) (d : DartCode) :
    edgePoint x d '' Icc 0 1 = S19.edgeTrace (n := k) x.1 (dartOf k d) := by
  have h2 : ∀ s : unitInterval, edgePoint x d (1 - s / 2) =
      S19.halfEdgePoint (n := k) x.1 (ST1.edgeFlip (S19.size k) (dartOf k d)) s := fun s => by
    rw [← edgePoint_flip, edgePoint_half, P526.dartOf_flip]
    rfl
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t ≤ 1 / 2
    · refine Or.inl ⟨⟨2 * t, by linarith [ht.1], by linarith⟩, ?_⟩
      rw [← edgePoint_half]; congr 1; change 2 * t / 2 = t; ring
    · refine Or.inr ⟨⟨2 * (1 - t), by linarith [ht.2], by linarith [not_le.mp h]⟩, ?_⟩
      rw [← h2]; congr 1; change 1 - 2 * (1 - t) / 2 = t; ring
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨s / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, edgePoint_half x d s⟩
    · exact ⟨1 - s / 2, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, h2 s⟩

/-- The darts of a walk. -/
def darts (k : ℕ) (w : WalkCode) : List (S19.FiniteDart k) := w.steps.map (dartOf k)

theorem darts_length (w : WalkCode) : (darts k w).length = w.steps.length := List.length_map _

theorem walk_trace (x : I01.FiniteSample k) (w : WalkCode) (hw : w.Valid x) (hne : w.steps ≠ []) :
    S19.circuitTrace (n := k) x.1 (darts k w) = range fun t : unitInterval => walkPoint x w t := by
  have hN : 0 < w.steps.length := List.length_pos_iff.mpr hne
  have hN' : (0 : ℝ) < w.steps.length := by exact_mod_cast hN
  have hat : ∀ (i : ℕ) (hi : i < w.steps.length), w.at i = w.steps[i] := fun i hi => by
    simp [WalkCode.at, hi]
  have hmem : ∀ i < w.steps.length, dartOf k (w.at i) ∈ darts k w := fun i hi =>
    List.mem_map.mpr ⟨_, by rw [hat i hi]; exact List.getElem_mem hi, rfl⟩
  have hin : ∀ i < w.steps.length, ∀ s ∈ Icc (0 : ℝ) 1,
      edgePoint x (w.at i) s ∈ S19.circuitTrace (n := k) x.1 (darts k w) := fun i hi s hs => by
    refine mem_iUnion₂.mpr ⟨_, hmem i hi, ?_⟩
    rw [← edgePoint_range]
    exact mem_image_of_mem _ hs
  have hcont : Continuous fun t : unitInterval => walkPoint x w t :=
    (P589.walkPoint_continuous x w hw).comp continuous_subtype_val
  apply Subset.antisymm
  · intro z hz
    obtain ⟨a, ha, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [← edgePoint_range, ← hat i hi] at hz
    have hcl : IsClosed (range fun t : unitInterval => walkPoint x w t) := (isCompact_range hcont).isClosed
    have hsub : edgePoint x (w.at i) '' Ioo 0 1 ⊆ range fun t : unitInterval => walkPoint x w t := by
      rintro _ ⟨s, hs, rfl⟩
      have hi' : ((i : ℝ) + 1) ≤ w.steps.length := by exact_mod_cast hi
      have h0 : 0 < ((i : ℝ) + s) / w.steps.length := div_pos (by linarith [hs.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) hN'
      have h1 : ((i : ℝ) + s) / w.steps.length < 1 := (div_lt_one hN').mpr (by linarith [hs.2])
      refine ⟨⟨_, h0.le, h1.le⟩, ?_⟩
      have hf : ⌊(i : ℝ) + s⌋₊ = i := by
        rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [walkPoint, List.isEmpty_iff, hne, ite_false, not_le.mpr h0, not_le.mpr h1,
        div_mul_cancel₀ _ hN'.ne', hf, add_sub_cancel_left]
    have : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
    exact (closure_minimal hsub hcl) (image_closure_subset_closure_image (edgePoint_continuous x _)
      (image_mono this hz))
  · rintro _ ⟨t, rfl⟩
    simp only [walkPoint, List.isEmpty_iff, hne, ite_false]
    split_ifs with h0 h1
    · exact hin 0 hN 0 ⟨le_rfl, zero_le_one⟩
    · have := hin (w.steps.length - 1) (by omega) 1 ⟨zero_le_one, le_rfl⟩
      have e : edgePoint x (w.at (w.steps.length - 1)) 1 = vertexLocation x (dartOf k (w.at w.steps.length)) := by
        rw [P897.at_length w hN, ← P526.edgePoint_zero, edgePoint_flip, sub_zero]
      rwa [e] at this
    · push Not at h0 h1
      have hu : 0 < (t : ℝ) * w.steps.length := mul_pos h0 hN'
      refine hin _ ((Nat.floor_lt hu.le).mpr (by nlinarith)) _ ⟨sub_nonneg.mpr (Nat.floor_le hu.le), ?_⟩
      linarith [Nat.lt_floor_add_one ((t : ℝ) * w.steps.length)]

end CriticalFK.P1438
