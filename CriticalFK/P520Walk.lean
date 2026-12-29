import CriticalFK.P502Interpolation
import CriticalFK.P502Reader
import CriticalFK.P368Mesh
import CriticalFK.P372Walks
import CriticalFK.F13VertexGeometry

/-! P520. A primal curve drawn on the uniformized sphere, inside a chart, is the drawing of a
finite walk code which is available in that chart: same endpoints, no larger range. -/
noncomputable section
open MeasureTheory Set Topology
open scoped Classical
namespace CriticalFK.P520
open I01

variable {k : ℕ}

/-- The code of a dart. -/
def code (d : ST1.Dart (ST4.size k)) : DartCode := (d.1.val, d.2)

theorem code_lt (d : ST1.Dart (ST4.size k)) : (code d).1 < k + 1 := d.1.isLt

theorem dartOf_code (d : ST1.Dart (ST4.size k)) : dartOf k (code d) = d := by
  obtain ⟨d, b⟩ := d
  refine Prod.ext (Fin.ext ?_) rfl
  exact Nat.mod_eq_of_lt d.isLt

theorem dartOf_flip (d : ST1.Dart (ST4.size k)) :
    dartOf k (flipCode (code d)) = ST1.edgeFlip _ d := by
  obtain ⟨d, b⟩ := d
  refine Prod.ext (Fin.ext ?_) ?_
  · exact Nat.mod_eq_of_lt d.isLt
  · cases b <;> rfl

theorem bary_two (t : ℝ) : ST1.barycentric (edgeTriangle t) 2 = 0 := by
  simp [ST1.barycentric, edgeTriangle]

/-- A valid code whose points lie on a curve inside the chart is available there. -/
theorem available_of_range (x : FiniteSample k) (q : WalkChart) {w : WalkCode} (hw : w.Valid x)
    {γ : C(unitInterval, ST1.Sphere)} (hr : range γ ⊆ range (P502.chartEmbedding q))
    (h : ∀ t : unitInterval, walkPoint x w t ∈ range γ) :
    walkAvailable x w q ∧
      ∀ t : unitInterval, P502.chartEmbedding q (walkDraw x w q t) = walkPoint x w t := by
  have ha : ∃ g, Draws x w q g := (P502.draws_iff x w q).2
    ⟨(P502.walkPoint_continuous_iff x w).2
      ((P502.liftWalk_continuous x w hw).comp continuous_subtype_val), by
      rintro _ ⟨t, rfl⟩
      exact hr (h t)⟩
  refine ⟨⟨hw, ha⟩, fun t => ?_⟩
  rw [P502.walkDraw_embedded, dite_eq_left ha]

theorem code_of_draws (x : FiniteSample k) (q : WalkChart)
    {e : ST1.FlagSphere (ST1.representative x.1.1).1.val ≃ₜ ST1.Sphere}
    (he : ∀ z, ST4.uniformization (ST1.representative x.1.1).1 x.1.2 z = e z)
    {γ : C(unitInterval, ST1.Sphere)}
    (hγ : S17.DrawsPrimal (ST1.representative x.1.1).1 e γ)
    (hr : range γ ⊆ range (P502.chartEmbedding q)) :
    ∃ w, walkAvailable x w q ∧ P502.chartEmbedding q (walkDraw x w q 0) = γ 0 ∧
      P502.chartEmbedding q (walkDraw x w q 1) = γ 1 ∧
      ∀ t, P502.chartEmbedding q (walkDraw x w q t) ∈ range γ := by
  have hV : ∀ d : DartCode, e (P502.liftVertex x.1.1 d) =
      S17.primalVertexImage (ST1.representative x.1.1).1 e (dartOf k d) := fun d =>
    congrArg e (P418.vertexPoint_mk _ _)
  have finish : ∀ w : WalkCode, w.Valid x → walkPoint x w 0 = γ 0 → walkPoint x w 1 = γ 1 →
      (∀ t : unitInterval, walkPoint x w t ∈ range γ) →
      ∃ w, walkAvailable x w q ∧ P502.chartEmbedding q (walkDraw x w q 0) = γ 0 ∧
        P502.chartEmbedding q (walkDraw x w q 1) = γ 1 ∧
        ∀ t, P502.chartEmbedding q (walkDraw x w q t) ∈ range γ := by
    intro w hw h0 h1 ht
    obtain ⟨ha, hd⟩ := available_of_range x q hw hr ht
    refine ⟨w, ha, ?_, ?_, fun t => ?_⟩
    · rw [hd]; exact h0
    · rw [hd]; exact h1
    · rw [hd]; exact ht t
  rcases hγ with ⟨a, ha⟩ | ⟨L, d, t, hL, hm, h0, h1, -, hd, -⟩
  · have hp : ∀ s : ℝ, walkPoint x ⟨code a, []⟩ s = S17.primalVertexImage (ST1.representative x.1.1).1 e a := fun s => by
      rw [P502.walkPoint_eq, he]
      simp only [P502.liftWalk, List.isEmpty_nil, ite_true]
      rw [hV, dartOf_code]
    refine finish ⟨code a, []⟩ ⟨code_lt a, by simp, rfl, by simp⟩ ?_ ?_ fun s => ?_
    · rw [hp, ha]
    · rw [hp, ha]
    · exact ⟨0, by rw [hp, ha]⟩
  · let w : WalkCode := ⟨code (d ⟨0, hL⟩), List.ofFn fun i => code (d i)⟩
    have hlen : w.steps.length = L := List.length_ofFn
    have hat : ∀ i (hi : i < L), w.at i = code (d ⟨i, hi⟩) := fun i hi => by
      simp [WalkCode.at, w, hi]
    have hlast : w.at L = flipCode (code (d ⟨L - 1, by omega⟩)) := by
      have h2 : w.steps.getLast? = some (code (d ⟨L - 1, by omega⟩)) := by
        rw [List.getLast?_eq_getElem?]
        simp [w, hL]
      rw [WalkCode.at, h2]
      simp [w]
    have hne : w.steps.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hlen]
      exact hL
    have hin : Function.Injective (ST1.vertexPoint (ST1.representative x.1.1).1.val) :=
      fun _ _ h => F13.vertexPoint_injective _ h
    have hval : w.Valid x := by
      refine ⟨code_lt _, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hc
        exact code_lt _
      · rw [hat 0 hL]
      · intro i hi
        rw [hlen] at hi
        by_cases hi' : i + 1 < L
        · refine hin (e.injective ?_)
          have h2 := (hd ⟨i, hi⟩).2.1
          have h3 := (hd ⟨i + 1, hi'⟩).1
          have h4 : (⟨i, hi⟩ : Fin L).succ = (⟨i + 1, hi'⟩ : Fin L).castSucc := rfl
          rw [h4, h3] at h2
          have h5 := hV (flipCode (w.at i))
          have h6 := hV (w.at (i + 1))
          rw [hat i hi, dartOf_flip] at h5
          rw [hat _ hi', dartOf_code, h2] at h6
          rw [hat i hi, hat _ hi']
          exact h5.trans h6.symm
        · obtain rfl : L = i + 1 := by omega
          rw [hat i hi, hlast]
          rfl
    have hstart : ∀ i (hi : i < L), e (P502.liftVertex x.1.1 (w.at i)) =
        γ (t (⟨i, hi⟩ : Fin L).castSucc) := fun i hi => by
      rw [hV, hat i hi, dartOf_code, (hd ⟨i, hi⟩).1]
    have hp0 : ∀ s : ℝ, s ≤ 0 → walkPoint x w s = γ 0 := fun s hs => by
      rw [P502.walkPoint_eq, he]
      simp only [P502.liftWalk, hne, Bool.false_eq_true, ite_false, ite_eq_left hs, P502.liftEdge_zero]
      rw [hstart 0 hL]
      exact congrArg γ h0
    have hp1 : ∀ s : ℝ, 1 ≤ s → walkPoint x w s = γ 1 := fun s hs => by
      have hs0 : ¬ s ≤ 0 := by linarith
      rw [P502.walkPoint_eq, he]
      simp only [P502.liftWalk, hne, Bool.false_eq_true, ite_false, ite_eq_right hs0, ite_eq_left hs, hlen]
      rw [hV, hlast, dartOf_flip, ← (hd ⟨L - 1, by omega⟩).2.1, ← h1]
      congr 2
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    refine finish w hval (hp0 0 le_rfl) (hp1 1 le_rfl) fun s => ?_
    by_cases hs0 : (s : ℝ) ≤ 0
    · exact ⟨0, (hp0 s hs0).symm⟩
    by_cases hs1 : 1 ≤ (s : ℝ)
    · exact ⟨1, (hp1 s hs1).symm⟩
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hu : (s : ℝ) * L < L := by nlinarith [not_le.1 hs1]
    have hu0 : 0 ≤ (s : ℝ) * L := mul_nonneg s.2.1 hL'.le
    have hi : ⌊(s : ℝ) * L⌋₊ < L := (Nat.floor_lt hu0).2 hu
    have hmem : walkPoint x w s ∈
        S17.primalEdgeImage (ST1.representative x.1.1).1 e (d ⟨⌊(s : ℝ) * L⌋₊, hi⟩).1 := by
      rw [P502.walkPoint_eq, he]
      simp only [P502.liftWalk, hne, Bool.false_eq_true, ite_false, ite_eq_right hs0, ite_eq_right hs1, hlen]
      rw [hat _ hi]
      unfold P502.liftEdge
      simp only [dartOf_code]
      split_ifs
      · exact ⟨_, _, rfl, bary_two _, rfl⟩
      · exact ⟨_, _, rfl, bary_two _, rfl⟩
    rw [← (hd _).2.2] at hmem
    exact image_subset_range _ _ hmem

#print axioms code_of_draws
end CriticalFK.P520
