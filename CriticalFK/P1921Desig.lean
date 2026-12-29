import CriticalFK.P1921Forth

/-! P1921: designated jumps, cuts of rings, raw data of a block. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A designated jump is a piece. -/
theorem desig_piece (G : St c P m x) {a : S12.Address} {i l : ℕ} (h : designatedStep x P (rq c) m a i = some l) :
    ∃ (r : MosaicRequest) (ε : ℚ) (f : Bool), (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧ (pc c x P m i r).first = l ∧
      (∀ z : PalmSample, designatedStep z P (rq c) m a i = (mosaicJumpIndices z a P ε f)[m.2[i]?.getD 0]?) := by
  unfold designatedStep at h
  have hget : ∀ {f ε}, (mosaicJumpIndices x a P ε f)[m.2[i]?.getD 0]? = some l → ∃ e, mosaicJump x a P ε f (m.2[i]?.getD 0) = some (l, e) := by
    intro f ε h
    have h1 := List.mem_filter.1 (List.mem_of_getElem? h)
    exact ⟨_, by simp only [mosaicJump, h, bind, Option.bind_some]; rw [List.getElem?_eq_getElem (List.mem_range.1 h1.1)]; rfl⟩
  dsimp only at h
  split at h
  · rename_i b ε hi
    split_ifs at h with hb
    subst hb
    obtain ⟨e, he⟩ := hget h
    exact ⟨_, ε, false, hi, rfl, rfl, by simp [pc, readMosaicPiece, MosaicRequest.address, he], fun z => by simp [designatedStep, hi]⟩
  · rename_i b ε hi
    split_ifs at h with hb
    subst hb
    obtain ⟨e, he⟩ := hget h
    exact ⟨_, ε, true, hi, rfl, rfl, by simp [pc, readMosaicPiece, MosaicRequest.address, he], fun z => by simp [designatedStep, hi]⟩
  · rename_i b ε t u hi
    split_ifs at h with hb
    subst hb
    obtain ⟨e, he⟩ := hget h
    exact ⟨_, ε, true, hi, rfl, rfl, by simp [pc, readMosaicPiece, MosaicRequest.address, he], fun z => by simp [designatedStep, hi]⟩
  · cases h

theorem piece_desig (G : St c P m x) {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    designatedStep x P (rq c) m r.address i = some (pc c x P m i r).first := by
  obtain ⟨e, h1, -⟩ := G.jump_data hi hj
  have key : ∀ {a ε f l e}, mosaicJump x a P ε f (m.2[i]?.getD 0) = some (l, e) →
      (mosaicJumpIndices x a P ε f)[m.2[i]?.getD 0]? = some l := by
    intro a ε f l e h
    obtain ⟨l', h2, h3⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e', -, h3⟩ := Option.bind_eq_some_iff.1 h3
    cases h3
    exact h2
  cases r <;> simp [MosaicRequest.isJump] at hj <;> simp only [pc, readMosaicPiece, MosaicRequest.address] at h1 ⊢ <;>
    split at h1 <;> first
      | (simp at h1; done)
      | (rename_i l e' h2; simp only [designatedStep, hi, ite_true, h2]; exact key h2)

/-- Number of the bases of the ring of a slice, and its cuts. -/
def cutOf (m : MosaicMarks) (n : ℕ) : MosaicRequest → ℕ × ℕ
  | .central t u | .chunk _ _ t u => (⌊(n:ℝ)*mosaicTime m t⌋₊, ⌊(n:ℝ)*mosaicTime m u⌋₊)
  | _ => (0, n)

theorem cut_place (G : St c P m x) (j : Fin c.key.schema.chunks) :
    ((sl c x P m j).outerStart, (sl c x P m j).outerStop) = cutOf m (ringRuns (sl c x P m j)).length (cR c j) := by
  have hi := (c_spec j).1
  have hch := (c_spec j).2.1
  rcases chunk_cases hch with ⟨t, u, hr⟩ | hj
  · rw [ring_central ⟨t, u, by rw [sl_request, hr]⟩, central_length]
    unfold sl
    rw [hr]; rfl
  · obtain ⟨e, s, runs, g1, g2, -, g4, g5⟩ := chunk_face G.real.1 hi hch hj
    unfold sl
    rw [g4]
    generalize cR c j = r at *
    cases r with
    | fresh | sweep | central | terminal | bridge => simp [MosaicRequest.isJump, MosaicRequest.isChunk] at hj hch
    | face a ε => obtain ⟨h1, h2⟩ := g5 ⟨a, ε, rfl⟩; rw [h1, h2]; rfl
    | chunk a ε t u =>
      simp only [pc, readMosaicPiece] at g1 ⊢
      split at g1
      · simp at g1
      · rename_i j' e' h3
        simp only [List.cons.injEq, and_true] at g1
        subst g1
        simp only [h3, g2, cutOf]

theorem no_sweep (z : PalmSample) {i : ℕ} (h : ¬ i < c.key.schema.sweeps) : actualSweep z P c.key.requests m i = [] := by
  unfold actualSweep pieceWithSweep
  rw [List.getElem?_eq_none]
  · rfl
  · have := P562.sweep_count z P c.key.requests m
    rw [this]; exact not_lt.1 h

/-- The raw data of a block, from the words, the counts and the runs of a chart. -/
def rawOf (c : FiniteChartCode) (b : Fin c.blocks) (A : ℕ → List (S08.RawMove × StepDecoration)) (B : Fin c.key.schema.chunks → ℕ)
    (C : Fin c.key.schema.chunks → List ℕ) : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length :=
  (⟨fun i => (A (compiledLayout c b).sweeps[i]).length, fun i k => (A (compiledLayout c b).sweeps[i])[k]⟩,
    ⟨fun i => B (compiledLayout c b).chunks[i], fun i => C (compiledLayout c b).chunks[i]⟩)

end CriticalFK.P1921
