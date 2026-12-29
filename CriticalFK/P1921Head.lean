import CriticalFK.P1921Rings
import CriticalFK.P1402Defs

/-! P1921: the runs of the slices. The slice which contains the marked link is size-biased; if a block retains it, its bias is
the head bias of the block. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Bias of a list of runs. -/
def bias (r : List ℕ) : ℝ≥0∞ := (r.headD 0 : ℝ≥0∞) + 1

theorem geo_eq (r : List ℕ) : geo r = (2⁻¹ : ℝ≥0∞) ^ (r.length + r.sum) := by rw [geo, geom_prod, one_div]

theorem runs_weight (h : Prop) {l : List ℕ} (hl : 0 < l.length) :
    P1751.runsMass h l.length l.sum * P1751.runsLaw h l.length l.sum l = (if h then bias l else 1) * geo l := by
  have key : ∀ (N : ℕ) (_ : 0 < N) (B : ℝ≥0∞), (N : ℝ≥0∞) * 2⁻¹ ^ (l.length + l.sum) * (B * (N : ℝ≥0∞)⁻¹) = B * geo l := by
    intro N hN B
    have h0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    calc _ = ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) * (B * 2⁻¹ ^ (l.length + l.sum)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top N), one_mul, geo_eq]
  unfold P1751.runsMass P1751.runsLaw bias
  simp only [and_self, ite_true]
  by_cases hh : h
  · simp only [hh, ite_true]; exact key _ (Nat.choose_pos (by omega)) _
  · simp only [hh, ite_false]; exact key _ (Nat.choose_pos (by omega)) _

namespace St
variable (G : St c P m x)
include G

/-- The head is a central slice. -/
theorem head_slice {j : Fin c.key.schema.chunks} (h : P1751.IsHead c j.val) : ∃ u, cR c j = .central .start u := by
  obtain ⟨i, u, hi, hj⟩ := h
  refine ⟨u, ?_⟩
  have h1 := P865.outer_value (x := x) (P := P) (m := m) hi rfl
  rw [show chunkRank (mosaicRequests c.key.requests) i = j.val from hj] at h1
  have h2 : sl c x P m j = pc c x P m i (.central .start u) := Option.some.inj ((sl_get j).symm.trans h1)
  rw [← sl_request (x := x) (P := P) (m := m), h2, pc_request]

theorem slice_pos (j : Fin c.key.schema.chunks) : (sl c x P m j).outerStart < (sl c x P m j).outerStop := by
  have hv := (G.adm.valid _ _ (c_spec j).1).2.2.2
  rw [P562.readMosaicPiece_request] at hv
  rcases chunk_cases (c_spec j).2.1 with ⟨t, u, hr⟩ | hj
  · unfold sl
    rw [hr] at hv ⊢
    exact hv.2.2.2.2.2.2.1
  · obtain ⟨e, s, runs, g1, g2, g3, -, g5⟩ := chunk_face G.real.1 (c_spec j).1 (c_spec j).2.1 hj
    have hch := (c_spec j).2.1
    unfold sl
    generalize cR c j = r at *
    cases r with
    | fresh | sweep | central | terminal | bridge => simp [MosaicRequest.isJump, MosaicRequest.isChunk] at hj hch
    | face a ε =>
      obtain ⟨h1, h2⟩ := g5 ⟨a, ε, rfl⟩
      rw [h1, h2]
      obtain ⟨d, hd⟩ := P1118.caller_of_trace g3
      obtain ⟨z, -, hv, -⟩ := step_data hd g3
      have h1 := hv.2.2.2.1
      rw [g2] at h1
      exact (Option.ite_none_right_eq_some.mp h1).1.1
    | chunk a ε t u => exact hv.2.2.2.2.2.2.2.1

theorem runs_pos' (j : Fin c.key.schema.chunks) : 0 < (actualChunkRuns x P c.key.requests m j).length := by
  rw [(slice_runs G.real.1 j).1, cut_length (slice_runs G.real.1 j).2.2]
  have := G.slice_pos j
  omega

theorem head_start {j : Fin c.key.schema.chunks} (h : P1751.IsHead c j.val) : j ∈ ringCentral c ∧ (sl c x P m j).outerStart = 0 := by
  obtain ⟨u, hu⟩ := G.head_slice h
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, _, _, hu⟩, ?_⟩
  unfold sl
  rw [hu]
  simp [pc, readMosaicPiece, mosaicTime]

theorem head_unique {i j : Fin c.key.schema.chunks} (hi : P1751.IsHead c i.val) (hj : P1751.IsHead c j.val) : i = j := by
  by_contra hne
  obtain ⟨h1, h2⟩ := G.head_start hi
  obtain ⟨h3, h4⟩ := G.head_start hj
  have h5 := G.central_tiles.sep i h1 j h3 hne
  have h6 := G.slice_pos i
  have h7 := G.slice_pos j
  omega

/-- The slice at the first base begins at the marked link. -/
theorem start_head {j : Fin c.key.schema.chunks} (hj : j ∈ ringCentral c) (h0 : (sl c x P m j).outerStart = 0) : P1751.IsHead c j.val := by
  obtain ⟨t, u, hr⟩ := (Finset.mem_filter.1 hj).2
  have hi := (c_spec j).1
  have hv := (G.adm.valid _ _ hi).2.2.2
  rw [P562.readMosaicPiece_request, hr] at hv
  have hlt := G.slice_pos j
  unfold sl at h0 hlt
  rw [hr] at h0 hlt hi
  have hs : (pc c x P m (cI c j) (.central t u)).outerStart = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ := rfl
  have hstop : (pc c x P m (cI c j) (.central t u)).outerStop ≤ palmBlue x := hv.2.2.2.2.2.2.2
  cases t with
  | start => exact ⟨_, u, hi, (c_spec j).2.2.1⟩
  | stop =>
    exfalso
    rw [hs] at h0
    simp only [mosaicTime, mul_one, Nat.floor_natCast] at h0
    omega
  | beforeJump i => simp [MosaicTime.isJumpCut] at hv
  | afterJump i => simp [MosaicTime.isJumpCut] at hv
  | mark lo hi' k =>
    exfalso
    obtain ⟨r', hr', he⟩ := G.link _ (List.mem_of_getElem? hi) lo hi' k rfl
    obtain ⟨i', hi''⟩ := List.mem_iff_getElem?.1 hr'
    have hm := G.real.1.1.2.2 _ _ _ _ hi hi'' lo hi' lo hi' k (by simp [MosaicRequest.times])
      (by cases r' <;> simp [P1300.endsAt] at he <;> simp [MosaicRequest.times, he])
    obtain ⟨t', rfl⟩ : ∃ t', r' = .central t' (.mark lo hi' k) := by
      have h3 := hm.2.2
      cases r' <;> simp [P1300.endsAt] at he <;> simp [I01.markAxis] at h3 <;> exact ⟨_, by rw [he]⟩
    have hv' := (G.adm.valid _ _ hi'').2.2.2
    rw [P562.readMosaicPiece_request] at hv'
    have h4 : (pc c x P m i' (.central t' (.mark lo hi' k))).outerStart < (pc c x P m i' (.central t' (.mark lo hi' k))).outerStop :=
      hv'.2.2.2.2.2.2.1
    have h5 : (pc c x P m i' (.central t' (.mark lo hi' k))).outerStop = ⌊(palmBlue x : ℝ) * mosaicTime m (.mark lo hi' k)⌋₊ := rfl
    rw [hs] at h0
    omega

/-- All slices: the bias of the first run of the central ring. -/
theorem head_prod : ∏ j : Fin c.key.schema.chunks, (if P1751.IsHead c j.val then bias (actualChunkRuns x P c.key.requests m j) else 1) =
    bias (centralRuns x) := by
  rcases Nat.eq_zero_or_pos (palmBlue x) with h0 | h0
  · have h1 : centralRuns x = [] := List.eq_nil_of_length_eq_zero (by rw [central_length, h0])
    rw [h1, Finset.prod_eq_one]
    · simp [bias]
    · intro j _
      refine ite_eq_right fun h => ?_
      obtain ⟨h2, h3⟩ := G.head_start h
      have h4 := (slice_runs G.real.1 j).2.2
      rw [G.central_tiles.word j h2, h1] at h4
      have := G.slice_pos j
      simp at h4
      omega
  · obtain ⟨j, hj, h1, h2⟩ := G.central_tiles.cover 0 (by rw [central_length]; exact h0)
    have h3 := G.start_head hj (Nat.le_zero.1 h1)
    rw [Finset.prod_eq_single j (fun i _ hi => ite_eq_right fun h => hi (G.head_unique h h3)) (by simp), ite_eq_left h3]
    have h4 := cut_getD (r := centralRuns x) h1 h2
    rw [(slice_runs G.real.1 j).1, G.central_tiles.word j hj]
    have hd : ∀ l : List ℕ, l.headD 0 = l.getD 0 0 := fun l => by cases l <;> rfl
    unfold bias
    rw [hd, hd, ← h4, Nat.zero_sub]

/-- The retained slices: the head bias of the blocks. -/
theorem kept_bias (hc : c.Separable) :
    ∏ j : Fin c.key.schema.chunks, (if c.chunkRetained j ∧ P1751.IsHead c j.val then bias (actualChunkRuns x P c.key.requests m j) else 1) =
      if ∃ j, c.chunkRetained j ∧ P1751.IsHead c j.val then 2 * ENNReal.ofReal (P1402.keyBias c (rawChartKey c x P m)) else 1 := by
  let g : Fin c.key.schema.chunks → ℝ≥0∞ := fun j => if P1751.IsHead c j.val then bias (actualChunkRuns x P c.key.requests m j) / 2 else 1
  have hg : ∀ j, g j ≠ ⊤ := by
    intro j
    simp only [g, bias]
    split_ifs
    · exact ENNReal.div_ne_top (by simp) (by norm_num)
    · exact ENNReal.one_ne_top
  have h1 : ∀ b, headBias (compiledLayout c b) ((rawChartKey c x P m).1 b).1.1 =
      ∏ i : Fin (compiledLayout c b).chunks.length, g (compiledLayout c b).chunks[i] := by
    intro b
    unfold headBias
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : (compiledLayout c b).chunks[i] ∈ (compiledLayout c b).heads ↔ P1751.IsHead c (compiledLayout c b).chunks[i].val := by
      simp only [compiledLayout, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; rfl
    simp only [g, h2]
    rfl
  have h3 : ENNReal.ofReal (P1402.keyBias c (rawChartKey c x P m)) = ∏ j, if c.chunkRetained j then g j else 1 := by
    unfold P1402.keyBias
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    rw [Finset.prod_congr rfl fun b _ => ENNReal.ofReal_toReal (by
      rw [h1]; exact ENNReal.prod_ne_top fun i _ => hg _)]
    simp only [h1]
    rw [prod_owned Finset.univ (fun b => (compiledLayout c b).chunks) (fun b => (List.nodup_finRange _).filter _)
      (fun b b' j h h' => P1117.chunk_owner hc ((P1117.mem_chunks b j).1 h) ((P1117.mem_chunks b' j).1 h'))
      (fun _ _ _ => Finset.mem_univ _) g]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold FiniteChartCode.chunkRetained
    congr
  by_cases h : ∃ j, c.chunkRetained j ∧ P1751.IsHead c j.val
  · rw [ite_eq_left h, h3]
    obtain ⟨j, h4, h5⟩ := h
    rw [Finset.prod_eq_single j (fun i _ hi => ite_eq_right fun h => hi (G.head_unique h.2 h5)) (by simp), ite_eq_left ⟨h4, h5⟩,
      Finset.prod_eq_single j (fun i _ hi => ?_) (by simp), ite_eq_left h4]
    · simp only [g, ite_eq_left h5]
      exact (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
    · simp only [g]
      rw [ite_eq_right (fun h => hi (G.head_unique h h5)), ite_self]
  · rw [ite_eq_right h, Finset.prod_eq_one]
    exact fun j _ => ite_eq_right fun h' => h ⟨j, h'⟩

end St
end CriticalFK.P1921
