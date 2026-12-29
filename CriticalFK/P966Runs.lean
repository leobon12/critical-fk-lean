import CriticalFK.P966Fine
import CriticalFK.P1117Pieces

/-! P966: the runs of a chunk of a realized chart are balanced at every place, so their paths converge to the diagonal. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P966
open S08 I01 P1153 P1374

/-! ### Balanced lists of runs -/

/-- The diagonal up to time `y`. -/
def diagPath (y : ℝ) : S12.SidePath :=
  ⟨fun t => WithLp.toLp 2 ![min (t : ℝ) y, min (t : ℝ) y], Continuous.isCadlag (by fun_prop)⟩

theorem runPath_apply {P : ℝ} (hP : 0 < P) (R : List ℕ) (t : ℝ≥0) : runPath P R t =
    WithLp.toLp 2 ![(min ⌊t / Real.toNNReal (1 / P)⌋₊ R.length : ℝ) / P, ((R.take ⌊t / Real.toNNReal (1 / P)⌋₊).sum : ℝ) / P] := by
  have h : 0 < Real.toNNReal (1 / P) := Real.toNNReal_pos.2 (by positivity)
  unfold runPath GMCTilings.stepPath
  rw [dite_eq_left h]
  rfl

theorem dist_pair {a b c d ε : ℝ} (h1 : |a - c| ≤ ε) (h2 : |b - d| ≤ ε) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![c, d]) ≤ 2 * ε := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans h1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have e2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith

theorem runs_near {P y η : ℝ} (hP : 0 < P) {R : List ℕ} (h1 : 1 / P ≤ η) (h2 : |(R.length : ℝ) / P - y| ≤ η)
    (h3 : ∀ k ≤ R.length, |((R.take k).sum : ℝ) - k| ≤ η * P) (t : ℝ≥0) :
    dist (runPath P R t) (diagPath y t) ≤ 2 * (3 * η) := by
  have hη : 0 < η := (by positivity : 0 < 1 / P).trans_le h1
  rw [runPath_apply hP]
  have e0 : ((t / Real.toNNReal (1 / P) : ℝ≥0) : ℝ) = t * P := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]; field_simp
  have e1 := Nat.floor_le (show 0 ≤ (t / Real.toNNReal (1 / P)) from bot_le)
  have e2 := Nat.lt_floor_add_one (t / Real.toNNReal (1 / P))
  rw [← NNReal.coe_le_coe, e0] at e1
  rw [← NNReal.coe_lt_coe, e0] at e2
  push_cast at e1 e2
  set k := ⌊t / Real.toNNReal (1 / P)⌋₊
  have a1 : |(min (k : ℝ) R.length) / P - min (t : ℝ) y| ≤ 2 * η := by
    have b1 : |(k : ℝ) / P - t| ≤ η := by
      rw [abs_le]
      constructor
      · have : (t : ℝ) ≤ (k + 1) / P := by rw [le_div_iff₀ hP]; exact e2.le
        rw [add_div] at this; linarith
      · have : (k : ℝ) / P ≤ t := by rw [div_le_iff₀ hP]; exact e1
        linarith
    rw [← min_div_div_right hP.le]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (b1.trans (by linarith)) (h2.trans (by linarith)))
  refine dist_pair (a1.trans (by linarith)) ?_
  have hm : (R.take k) = R.take (min k R.length) := by
    rcases le_total k R.length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.take_of_length_le h, List.take_length]
  have a2 : |((R.take k).sum : ℝ) / P - (min (k : ℝ) R.length) / P| ≤ η := by
    rw [← sub_div, abs_div, abs_of_pos hP, div_le_iff₀ hP, hm]
    have := h3 (min k R.length) (min_le_right _ _)
    rwa [Nat.cast_min] at this
  calc _ ≤ |((R.take k).sum : ℝ) / P - (min (k : ℝ) R.length) / P| + |(min (k : ℝ) R.length) / P - min (t : ℝ) y| :=
        abs_sub_le _ _ _
    _ ≤ 3 * η := by linarith

theorem runPath_tendsto {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {R : ℕ → List ℕ} {y : ℝ}
    (h1 : Tendsto (fun j => ((R j).length : ℝ) / P j) atTop (𝓝 y))
    (h2 : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ k ≤ (R j).length, |(((R j).take k).sum : ℝ) - k| ≤ η * P j) :
    Tendsto (fun j => runPath (P j) (R j)) atTop (𝓝 (diagPath y)) := by
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange]
  intro ε hε T
  have hη : 0 < ε / 6 / 2 := by positivity
  have h3 : ∀ᶠ j in atTop, 1 / P j ≤ ε / 6 / 2 :=
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop hP).eventually_lt_const hη).mono fun _ h => h.le
  filter_upwards [h2 _ hη, h3, (Metric.tendsto_nhds.1 h1) _ hη, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4
  refine ⟨OrderIso.refl _, fun t => by simp [hε.le], fun t _ => ?_⟩
  refine (runs_near k4 k2 (by rw [← Real.dist_eq]; exact k3.le) k1 t).trans ?_
  linarith

/-! ### The runs of a chunk -/

theorem pieceRuns_length {x : PalmSample} (q : MosaicPiece x) : (P1117.pieceRuns q).length = q.outerCount := by
  simp [P1117.pieceRuns]

theorem pieceRuns_take {x : PalmSample} (q : MosaicPiece x) {k : ℕ} (hk : k ≤ q.outerCount) :
    (P1117.pieceRuns q).take k = (List.range k).map fun i => P1117.fibre q.panel (q.outerStart + i) - 1 := by
  rw [P1117.pieceRuns, ← List.map_take, List.take_range, min_eq_left hk]

/-- A valid chunk of a ring reads one face step of its caller. -/
theorem jump_chunk {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r b ε}
    (ha : P1311.asks r = some (b, ε, true)) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    ∃ e ∈ mosaicTrace x b, ∃ s runs, e.step = .face s runs ∧ (readMosaicPiece x P q m i r).outerStop ≤ runs.length ∧
      ∀ n, P1117.fibre (readMosaicPiece x P q m i r).panel n - 1 = runs.getD n 0 := by
  obtain ⟨⟨j, e⟩, hj⟩ := Option.isSome_iff_exists.mp (P1311.jump_piece ha hv)
  obtain ⟨z, hz, hp⟩ := P1117.jump_event hj
  obtain ⟨he, hm⟩ := P1117.jump_spec hj
  obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by
    have hm := (List.mem_filter.mp hm).2
    simp only [he, Option.map_some] at hm
    cases hs : e.step with
    | bridge s k => simp [hs] at hm
    | face s runs => exact ⟨s, runs, rfl⟩
  refine ⟨e, List.mem_of_getElem? he, s, runs, hs, ?_, ?_⟩
  · cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at ha <;>
      obtain ⟨rfl, rfl, -⟩ := ha
    · simp [readMosaicPiece, MosaicRequest.address, hj, hs]
    · obtain ⟨-, -, -, h⟩ := hv
      rw [P562.readMosaicPiece_request] at h
      obtain ⟨-, -, -, -, -, -, -, -, -, e', he', s', v, h6, h7⟩ := h
      simp only [readMosaicPiece, MosaicRequest.address, hj, List.mem_singleton] at he'
      subst he'
      cases hs.symm.trans h6
      exact h7
  · have hpan : (readMosaicPiece x P q m i r).panel = facePanel x.2.1 z e := by
      cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at ha <;>
        obtain ⟨rfl, rfl, -⟩ := ha <;> simp [MosaicPiece.panel, readMosaicPiece, MosaicRequest.address, hj, hz]
    intro n
    rw [hpan]
    exact P1117.facePanel_eq hp hs n

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h n : ℕ}

theorem runs_balanced (g : Fine p ω m) (hc : Adm p ω m h) {r} (hr : (mosaicRequests h)[n]? = some r)
    (hk : r.isChunk = true) {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop,
      ∀ k ≤ (P1117.pieceRuns (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r)).length,
        |(((P1117.pieceRuns (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r)).take k).sum : ℝ) - k| ≤
          η * p.scale j := by
  have g0 := base_of g.good
  have hv : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).Valid
      (p.scale j) (mosaicRequests h) m := hc.mono fun j hj => hj.2.1 _ (P1311.piece_mem hr)
  have face : ∀ b ε, P1311.asks r = some (b, ε, true) → ∀ᶠ j in atTop,
      ∀ k ≤ (P1117.pieceRuns (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r)).length,
        |(((P1117.pieceRuns (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r)).take k).sum : ℝ) - k| ≤
          η * p.scale j := by
    intro b ε ha
    have hcall : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) b = some c := hv.mono fun j hj => by
      obtain ⟨e, he, -⟩ := jump_chunk ha hj
      cases hd : mosaicCaller (p.finite j ω) b with
      | none => simp [mosaicTrace, hd] at he
      | some c => exact ⟨c, rfl⟩
    obtain ⟨a, v, -, hf⟩ := P1374.follow g0 b hcall
    filter_upwards [hv, hf, (g.good.slice η hη).2 a] with j h1 h2 h3 k h4
    obtain ⟨e, he, s, runs, hs, h5, h6⟩ := jump_chunk ha h1
    rw [P1374.trace_same h2] at he
    rw [pieceRuns_length] at h4
    set q := readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r with hq
    rw [pieceRuns_take q h4]
    simp only [h6]
    rw [P1117.slice_sum]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · have : 0 ≤ η * p.scale j := by
        have := h3 e he s runs hs 0 0 le_rfl (Nat.zero_le _)
        exact (abs_nonneg _).trans this.le
      simpa using this
    have h7 : q.outerStart + k ≤ q.outerStop := by unfold MosaicPiece.outerCount at h4; omega
    have := h3 e he s runs hs q.outerStart (q.outerStart + k) (Nat.le_add_right _ _) (h7.trans h5)
    rw [Nat.add_sub_cancel_left] at this
    push_cast at this
    simpa using this.le
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hk
  | face b ε => exact face b ε rfl
  | chunk b ε t u => exact face b ε rfl
  | central t u =>
    filter_upwards [hv, (g.good.slice η hη).1] with j h1 h3 k h4
    obtain ⟨-, -, -, -, -, -, -, -, -, h6, h5⟩ := h1
    set q := readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.central t u) with hq
    have hpan : q.panel = centralPanel (p.finite j ω) := rfl
    rw [pieceRuns_length] at h4
    have h7 : q.outerStart + k ≤ q.outerStop := by
      have : q.outerStart ≤ q.outerStop := h6.le
      unfold MosaicPiece.outerCount at h4; omega
    have h8 := h3 q.outerStart (q.outerStart + k) (Nat.le_add_right _ _) (h7.trans h5)
    rw [pieceRuns_take q h4, hpan, P1117.sum_pred _ _ ?_]
    · rw [P1117.fibre_sum] at h8
      set N := ((List.range k).map fun i => P1117.fibre (centralPanel (p.finite j ω)) (q.outerStart + i)).sum
      push_cast at h8
      have h9 := abs_lt.1 h8
      rcases le_total k N with h | h
      · rw [Nat.cast_sub h, abs_le]; constructor <;> linarith
      · have h' : (N : ℝ) ≤ k := by exact_mod_cast h
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        rw [Nat.sub_eq_zero_of_le h, abs_le]; push_cast; constructor <;> linarith
    · rcases P1117.central_fibre (p.finite j ω) with h | h
      · exact .inl fun i hi => h _ (by omega)
      · exact .inr fun i => h _

theorem chunk_limits (g : Fine p ω m) (hc : Adm p ω m h) (i : ℕ) :
    (∃ y, Tendsto (fun j => (chunkOuter (p.finite j ω) (p.scale j) h m i : ℝ) / p.scale j) atTop (𝓝 y)) ∧
    ∃ y, Tendsto (fun j => runPath (p.scale j) (actualChunkRuns (p.finite j ω) (p.scale j) h m i)) atTop (𝓝 y) := by
  rcases P1311.ranked h MosaicRequest.isChunk i with h1 | ⟨n, r, h1, h2, h3⟩
  · have e1 : ∀ j, actualChunkRuns (p.finite j ω) (p.scale j) h m i = [] := fun j => by
      simp [actualChunkRuns, pieceWithChunk, h1]
    have e2 : ∀ j, chunkOuter (p.finite j ω) (p.scale j) h m i = 0 := fun j => by simp [chunkOuter, pieceWithChunk, h1]
    simp only [e1, e2, runPath_nil, Nat.cast_zero, zero_div]
    exact ⟨⟨_, tendsto_const_nhds⟩, ⟨_, tendsto_const_nhds⟩⟩
  · have e1 : ∀ j, actualChunkRuns (p.finite j ω) (p.scale j) h m i =
        P1117.pieceRuns (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r) := fun j => by
      unfold actualChunkRuns pieceWithChunk; rw [h3]; rfl
    have e2 : ∀ j, chunkOuter (p.finite j ω) (p.scale j) h m i =
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).outerCount := fun j => by
      unfold chunkOuter pieceWithChunk; rw [h3]; rfl
    obtain ⟨⟨y, hy⟩, -⟩ := P1311.chunk_limit g.good (hc.mono fun _ hj => hj.2.1) h1 h2
    simp only [e1, e2]
    refine ⟨⟨y, hy⟩, ⟨_, runPath_tendsto g.good.scale (y := y) ?_ fun η hη => runs_balanced g hc h1 h2 hη⟩⟩
    simpa only [pieceRuns_length] using hy

end CriticalFK.P966
