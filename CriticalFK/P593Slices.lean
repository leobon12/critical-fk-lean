import CriticalFK.P593Ring
import CriticalFK.P1790

/-! P593: the ring of a designated face and the central ring of a run are `Rings`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 S08 P1153 P1163 P560 P1695

section
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {e : S12.Address}

theorem ok_of {y : MosaicTime} (h : y.Interior m) (h' : y.isJumpCut = false) : Ok y := by
  cases y with
  | mark lo hi k => exact h.2.1
  | start | stop => trivial
  | beforeJump | afterJump => cases h'

theorem lc_eq {i : ℕ} {r : MosaicRequest} (h : q[i]? = some r) : lc q i = leftCut r ∧ rc q i = rightCut r := by simp [lc, rc, h]

theorem outerAt_eq {i : ℕ} {r : MosaicRequest} (h : q[i]? = some r) (h' : (readMosaicPiece x P q m i r).outerStart < (readMosaicPiece x P q m i r).outerStop) :
    P865.outerAt x P m q i = ((readMosaicPiece x P q m i r).outerStop : ℤ) - (readMosaicPiece x P q m i r).outerStart := by
  simp only [P865.outerAt, P865.pieceAt, h, Option.map_some, Option.getD_some, MosaicPiece.outerCount]
  exact Nat.cast_sub h'.le

/-- The slots at which a slice of a ring begins and ends. -/
theorem slice_ring {j : ℕ} {w : MosaicRequest} (hv : (readMosaicPiece x P q m j w).Valid P q m) (hw : P865.isRing w = true)
    {ev side runs} (hev : (readMosaicPiece x P q m j w).events = [ev]) (hs : ev.step = .face side runs) :
    (readMosaicPiece x P q m j w).outerStart = ⌊(runs.length : ℝ) * mosaicTime m (leftCut w)⌋₊ ∧
    (readMosaicPiece x P q m j w).outerStop = ⌊(runs.length : ℝ) * mosaicTime m (rightCut w)⌋₊ ∧
    Ok (leftCut w) ∧ Ok (rightCut w) ∧ 0 ≤ mosaicTime m (leftCut w) ∧ mosaicTime m (rightCut w) ≤ 1 := by
  cases w with
  | face b κ =>
    cases hm : mosaicJump x b P κ true (m.2[j]?.getD 0) with
    | none => simp only [readMosaicPiece, MosaicRequest.address, hm] at hev; cases hev
    | some je =>
      simp only [readMosaicPiece, MosaicRequest.address, hm, List.cons.injEq, and_true] at hev
      refine ⟨?_, ?_, trivial, trivial, le_rfl, le_rfl⟩ <;>
        simp [readMosaicPiece, MosaicRequest.address, hm, hev, hs, leftCut, rightCut, mosaicTime]
  | chunk b κ y y' =>
    have h3 := hv.2.2.2
    rw [P865.request_eq] at h3
    cases hm : mosaicJump x b P κ true (m.2[j]?.getD 0) with
    | none => simp only [readMosaicPiece, MosaicRequest.address, hm] at hev; cases hev
    | some je =>
      simp only [readMosaicPiece, MosaicRequest.address, hm, List.cons.injEq, and_true] at hev
      refine ⟨?_, ?_, ok_of h3.2.1 h3.2.2.2.1, ok_of h3.2.2.1 h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1⟩ <;>
        simp only [readMosaicPiece, MosaicRequest.address, hm, hev, hs, leftCut, rightCut]
  | _ => simp [P865.isRing] at hw

/-- **The ring of a designated face is sliced.** -/
theorem ring_sliced (A : P865.Adm x P q m) {i₀ : ℕ} (h0 : i₀ ∈ P865.rings q e) {ev side runs}
    (he : (mosaicTrace x e)[P865.firstAt x P m q i₀]? = some ev) (hs : ev.step = .face side runs) :
    Sliced x P m q ((P865.rings q e).filter fun i => P865.firstAt x P m q i = P865.firstAt x P m q i₀) runs.length := by
  have rd : ∀ {j r}, q[j]? = some r → P865.isRing r = true → r.address = e → P865.firstAt x P m q j = P865.firstAt x P m q i₀ →
      (readMosaicPiece x P q m j r).outerStart < (readMosaicPiece x P q m j r).outerStop ∧ (readMosaicPiece x P q m j r).events = [ev] := by
    intro j r hj hr ha hfj
    subst ha
    obtain ⟨c, e', z, side', runs', -, h2, -, h3, -, h4, h5, h6, -⟩ := P865.ring_read hr (A.valid j r hj)
    rw [← P865.firstAt_eq hj, hfj, he] at h2; cases h2
    exact ⟨h5, h3⟩
  intro i hi
  obtain ⟨hi, hf⟩ := Finset.mem_filter.1 hi
  obtain ⟨r, hr, r1, r2⟩ := P865.mem_rings.1 hi
  obtain ⟨a1, a2⟩ := rd hr r1 r2 hf
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := slice_ring (A.valid i r hr) r1 a2 hs
  rw [(lc_eq hr).1, (lc_eq hr).2]
  refine ⟨b3, b4, b5, b6, by rwa [← b1, ← b2], by rw [← b1, ← b2]; exact outerAt_eq hr a1, fun hpos => ?_⟩
  rw [← b1] at hpos ⊢
  obtain ⟨-, e', -, side', runs', -, h2, -, -, -, h4, h5, h6, -⟩ := P865.ring_read r1 (A.valid i r hr)
  rw [r2, ← P865.firstAt_eq hr, hf, he] at h2; cases h2
  rw [hs] at h4; cases h4
  obtain ⟨j, w, g1, g2, g3, g4, g5, g6⟩ := P865.ring_full A h0 he hs (o := (readMosaicPiece x P q m i r).outerStart - 1) (by omega)
  refine ⟨j, Finset.mem_filter.2 ⟨P865.mem_rings.2 ⟨w, g1, g2, g3⟩, g4⟩, ?_⟩
  obtain ⟨c1, c2⟩ := rd g1 g2 g3 g4
  rw [(lc_eq g1).2, ← (slice_ring (A.valid j w g1) g2 c2 hs).2.1]
  have hne : j ≠ i := by rintro rfl; rw [hr] at g1; cases g1; omega
  have := (P865.compete A.toFine hr r1 g1 (g3.trans r2.symm) hne).2.2 g2 (by rw [← P865.firstAt_eq g1, ← P865.firstAt_eq hr, g4, hf])
  omega

/-- **The central ring is sliced.** -/
theorem central_sliced (A : P865.Adm x P q m) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    Sliced x P m q (P865.centrals q) (palmBlue x) := by
  intro i hi
  obtain ⟨y, z, hr⟩ := P865.mem_centrals.1 hi
  have hv := (A.valid i _ hr).2.2.2
  rw [P865.request_eq] at hv
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := hv
  have b1 : (readMosaicPiece x P q m i (.central y z)).outerStart = ⌊(palmBlue x : ℝ) * mosaicTime m y⌋₊ := rfl
  have b2 : (readMosaicPiece x P q m i (.central y z)).outerStop = ⌊(palmBlue x : ℝ) * mosaicTime m z⌋₊ := rfl
  rw [(lc_eq hr).1, (lc_eq hr).2]
  refine ⟨ok_of v1 v3, ok_of v2 v4, v5, v6, v7, outerAt_eq hr v7, fun hpos => ?_⟩
  simp only [leftCut] at hpos ⊢
  rw [← b1] at hpos ⊢
  obtain ⟨o, ho⟩ := (P865.central_panel hp).2.2.1 ((readMosaicPiece x P q m i (.central y z)).outerStart - 1) (by omega)
  obtain ⟨j, hj, hjo⟩ := P865.central_full A hp o
  obtain ⟨y', z', hr'⟩ := P865.mem_centrals.1 hj
  refine ⟨j, hj, ?_⟩
  rw [ho, P865.span_eq hr', Finset.mem_Ico] at hjo
  rw [(lc_eq hr').2]
  change (readMosaicPiece x P q m j (.central y' z')).outerStop = _
  have hne : j ≠ i := by rintro rfl; rw [hr] at hr'; cases hr'; omega
  have : (readMosaicPiece x P q m j (.central y' z')).outerStop ≤ (readMosaicPiece x P q m i (.central y z)).outerStart ∨
      (readMosaicPiece x P q m i (.central y z)).outerStop ≤ (readMosaicPiece x P q m j (.central y' z')).outerStart := A.separate j _ i _ hr' hr hne
  omega
end

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {u : MosaicMarks}

theorem axis_lim (S : Run c P x m t C) {i : ℕ} {r : MosaicRequest} (hr : (reqs c)[i]? = some r) (hch : r.isChunk = true) :
    Tendsto (fun n => (P865.outerAt (x n) (P n) (m n) (reqs c) i : ℝ) / P n) atTop (𝓝 (P1790.axis c C i)) := by
  have hk : S12.CoordinateKey.outer (chunkRank (reqs c) i) ∈ c.key.schema.first :=
    P881.key_mem hr (by cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]) (by simp)
  refine (((P1192.coordinate_continuous c _).tendsto _).comp S.cut.fst_nhds).congr fun n => ?_
  change P1192.coordinate c _ (finiteScales c (x n) (P n) (m n)) = _
  rw [P1192.coordinate_read hk]
  simp only [mosaicFirstValue, P1192.chunk_value hr hch]
  simp [P865.outerAt, P865.pieceAt, hr]

/-- The length of the ring which a step cuts off. -/
def stepLen (s : F14.Step) : ℕ := match s with | .face _ runs => runs.length | _ => 0

/-- **The ring of a designated face in a run.** -/
theorem face_rings (S : Spot c P x m t C e a v) (hu : Tendsto (fun n => (m n).1) atTop (𝓝 u.1)) (ht : Tame t u) {i : ℕ}
    (hi : i ∈ P865.rings (reqs c) e) : ∃ L : ℕ → ℕ, Rings x P m t u (reqs c) ((P865.rings (reqs c) e).filter fun i' => OneJump c P x m e i i') L
      (∑ i' ∈ (P865.rings (reqs c) e).filter (fun i' => OneJump c P x m e i i'), P1790.axis c C i') (P1790.axis c C) := by
  obtain ⟨r, hr, hg, ha⟩ := P865.mem_rings.1 hi
  let L : ℕ → ℕ := fun n => (((mosaicTrace (x n) e)[P865.firstAt (x n) (P n) (m n) (reqs c) i]?).map fun ev => stepLen ev.step).getD 0
  have data : ∀ n, ∃ ev side runs, (mosaicTrace (x n) e)[P865.firstAt (x n) (P n) (m n) (reqs c) i]? = some ev ∧ ev.step = .face side runs ∧
      L n = runs.length := by
    intro n
    obtain ⟨-, ev, -, side, runs, -, h2, -, -, -, h4, -⟩ := P865.ring_read hg (P1159.valid_at S.run.run.real hr n)
    rw [ha, ← P865.firstAt_eq hr] at h2
    exact ⟨ev, side, runs, h2, h4, by simp only [L, h2, Option.map_some, Option.getD_some, h4, stepLen]⟩
  have ax : ∀ i' ∈ (P865.rings (reqs c) e).filter (fun i' => OneJump c P x m e i i'),
      Tendsto (fun n => (P865.outerAt (x n) (P n) (m n) (reqs c) i' : ℝ) / P n) atTop (𝓝 (P1790.axis c C i')) :=
    fun i' h => P1790.axis_limit S (Finset.mem_filter.1 h).1
  have fixed := P1790.ring_fixed S hi
  have size : Tendsto (fun n => (L n : ℝ) / P n) atTop
      (𝓝 (∑ i' ∈ (P865.rings (reqs c) e).filter (fun i' => OneJump c P x m e i i'), P1790.axis c C i')) := by
    refine (tendsto_finsetSum _ ax).congr' ?_
    filter_upwards [fixed] with n hn
    obtain ⟨ev, side, runs, h1, h2, h3⟩ := data n
    have := (P865.ring_lengths (P865.adm_of (S.run.run.real n).1) hi h1 h2).1
    rw [hn] at this
    rw [← Finset.sum_div, ← Int.cast_sum, this, h3, Int.cast_natCast]
  refine ⟨L, ?_, hu, ht, S.run.run.seq.scale, ?_, size, ax⟩
  · filter_upwards [fixed] with n hn
    obtain ⟨ev, side, runs, h1, h2, h3⟩ := data n
    rw [← hn, h3]
    exact ring_sliced (P865.adm_of (S.run.run.real n).1) hi h1 h2
  · obtain ⟨κ, h0, hκ⟩ := ring_long S hr hg ha
    refine h0.trans_le (ge_of_tendsto size ?_)
    filter_upwards [hκ, S.run.run.seq.scale.eventually_gt_atTop 0] with n h4 h5
    obtain ⟨ev, side, runs, h1, h2, h3⟩ := data n
    rw [h3, le_div_iff₀ h5]
    exact (h4 ev side runs (by rw [← P865.firstAt_eq hr]; exact h1) h2).le

/-- **The central ring in a run.** -/
theorem central_rings (S : Run c P x m t C) (hu : Tendsto (fun n => (m n).1) atTop (𝓝 u.1)) (ht : Tame t u) :
    Rings x P m t u (reqs c) (P865.centrals (reqs c)) (fun n => palmBlue (x n)) ((P1159.limitOf t).perimeter []) (P1790.axis c C) := by
  obtain ⟨H, g, -⟩ := S.base
  refine ⟨?_, hu, ht, S.seq.scale, g.len, g.blue, fun i hi => ?_⟩
  · filter_upwards [S.named (nil_mem c)] with n ⟨d, hd⟩
    obtain ⟨pair, hp⟩ := P865.cut_of hd
    exact central_sliced (P865.adm_of (S.real n).1) hp
  · obtain ⟨y, z, hr⟩ := P865.mem_centrals.1 hi
    exact axis_lim S hr rfl

end CriticalFK.P593
