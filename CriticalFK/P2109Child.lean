import CriticalFK.P2063Plan
import CriticalFK.P2064Mate
import CriticalFK.P2064Limit
import CriticalFK.P2010Side

/-! P2109: two callers with the same word on the same source-rooted disk detach the same piece of it at each step (`child_partner`); and the labels of the
state after a jump converge uniformly in the height (`label_unif`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P2109
open I01 S03 S08 S48 P656 P660

section
variable {k : ℕ} {x : FiniteSample k}

/-- The states of a caller, their validity, exactness and their piece of the common disk. -/
theorem state_piece {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {D : Filling}
    {r : DiskDart D.2 ≃ DiskDart c.disk.filling.2} (hr : S48.IsReroot D c.disk.filling c.sourceIndex r) {i : ℕ} {ev} (hev : (callerTrace x c)[i]? = some ev) :
    ∃ z, stateOf x c i = some z ∧ IsPeelEvent x z ev ∧ runLengths (callerSplit x c) ((callerSteps x c).take i) = some z.frame.lengths ∧
      (P872.Exact c.disk → P872.Exact z.disk) ∧
      ∃ l P, ∃ ρ : DiskDart P.filling.2 ≃ DiskDart z.disk.filling.2, Run D (wholePiece D) (callerSplit x c) ((callerSteps x c).take i) l ∧
        l.getLast? = some P ∧ Rooted z P.filling ρ ∧ ∀ b, c.disk.dart (r (P.dart b)) = z.disk.dart (ρ b) := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at hev
  | some t =>
    let z₀ : PeelState (ST1.representative x.1.1) := ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) z₀ := by simp only [callerTrace, ht, routeTrace, z₀]
    have hs : callerSplit x c = z₀.frame.lengths := by simp only [callerSplit, ht, Option.getD_some, z₀]
    have hlt := (List.getElem?_eq_some_iff.1 hev).1
    obtain ⟨z, hz⟩ : ∃ z, stateOf x c i = some z := by
      unfold stateOf
      split_ifs with h
      · exact ⟨_, rfl⟩
      · rw [List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
    have hz' : (if i = 0 then some z₀ else ((peelTrace x (6 * (k + 1) + 1) z₀)[i - 1]?).map (·.after)) = some z := by
      rw [← htr, ← hz]; simp only [stateOf, ht, Option.getD_some, z₀]
    obtain ⟨-, h2, l, P, ρ, h3, h4, h5, h6⟩ := P1172.survivor_run (x := x) i (6 * (k + 1) + 1) z₀ (caller_initial hc ht) D (wholePiece D) r
      (caller_initial_root hc ht hr) (fun b => c.disk.dart (r b)) (fun _ => rfl) z hz'
    obtain ⟨k1, k2⟩ := P2010.state_read (x := x) i (6 * (k + 1) + 1) z₀ (caller_initial hc ht) z hz'
    refine ⟨z, hz, h2 ev (by rw [← htr]; exact hev), by rw [hs, callerSteps, htr]; exact k2, fun hx => ?_, l, P, ρ, by rw [hs, callerSteps, htr]; exact h3, h4, h5, h6⟩
    exact (P872.callerTrace_step hx hev (z := z) hz).2
end

/-- **The detached disks of two partners.** -/
theorem child_partner {k k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'} {c : FanCaller (ST1.representative x.1.1)} {c' : FanCaller (ST1.representative x'.1.1)}
    (hc : CallerValid c) (hc' : CallerValid c') {D : Filling} {r : DiskDart D.2 ≃ DiskDart c.disk.filling.2} {r' : DiskDart D.2 ≃ DiskDart c'.disk.filling.2}
    (hr : S48.IsReroot D c.disk.filling c.sourceIndex r) (hr' : S48.IsReroot D c'.disk.filling c'.sourceIndex r') (h1 : callerSplit x c = callerSplit x' c')
    (h2 : callerSteps x c = callerSteps x' c') {i : ℕ} {ev} (hev : (callerTrace x c)[i]? = some ev) :
    ∃ ev', (callerTrace x' c')[i]? = some ev' ∧ ev'.step = ev.step ∧ ev.child.filling.1 = ev'.child.filling.1 ∧ ∀ l < ev.child.filling.1, ∃ β b b',
      boundaryDart ev.child.filling.2 l = some b ∧ ev.child.dart b = c.disk.dart (r β) ∧
      boundaryDart ev'.child.filling.2 l = some b' ∧ ev'.child.dart b' = c'.disk.dart (r' β) := by
  have h3 : (callerSteps x' c')[i]? = some ev.step := by rw [← h2]; simp [callerSteps, hev]
  obtain ⟨ev', hev', h4⟩ : ∃ ev', (callerTrace x' c')[i]? = some ev' ∧ ev'.step = ev.step := by
    simpa [callerSteps] using h3
  refine ⟨ev', hev', h4, ?_⟩
  obtain ⟨z, -, a1, a2, -, l, P, ρ, a3, a4, a5, a6⟩ := state_piece hc hr hev
  obtain ⟨z', -, b1, b2, -, l', P', ρ', b3, b4, b5, b6⟩ := state_piece hc' hr' hev'
  rw [← h1, ← h2] at b2 b3
  obtain rfl := P489.run_unique a3 b3
  obtain rfl := Option.some.inj (a4.symm.trans b4)
  have hz := Option.some.inj (a2.symm.trans b2)
  obtain ⟨L⟩ := event_lift a5 a1
  obtain ⟨L'⟩ := event_lift b5 b1
  have e1 := L'.attach
  rw [h4] at e1
  have e2 := (P489.attach_unique (a5.per.trans (valid_perimeter a1.1)) a1.2.2.2.1 L.attach e1).1
  have key : ∀ (A B : Piece P.filling), A = B → A.filling.1 = B.filling.1 ∧ ∀ l < A.filling.1, ∃ a b, boundaryDart A.filling.2 l = some a ∧
      boundaryDart B.filling.2 l = some b ∧ A.dart a = B.dart b := by
    rintro A _ rfl
    refine ⟨rfl, fun l hl => ?_⟩
    obtain ⟨a, ha⟩ := P490.bd_exists A.filling.2 (by omega) l
    exact ⟨a, a, ha, ha, rfl⟩
  obtain ⟨e3, e4⟩ := key _ _ e2
  refine ⟨e3, fun l hl => ?_⟩
  obtain ⟨b, b', g1, g2, g3⟩ := e4 l hl
  refine ⟨P.dart (L.childMap b), b, b', g1, ?_, g2, ?_⟩
  · rw [a6, L.child_eq]
  · change L.childMap b = L'.childMap b' at g3
    rw [g3, b6, L'.child_eq]

/-- **`P2064.label_near` uniformly in the height.** -/
theorem label_unif {D : Type} {b : S07.Branch D} (hb : S09.LabelInput b) {a : S07.Side} {t : ℝ≥0} {post : Bool} (ht : (t : ℝ≥0∞) < (S07.branchPath b).1)
    (h0 : post = false → 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (s : ℝ≥0) (p : Bool) (k h : ℝ), 0 ≤ h → h ≤ S09.stateHeight (S07.branchPath b) a t post → (s : ℝ≥0∞) < (S07.branchPath b).1 →
      (p = false → 0 < s) → 0 ≤ k → k ≤ S09.stateHeight (S07.branchPath b) a s p → |(s : ℝ) - t| < η →
      |S09.stateHeight (S07.branchPath b) a s p - S09.stateHeight (S07.branchPath b) a t post| < η → |k - h| < η →
        dist (S09.Bstate b a s p k) (S09.Bstate b a t post h) < ε := by
  by_contra hcon
  push Not at hcon
  choose s p k h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨g, hg, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S09.stateHeight (S07.branchPath b) a t post)).tendsto_subseq (x := h) fun n => ⟨h1 n, h2 n⟩
  have key : ∀ (f : ℕ → ℝ) (c : ℝ), (∀ n, |f n - c| < 1 / ((n : ℝ) + 1)) → Tendsto (fun n => f (φ n)) atTop (𝓝 c) := fun f c hf =>
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf n).le) tendsto_one_div_add_atTop_nhds_zero_nat)).comp hφ.tendsto_atTop
  have hk : Tendsto (fun n => k (φ n)) atTop (𝓝 g) := by
    have h11 := (key (fun n => k n - h n) 0 fun n => by simpa using h9 n).add hlim
    simpa using h11
  have l1 := P2064.label_lim hb ht h0 hg.1 hg.2 (l := atTop) (.of_forall fun n => ⟨h3 (φ n), h4 (φ n), h5 (φ n), h6 (φ n)⟩) (key _ _ h7) (key _ _ h8) hk
  have l2 := P2064.label_lim hb ht h0 hg.1 hg.2 (l := atTop) (s := fun _ : ℕ => t) (p := fun _ => post) (k := fun n => h (φ n))
    (.of_forall fun n => ⟨ht, h0, h1 (φ n), h2 (φ n)⟩) tendsto_const_nhds tendsto_const_nhds hlim
  have l3 := l1.dist l2
  rw [dist_self] at l3
  obtain ⟨n, hn⟩ := (l3.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.2 (h10 (φ n)))
end CriticalFK.P2109
