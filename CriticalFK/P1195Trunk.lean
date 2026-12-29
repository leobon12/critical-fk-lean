import CriticalFK.P1195Zero
import CriticalFK.P465Signs
import CriticalFK.P201Null
import CriticalFK.P201Ext
import CriticalFK.P201Touch
import CriticalFK.P1169Defs

/-! P1195: **the loops of the trunk seen from outside.** Just after a loop has been
completed the path has met it only near the point where the loop begins and ends; so near
the rest of the loop the mean of the stage is the constant of the field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1195
open S10 S44 P465
open S07 (SignedRecord geometricMarks)
open S05 (parentTrace)

/-- Stages of an exploration: the loops of the first stage are screened by the others, and
the point `w` is in one of them with positive probability. -/
def StagesAt (c : ℝ) : Prop := ∃ w ∈ points dWin, ∃ A : ℕ → Fld dWin → Layer,
  (∀ k, P201.IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} (A k)) ∧
  levelLaw c {J | ¬ ∃ n, CellIndex dWin (A 0 J) n ∧ w ∈ points (cell dWin (A 0 J) n) ∧
    (A 0 J).label n ≠ c} < 1 ∧
  ∀ᵐ J ∂levelLaw c, ∀ n, CellIndex dWin (A 0 J) n → (A 0 J).label n ≠ c →
    closure (points (cell dWin (A 0 J) n)) ⊆ points dWin ∧
    P1169.Screened dWin (fun k => A k J) (cell dWin (A 0 J) n) c

section
variable {c : ℝ} {x y : ℂ} {ς : ℝ≥0 → SignedRecord → ℝ≥0} {J : Fld dWin}

/-- A stage soon after a given free time. -/
theorem soon (H : Smp c x y ς J) {b : ℝ≥0} (hb : Free (signedExploration c x y J) b) {ε : ℝ≥0}
    (hε : 0 < ε) : ∃ N k, b < tm ς (signedExploration c x y J) N k ∧
      tm ς (signedExploration c x y J) N k < b + ε := by
  set F := signedExploration c x y J with hF
  obtain ⟨s, hs1, hs2⟩ := H.dense b hb ε hε
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 ((H.cont s).eventually (gt_mem_nhds hs2))
  have hu' : (0 : ℝ) < u - s := sub_pos.2 (NNReal.coe_lt_coe.2 hu)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hu'
  set n := ⌈(s : ℝ) * (N + 1)⌉₊ with hn
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : s ≤ (n : ℝ≥0) / ((N : ℝ≥0) + 1) := by
    rw [← NNReal.coe_le_coe]; push_cast
    rw [le_div_iff₀ hN0]; exact Nat.le_ceil _
  have h2 : (n : ℝ≥0) / ((N : ℝ≥0) + 1) < u := by
    rw [← NNReal.coe_lt_coe]; push_cast
    rw [div_lt_iff₀ hN0]
    have h3 : (n : ℝ) < s * (N + 1) + 1 := Nat.ceil_lt_add_one (mul_nonneg s.2 hN0.le)
    rw [div_lt_iff₀ hN0] at hN
    linarith
  exact ⟨N, n, hs1.trans_le (H.mono.monotone h1), hsub ⟨h1, h2⟩⟩

/-- **One loop, seen from outside at a stage soon after its end.** -/
theorem screen (H : Smp c x y ς J) (hd : GoodMarks x y) {j : ℕ} {a b : ℝ≥0} {V : Set ℂ}
    (hj : (signedExploration c x y J).geometry.excursion j = some (a, b))
    (L : Lp (parentTrace (geometricMarks x y) (signedExploration c x y J).geometry) a b V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N k, b ≤ tm ς (signedExploration c x y J) N k ∧ ∀ q ∈ frontier V,
      δ ≤ ‖q - parentTrace (geometricMarks x y) (signedExploration c x y J).geometry b‖ →
      ∀ᶠ z in 𝓝 q, z ∉ closure V →
        z ∉ ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k)).trace →
        layerMean dWin ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k)) z = c := by
  set F := signedExploration c x y J with hF
  set β := parentTrace (geometricMarks x y) F.geometry with hβ
  have G := H.good
  have hc : Continuous β := P103.parentTrace_continuous _ G.tame
  obtain ⟨ε, hε, hεd⟩ := Metric.continuousAt_iff.1 hc.continuousAt δ hδ
  have hfb : Free F b := free_end G hj
  obtain ⟨N, k, h1, h2⟩ := soon H hfb (ε := ⟨ε, hε.le⟩) hε
  set t := tm ς F N k with ht
  refine ⟨N, k, h1.le, fun q hq hqd => ?_⟩
  have hqV : q ∈ closure V := frontier_subset_closure hq
  have hne : β b ≠ q := fun h => by
    rw [← h, sub_self, norm_zero] at hqd; exact absurd hqd (not_le.2 hδ)
  set K : Set ℂ := β '' Icc 0 a ∪ β '' Icc b t with hK
  have hKc : IsClosed K := (isCompact_Icc.image hc).isClosed.union (isCompact_Icc.image hc).isClosed
  have hqK : q ∉ K := by
    rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · rcases hr.2.lt_or_eq with h | h
      · exact L.fresh r h hqV
      · exact hne (by rw [h]; exact L.closed.symm)
    · have h3 : dist r b < ε := by
        have h4 : (r : ℝ) < b + ε := by exact_mod_cast (hr.2.trans_lt h2)
        have h5 : (b : ℝ) ≤ r := hr.1
        rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have h6 := hεd h3
      rw [dist_eq_norm] at h6
      exact absurd hqd (not_le.2 h6)
  have hO : IsOpen (Kᶜ ∩ points dWin) := hKc.isOpen_compl.inter dWin.isOpen
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO q ⟨hqK, by rw [pts]; exact L.inside hqV⟩
  filter_upwards [Metric.ball_mem_nhds q hρ] with z hz hzV hzt
  have hoff : z ∈ P201.off dWin (F.revealed t) := ⟨(hball hz).2, hzt⟩
  rw [P201.layerMean_eq, ite_eq_left hoff]
  by_contra hl
  obtain ⟨b', hb', j', a', V', hj', L', hzV'⟩ := loop_of_label G hd (H.lab N k) hoff hl
  have hVV : V' ≠ V := fun h => hzV (subset_closure (h ▸ hzV'))
  have hbb : b ≠ b' := fun h => by subst h; exact hVV (L'.set_eq L)
  have f1 := (G.tour.zeroGap_iff b).1 hfb.1
  have hfb' : Free F b' := free_end G hj'
  have f1' := (G.tour.zeroGap_iff b').1 hfb'.1
  have hrim : ∀ w ∈ frontier V', w ∈ K := by
    intro w hw
    rw [L'.rim] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    by_cases h3 : r ≤ a
    · exact Or.inl ⟨r, ⟨zero_le, h3⟩, rfl⟩
    by_cases h4 : b ≤ r
    · exact Or.inr ⟨r, ⟨h4, hr.2.trans hb'⟩, rfl⟩
    exfalso
    rcases lt_or_gt_of_ne hbb with h5 | h5
    · exact f1 ⟨j', a', b', hj', hr.1.trans_lt (not_le.1 h4), h5⟩
    · exact f1' ⟨j, a, b, hj, (not_le.1 h3).trans_le hr.2, h5⟩
  have h6 : ball q ρ ⊆ V' := sub_of_front (convex_ball q ρ).isPreconnected L'.isOpen
    (fun w hw h => (hball hw).1 (hrim w h)) ⟨z, hz, hzV'⟩
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hqV _ L'.isOpen (h6 (mem_ball_self hρ))
  exact hbb (L.time_eq (marks hd) G.tour.fine.gen L' hv2 hv1)

end

/-- **Stages exist.** -/
theorem stages_at (hF : S43.U6_1a) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk)
    (h4 : Q13_loops) (h5 : Q13_dense) (h6 : Q13_grid) (c : ℝ) : StagesAt c := by
  have h1 : P201.TV := ⟨hF.1, hF.2.1⟩
  have hg := P201.gap_pos
  have hd : GoodMarks (1 : ℂ) (-1) := by
    refine ⟨by simp [S04.boundaryCircle], by simp [S04.boundaryCircle], fun h => ?_⟩
    have := congrArg Complex.re h
    norm_num at this
  obtain ⟨ς, k1, k2⟩ := h6 c 1 (-1) hd
  have hs := ae_smp h1 hT h2 h3 h4 hd k1 k2
  have hl := ae_long (ae_disk (c := c) h1 hT h2 h3 h4 hd) k2
  obtain ⟨w, hw, T, hq⟩ := some_loop h1 hT h2 h3 h4 h5 hd k1 hs hl
  let σ : ℕ → ℝ≥0
    | 0 => (T : ℝ≥0)
    | i + 1 => ((Nat.unpair i).2 : ℝ≥0) / (((Nat.unpair i).1 : ℝ≥0) + 1)
  have hst (i : ℕ) := stage h1 hT h2 h3 h4 hd (k1 (σ i)).1 (k1 (σ i)).2 (ρ := fun _ => 0)
    measurable_const measurable_const
  choose A hA eA using hst
  have hP : IsProbabilityMeasure (levelLaw c) := P201.gff_prob bd c
  have mc : ∀ (B : Layer), P201.off dWin (store (B, 0)) = P201.off dWin B ∧
      ∀ z, layerMean dWin (store (B, 0)) z = layerMean dWin B z :=
    fun B => mean_congr rfl fun n hn => Function.update_of_ne (out_idx _ hn) _ _
  have hlab (B : Layer) {n : ℕ} (hn : P201.idx (P201.off dWin B) n) :
      (store (B, 0)).label n = B.label n := Function.update_of_ne (out_idx _ hn) _ _
  have tm0 : ∀ F : SignedRecord, tm ς F 0 T = ς T F := fun F => by unfold tm; congr 1; simp
  refine ⟨w, hw, A, hA, ?_, ?_⟩
  · have hnull : ∀ᵐ J ∂levelLaw c, w ∉ (L2 c dWin J).trace :=
      P201.graph_pair (p := fun _ A => w ∉ A.trace)
        (h1.2 dWin dom_disk.dir c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1
        (P201.point_null P201.bd_dWin (a := 2 * heightGap) (b := 2 * heightGap) (by linarith) (by linarith)
          (h1.2 dWin dom_disk.dir c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1.2 hw)
    refine lt_of_le_of_lt (measure_mono_ae ?_) (show levelLaw c (Out c 1 (-1) ς w T) < 1 from ?_)
    · filter_upwards [eA 0, hnull, stage_fill h1 (hA 0)] with J e1 e2 e3 hJ
      by_contra hO
      refine hJ ?_
      have hoff : w ∈ P201.off dWin (A 0 J) := by
        refine ⟨hw, fun h => e2 ?_⟩
        rw [← e3.1]
        by_contra hn
        exact (fill_off_le (x := (A 0 J, fun n => Yf c (A 0 J) n J)) (Sel := {c}) ⟨hw, hn⟩).2 h
      obtain ⟨g1, g2⟩ := P201.ix_spec hoff
      refine ⟨_, (P201.cellIndex_iff _ _ _).2 g1, P201.mem_cell.2 (P201.mem_cel_ix hoff), fun h => hO ?_⟩
      show Nc _ _ _ _
      have e4 := (mc ((signedExploration c 1 (-1) J).revealed (ς T (signedExploration c 1 (-1) J)))).1
      have e5 : A 0 J = store ((signedExploration c 1 (-1) J).revealed (ς T (signedExploration c 1 (-1) J)), 0) := e1
      rw [e5, e4] at h hoff
      rw [hlab _ (P201.ix_spec hoff).1] at h
      exact ⟨0, Finset.mem_singleton_self 0, hoff, h⟩
    · rw [measureReal_def] at hq
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).1 (by rwa [ENNReal.toReal_one])
  · filter_upwards [ae_all_iff.2 eA, hs] with J e1 H n hn hln
    set F := signedExploration c 1 (-1) J with hFd
    have G := H.good
    have e5 : A 0 J = store (F.revealed (ς T F), 0) := e1 0
    set R := F.revealed (tm ς F 0 T) with hR
    have e5' : A 0 J = store (R, 0) := by rw [e5, hR, tm0]
    have hn' : P201.idx (P201.off dWin R) n := by
      have := (P201.cellIndex_iff _ _ _).1 hn
      rwa [e5', (mc R).1] at this
    have hln' : R.label n ≠ c := by rwa [e5', hlab R hn'] at hln
    obtain ⟨z, hz⟩ : ∃ z, z ∈ P201.cel (P201.off dWin R) n := by
      rw [P201.cel_idx hn']; exact ⟨_, P201.self_cmp hn'.1⟩
    have hz1 := P201.mem_cel.1 hz
    have hzo : z ∈ P201.off dWin R := hz1.1
    have hzn : P201.ix (P201.off dWin R) z = n := hz1.2.1
    obtain ⟨b, hb, j, a, V, hj, L, hzV⟩ := loop_of_label G hd (H.lab 0 T) hzo (by rw [hzn]; exact hln')
    have hcell (N k : ℕ) (hNk : b ≤ tm ς F N k) := L.cell G hd (H.tr N k) hNk hzV
    have hWV : points (cell dWin (A 0 J) n) = V := by
      rw [P201.cell_eq, e5', (mc R).1, ← (hcell 0 T hb).2, hzn]; rfl
    refine ⟨by rw [hWV, pts]; exact L.inside, parentTrace (geometricMarks 1 (-1)) F.geometry b,
      |c| + 2 * heightGap, fun δ hδ => ?_⟩
    obtain ⟨N, k, g1, g2⟩ := screen H hd hj L hδ
    obtain ⟨g3, g4⟩ := hcell N k g1
    set R' := F.revealed (tm ς F N k) with hR'
    have e6 : A (Nat.pair N k + 1) J = store (R', 0) := by
      have := e1 (Nat.pair N k + 1)
      simp only [σ, Nat.unpair_pair] at this
      exact this
    refine ⟨Nat.pair N k + 1, P201.ix (P201.off dWin R') z, ?_, ?_, fun q => ?_, ?_⟩
    · show CellIndex dWin (A _ J) _
      rw [e6, P201.cellIndex_iff, (mc R').1]; exact (P201.ix_spec g3).1
    · show cell dWin (A _ J) _ = _
      refine TopologicalSpace.Opens.ext ?_
      rw [show ((cell dWin (A 0 J) n : Window) : Set ℂ) = V from hWV, e6, P201.cell_eq, (mc R').1]
      exact g4
    · show |layerMean dWin (A _ J) q| ≤ _
      rw [e6, (mc R').2, P201.layerMean_eq]
      split_ifs with hq
      · rcases label_mem (H.lab N k _ ((P201.cellIndex_iff _ _ _).2 (P201.ix_spec hq).1)) with h | h | h
        · rw [h]; linarith
        · rw [h]; exact (abs_sub _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
        · rw [show _ = c + 2 * heightGap from h]
          exact (abs_add_le _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
      · rw [abs_zero]; positivity
    · intro q hq hqd
      rw [hWV] at hq ⊢
      filter_upwards [g2 q hq hqd] with v hv v1 v2
      show layerMean dWin (A _ J) v = c
      have v2' : v ∉ (A (Nat.pair N k + 1) J).trace := v2
      rw [e6] at v2' ⊢
      rw [(mc R').2]
      exact hv v1 v2'

end CriticalFK.P1195
