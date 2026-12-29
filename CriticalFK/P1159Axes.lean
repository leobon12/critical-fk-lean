import CriticalFK.P1159Sweep
import CriticalFK.P1159Words

/-! P1159: `AxesOwn`: if the rescaled words of the sweeps converge, the sweep which owns a disk is fixed: the step which cuts
off the disk is the only step of its caller with a jump of its size, and this jump is seen in the limit of the words. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
  {m : ℕ → MosaicMarks}

theorem finset_gap {A : Type*} (F : Finset A) (f : A → ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ F, f σ ≠ 0 → δ ≤ |f σ| := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F ha ih =>
    obtain ⟨δ, hd, hδ⟩ := ih
    by_cases h : f a = 0
    · refine ⟨δ, hd, fun σ hσ h1 => ?_⟩
      rcases Finset.mem_insert.1 hσ with rfl | hσ
      · exact absurd h h1
      · exact hδ σ hσ h1
    · refine ⟨min δ |f a|, lt_min hd (abs_pos.2 h), fun σ hσ h1 => ?_⟩
      rcases Finset.mem_insert.1 hσ with rfl | hσ
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hδ σ hσ h1)

/-- **The step of a jump is the only step of its size.** -/
theorem only_step (hT : TreeGood t) (g : P1374.Base (seqData P x t H) ()) {a : S12.Address} {v} (ha : t a = .inr v)
    {I : ℕ → ℕ} {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) (hI : P1374.At (seqData P x t H) () a v I τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ∀ (y : ℕ) e, (requestTrace (x j) a)[y]? = some e →
      abs ((stepSize e.step : ℝ) / P j - |G (path v) τ|) ≤ ε → y = I j := by
  have hg : 0 < |G (path v) τ| := abs_pos.2 h0
  have hfin := finite_big (path v) (P1374.top v) (half_pos hg)
  obtain ⟨δ, hd, hδ⟩ := finset_gap hfin.toFinset fun σ => |G (path v) σ| - |G (path v) τ|
  obtain ⟨ε₀, h1, hI⟩ := hI
  set ε : ℝ := min ε₀ (min (δ / 4) (|G (path v) τ| / 8)) with hε
  have he : 0 < ε := by positivity
  have e2 : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ |G (path v) τ| / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, he, ?_⟩
  filter_upwards [hI ε (min_le_left _ _), P1374.base_ev g (a := a) (v := v) ha he] with j h2 ⟨R, M⟩ y e hy hs
  obtain ⟨σ, hσ⟩ := M.all y (List.getElem?_eq_some_iff.1 hy).1
  have h3 := M.size hσ hy
  change abs ((stepSize e.step : ℝ) / P j - |G (path v) σ|) ≤ ε at h3
  rw [abs_le] at h3 hs
  have h4 : σ ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨(M.dom hσ).2, by linarith [h3.1, h3.2, hs.1, hs.2]⟩
  have h5 : |G (path v) τ| = |G (path v) σ| := by
    by_contra hne
    have h6 := hδ σ h4 (sub_ne_zero.2 (Ne.symm hne))
    have h7 : abs (|G (path v) σ| - |G (path v) τ|) ≤ 2 * ε := by
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2, hs.1, hs.2]
    linarith
  cases hT.ties a v ha τ σ h0 h5
  exact M.right hσ (h2 R M)

/-- The jump of a step in units of the scale is its size. -/
theorem change_size (g : P1374.Base (seqData P x t H) ()) (a : S12.Address) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (y : ℕ) e, (requestTrace (x j) a)[y]? = some e →
      abs ((stepSize e.step : ℝ) / P j - |((forgetStep e.step).2 : ℝ) / P j|) ≤ ε := by
  have h4 : ∀ᶠ j in atTop, 4 / P j < ε / 2 :=
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop g.scale).eventually_lt_const (by positivity)
  filter_upwards [h4, (show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 0, g.ring a (ε / 2) (half_pos hε)] with j h4 hP hr y e hy
  cases hc : finiteCaller (x j) a with
  | none => simp [requestTrace, hc] at hy
  | some d =>
    have ht : requestTrace (x j) a = callerTrace (x j).2.1 d := by simp [requestTrace, hc]
    have hy' := ht ▸ hy
    have h5 := (step_size (x j).2.1 d (δ := ε / 2) (d := (((forgetStep e.step).2 : ℝ)) / P j) hP hy'
      (fun s runs h => hr e (List.mem_of_getElem? hy) s runs h) (half_pos hε) (by
        rw [increment_change, ← step_total (sides_step (x j).2.1 d hy')]
        unfold P1153.sum; ring)).1
    exact h5.trans (by linarith)

theorem filter_rank {A : Type*} (f : A → Bool) : ∀ (l : List A) (i : ℕ) {r}, l[i]? = some r → f r = true →
    (l.filter f)[((l.take i).filter f).length]? = some r
  | [], i, r, h, _ => by simp at h
  | a :: l, 0, r, h, hf => by simp at h; subst h; simp [hf]
  | a :: l, i + 1, r, h, hf => by
    have ih := filter_rank f l i (by simpa using h) hf
    cases ha : f a <;> simp [ha, ih]

theorem sweep_piece {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r)
    (hs : r.isSweep = true) : pieceWithSweep (finiteMosaicPieces x P h m) (sweepRank (mosaicRequests h) i) =
      some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  have h1 := filter_rank (fun p : MosaicPiece x => p.request.isSweep) _ i (piece_at (x := x) (P := P) (m := m) hr)
    (by rw [P562.readMosaicPiece_request]; exact hs)
  have h2 : (finiteMosaicPieces x P h m).map (·.request) = mosaicRequests h := by
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map]
    cases hk : (mosaicRequests h)[k]? with
    | none =>
      cases hq : (finiteMosaicPieces x P h m)[k]? with
      | none => rfl
      | some q => obtain ⟨r, h3, -⟩ := piece_request hq; rw [hk] at h3; cases h3
    | some r => rw [piece_at hk, Option.map_some, P562.readMosaicPiece_request]
  have h3 : (((finiteMosaicPieces x P h m).take i).filter fun p => p.request.isSweep).length = sweepRank (mosaicRequests h) i := by
    conv_rhs => rw [← h2]
    rw [sweepRank, ← List.map_take, List.filter_map, List.length_map]
    rfl
  rw [h3] at h1
  exact h1

/-- The word of a sweep. -/
theorem sweep_word (j : ℕ) {i : ℕ} {n a : S12.Address} {y z : MosaicTime} (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z))
    (hj : mosaicCaller (x j) n = finiteCaller (x j) a) :
    (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (mosaicRequests c.key.requests) i) = stepWordPath (P j)
      ((((requestTrace (x j) a).drop (requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n y)).take
        (requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n z -
          requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n y)).map fun e => forgetStep e.step) := by
  have h : (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (mosaicRequests c.key.requests) i) =
      stepWordPath (P j) ((actualSweep (x j) (P j) c.key.requests (m j) (sweepRank (mosaicRequests c.key.requests) i)).map Prod.fst) := rfl
  rw [h, actualSweep, sweep_piece hr rfl, ← P1374.trace_same hj]
  simp only [Option.map_some, Option.getD_some, List.map_map]
  rfl

theorem AxesOwn_of : AxesOwn := by
  intro c hc l P x t H m hT hS g hF hR w hw i
  rcases owned_window g hF hR l i with h | ⟨n, y, z, a, v, I, τ, k, hr, ha, hf, -, h0, hI, hst, h⟩
  · exact Or.inr h
  have hW : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (mosaicRequests c.key.requests) i)) atTop
      (𝓝 (w.2.2 (sweepRank (mosaicRequests c.key.requests) i))) := tendsto_pi_nhds.1 hw.snd_nhds.snd_nhds _
  have hg : 0 < |G (path v) τ| := abs_pos.2 h0
  have hP : Tendsto P atTop atTop := g.scale
  have hTT := P1153.T_atTop (p := seqData P x t H) g.scale
  refine jump_settles hW hg (τ + 2) (fun ε he => ?_) ?_
  · filter_upwards [h, hf, hst, P1374.At.size g (a := a) (v := v) ha hI (half_pos he), change_size g a (half_pos he),
      P1374.At.near g (a := a) (v := v) ha hI one_pos, hP.eventually_gt_atTop 1, hTT.eventually_ge_atTop 1]
      with j h1 h2 ⟨e, _, h3, _⟩ h4 h5 h6 h7 h8 hq
    obtain ⟨q1, q2⟩ := h1.1 hq
    set f := requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n y
    refine ⟨((I j - f + 1 : ℕ) : ℝ≥0) * P163.clockMesh (P j), ?_, ?_⟩
    · rw [← NNReal.coe_le_coe]
      have hm : (P163.clockMesh (P j) : ℝ) = 1 / F05.peelingTime (P j) :=
        Real.coe_toNNReal _ (by have := P163.clock_pos h7; positivity)
      change (1:ℝ) ≤ F05.peelingTime (P j) at h8
      change |(I j : ℝ) / F05.peelingTime (P j) - τ| ≤ 1 at h6
      have h10 : ((((I j - f : ℕ) : ℝ≥0) : ℝ)) = (I j : ℝ) - f := by rw [NNReal.coe_natCast, Nat.cast_sub q1]
      rw [NNReal.coe_mul, hm, mul_one_div, Nat.cast_add, NNReal.coe_add, h10, Nat.cast_one, NNReal.coe_one, NNReal.coe_add, NNReal.coe_ofNat]
      have h9 : ((I j : ℝ) - f + 1) / F05.peelingTime (P j) ≤ (I j : ℝ) / F05.peelingTime (P j) + 1 := by
        rw [div_add_one (by positivity)]
        exact div_le_div_of_nonneg_right (by have : (0:ℝ) ≤ f := Nat.cast_nonneg _; linarith) (by positivity)
      linarith [(abs_le.1 h6).2]
    · rw [sweep_word j hr h2, move_jump h7 _ (z := forgetStep e.step)]
      · have r1 := h4 e h3
        have r2 := h5 _ e h3
        change abs ((stepSize e.step : ℝ) / P j - |G (path v) τ|) ≤ ε / 2 at r1
        rw [abs_le] at r1 r2 ⊢
        constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]
      · rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' q1, h3]; rfl
  · obtain ⟨ε, he, ho⟩ := only_step hT g ha h0 hI
    refine ⟨min (ε / 2) (|G (path v) τ| / 2), by positivity, ?_⟩
    filter_upwards [h, hf, ho, change_size g a (half_pos he), hP.eventually_gt_atTop 1] with j h1 h2 h3 h4 h5 θ hθ
    rw [sweep_word j hr h2] at hθ
    have r1 := hθ.trans (min_le_left _ _)
    have r2 := hθ.trans (min_le_right _ _)
    obtain ⟨b, z', h6, h7⟩ := jump_move h5 _ (θ := θ) (by
      intro h6; rw [h6, abs_zero, zero_sub, abs_neg, abs_of_pos hg] at r2; linarith)
    rw [List.getElem?_map, List.getElem?_take] at h6
    split_ifs at h6 with h8
    · rw [List.getElem?_drop] at h6
      obtain ⟨e, h9, rfl⟩ := Option.map_eq_some_iff.1 h6
      have r3 := h4 _ e h9
      rw [h7] at r1
      have r4 := h3 _ e h9 (by
        rw [abs_le] at r1 r3 ⊢
        constructor <;> linarith [r1.1, r1.2, r3.1, r3.2])
      exact h1.2 ⟨by omega, by omega⟩
    · simp at h6

end CriticalFK.P1159
#print axioms CriticalFK.P1159.AxesOwn_of
