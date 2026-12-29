import CriticalFK.P2013Flow
import CriticalFK.P2013Cuts
import CriticalFK.P2013Nums

/-! P2013: the numbers of tested samples in the limit: the two cuts tend to times before the lifetime, the limit path oscillates little before the
first one and has a dip on each side before the second one (`Cuts`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2013
open I01 S08 S09 P579 P1491

variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {U : Ultrafilter ℕ} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}
  {e : PassageCase} {o : ℕ → ℕ}

/-- The limit of the cut `q ρ`. -/
def cutTime (s : ℝ) (q : ℚ) : ℝ≥0 := Real.toNNReal ((q:ℝ) / s)

/-- The coordinate of the path which belongs to a side. -/
def idx (a : F14.Side) : Fin 2 := if a = .left then 0 else 1

namespace Flow
variable (F : Flow U ρ G x h s X view σ l)
include F

theorem pos (n : ℕ) : (0:ℝ) < (G n).trace.perimeter := zero_lt_one.trans (F.one n)

theorem unit_ratio : Tendsto (fun n => unitPerimeter (ρ n) / (G n).trace.perimeter) U (𝓝 (1/s)) := by
  have := (F.tr.size.mono_left F.ultra).inv₀ F.tr.size_pos.ne'
  rw [one_div]
  exact this.congr fun n => inv_div _ _

theorem cut_ratio (hρ : Tendsto ρ atTop atTop) {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n => ((⌊(q:ℝ) * ρ n⌋₊ : ℕ) : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (cutTime s q : ℝ)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h1 := ((tendsto_nat_floor_mul_div_atTop hq'.le).comp hρ).mono_left F.ultra
  have h2 := (F.tr.time.mono_left F.ultra)
  have h3 := h1.div h2 F.tr.size_pos.ne'
  rw [show (cutTime s q : ℝ) = (q:ℝ) / s from Real.coe_toNNReal _ (div_nonneg hq'.le F.tr.size_pos.le)]
  refine h3.congr' ?_
  filter_upwards [F.ultra (hρ.eventually (eventually_gt_atTop 0))] with n hn
  simp only [Function.comp_apply, Pi.div_apply]
  exact div_div_div_cancel_right₀ hn.ne' _ _

omit F in
theorem len_eq (n : ℕ) (a : F14.Side) (u : ℕ) :
    len G x n a u = (((splitAt (G n).trace (x n)).get a : ℝ) + (G n).trace.path u (idx a)) / (G n).trace.perimeter := by
  unfold len P187.sd P187.ht idx
  rw [path_disp]; push_cast; rfl

omit F in
theorem len_zero (n : ℕ) (a : F14.Side) (u : ℕ) : len G x n a u = len G x n a 0 + ((G n).trace.path u (idx a) : ℝ) / (G n).trace.perimeter := by
  rw [len_eq, len_eq, add_div, add_div]
  simp [SegmentTrace.path]

theorem mid_zero : Mid U G X.path l (fun _ => 0) 0 true := by
  have h0 : ∀ n, P187.clock (l n) ((G n).trace.perimeter) 0 = 0 := fun n => by
    unfold P187.clock P187.tm
    simp only [Nat.cast_zero, zero_mul]
    exact le_antisymm (by rw [OrderIso.symm_apply_le]; exact zero_le) zero_le
  exact ⟨by rw [ENNReal.coe_zero]; exact F.label.1.1, by simp only [h0]; exact tendsto_const_nhds, .inl ⟨rfl, Eventually.of_forall fun n => zero_le⟩⟩

theorem side_zero (a : F14.Side) : Tendsto (fun n => len G x n a 0) U (𝓝 (S07.sidePath X.path (continuumSide a) 0)) :=
  F.mid_side F.mid_zero a

/-- A time before the limit of the sequence `m` has states with number below `m n`, whose sides tend to the path. -/
theorem state_before {t τ : ℝ≥0} (ht : t < τ) (hl : (t : ℝ≥0∞) < X.path.1) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (τ:ℝ))) :
    ∃ u : ℕ → ℕ, (∀ᶠ n in U, u n ≤ m n) ∧ ∀ a, Tendsto (fun n => len G x n a (u n)) U (𝓝 (S07.sidePath X.path (continuumSide a) t)) := by
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
  have hF := F.frame H h2
  have htH := (ENNReal.coe_lt_coe.1 h1).le
  have hd : (0:ℝ) < (τ - t)/2 := by have : (t:ℝ) < τ := ht; linarith
  refine ⟨fun n => P165.count ((G n).trace.perimeter) (l n t), ?_, fun a => ?_⟩
  · filter_upwards [(hF.near _ hd), (Metric.tendsto_nhds.1 hm) _ hd] with n h3 h4
    have h5 := abs_lt.1 (h3.1 t htH)
    rw [Real.dist_eq] at h4
    have h4 := abs_lt.1 h4
    have h6 : (P187.tm ((G n).trace.perimeter) (P165.count ((G n).trace.perimeter) (l n t)) : ℝ) ≤ l n t :=
      NNReal.coe_le_coe.2 ((P187.le_count (F.one n)).1 le_rfl)
    rw [P187.coe_tm (F.one n)] at h6
    have h7 : ((P165.count ((G n).trace.perimeter) (l n t) : ℕ) : ℝ) / F05.peelingTime ((G n).trace.perimeter) < (m n : ℝ) / F05.peelingTime ((G n).trace.perimeter) := by
      linarith [h5.1, h5.2, h4.1, h4.2]
    exact_mod_cast ((div_lt_div_iff_of_pos_right (P165.time_pos (F.one n))).1 h7).le
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hF.value hε] with n hn using hn t htH a

variable (hρ : Tendsto ρ atTop atTop) (he : e.regime.Valid)
  (hN : ∀ᶠ n in U, Nums e (ρ n) (unitPerimeter (ρ n)) (G n).trace (o n))
include hρ he hN

omit he in
/-- The second cut comes before the end: there the polygon is wide. -/
theorem cut_live (hh : 0 < e.regime.helperOuter) (hsep : 0 < e.regime.separation) : (cutTime s e.regime.helperOuter : ℝ≥0∞) < X.path.1 := by
  by_contra hcon
  have hv : S07.CornerRegular X.path := F.label.1
  have hs := F.tr.size_pos
  have hc : (0:ℝ) < (e.regime.separation : ℝ) / s := div_pos (by exact_mod_cast hsep) hs
  set c : ℝ := (e.regime.separation : ℝ) / s
  have hT : ((X.path.1.toNNReal : ℝ≥0) : ℝ≥0∞) = X.path.1 := ENNReal.coe_toNNReal hv.2.1.ne
  have : (𝓝[<] X.path.1.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by
    rw [← ENNReal.coe_lt_coe, hT, ENNReal.coe_zero]; exact hv.1⟩
  obtain ⟨t, h1, h2⟩ := ((hv.2.2.1.eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin).exists
  have ht : (t : ℝ≥0∞) < X.path.1 := by rw [← hT]; exact ENNReal.coe_lt_coe.2 h2
  have ht' : t < cutTime s e.regime.helperOuter := ENNReal.coe_lt_coe.1 (ht.trans_le (not_lt.1 hcon))
  obtain ⟨u, h3, h4⟩ := F.state_before ht' ht (F.cut_ratio hρ hh)
  have h5 := (h4 .left).add (h4 .right)
  have h6 : Tendsto (fun n => 1 / ((G n).trace.perimeter : ℝ)) U (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds F.lim
  have h7 := (F.unit_ratio.const_mul (e.regime.separation : ℝ))
  have h8 : (e.regime.separation : ℝ) * (1/s) ≤ S07.sidePath X.path (continuumSide .left) t + S07.sidePath X.path (continuumSide .right) t + 0 := by
    refine le_of_tendsto_of_tendsto h7 (h5.add h6) ?_
    filter_upwards [h3, hN, F.word] with n g1 g2 g3
    have g4 := g2.wide _ g1
    have hp := F.pos n
    rw [len_eq, len_eq, ← add_div, ← add_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hp.le
    have g5 : ((splitAt (G n).trace (x n)).left : ℤ) = x n - 1 ∧ ((splitAt (G n).trace (x n)).right : ℤ) = (G n).trace.perimeter - 1 - x n := by
      unfold splitAt; dsimp only; omega
    have g6 : ((splitAt (G n).trace (x n)).left : ℝ) = x n - 1 := by exact_mod_cast g5.1
    have g7 : ((splitAt (G n).trace (x n)).right : ℝ) = (G n).trace.perimeter - 1 - x n := by exact_mod_cast g5.2
    simp only [SideLengths.get, idx, ite_true, reduceCtorEq, ite_false, g6, g7]
    linarith
  have h9 : S07.sidePath X.path (continuumSide .left) t + S07.sidePath X.path (continuumSide .right) t = (X.path.2.val t).1 + (X.path.2.val t).2 := rfl
  rw [h9, mul_one_div, add_zero] at h8
  exact absurd h1 (not_lt.2 h8)

/-- **The limit numbers.** -/
theorem cuts (hQ : ∀ q : ℚ, 0 < q → ∀ a, ¬ S07.IsJump X.path (cutTime s q, a)) (h0 : 0 < e.regime.helperEta) :
    Cuts X.path (cutTime s e.regime.helperEta) (cutTime s e.regime.helperOuter) ((e.regime.v : ℝ)/s) ((e.regime.D : ℝ)/s) := by
  obtain ⟨v0, vD, -, Ds, -⟩ := P1930.reals he
  have hs := F.tr.size_pos
  have hv : S07.CornerRegular X.path := F.label.1
  have h12 : e.regime.helperEta < e.regime.helperOuter := he.2.2.2.1
  have h02 := h0.trans h12
  have hlt : cutTime s e.regime.helperEta < cutTime s e.regime.helperOuter := by
    refine (Real.toNNReal_lt_toNNReal_iff (div_pos (by exact_mod_cast h02) hs)).2 ?_
    exact div_lt_div_of_pos_right (by exact_mod_cast h12) hs
  have hlive := F.cut_live hρ hN h02 (by
    have : (0:ℝ) < e.regime.separation := by linarith
    exact_mod_cast this)
  have hquiet : ∀ q : ℚ, 0 < q → ∀ a, S07.contourAfter X.path a (cutTime s q) = S07.contourBefore X.path a (cutTime s q) := fun q hq a => by
    refine le_antisymm (not_lt.1 fun hcon => hQ q hq a (P184.isJump_of_duration hcon)) (P183.before_le_after _ _ _)
  refine ⟨div_pos v0 hs, ?_, hlt, hlive, hquiet _ h0, hquiet _ h02, ?_, ?_⟩
  · rw [← mul_div_assoc]; exact div_lt_div_of_pos_right vD hs
  · intro a r h1 h2
    obtain ⟨b, rfl⟩ := P490.side_surj a
    set τ := cutTime s e.regime.helperEta
    have hτ : (τ : ℝ≥0∞) < X.path.1 := (ENNReal.coe_lt_coe.2 hlt).trans hlive
    have key : ∀ t < τ, S07.sidePath X.path (continuumSide b) 0 - (e.regime.v : ℝ)/s/5 ≤ S07.sidePath X.path (continuumSide b) t := by
      intro t ht
      obtain ⟨u, h3, h4⟩ := F.state_before ht ((ENNReal.coe_lt_coe.2 ht).trans hτ) (F.cut_ratio hρ h0)
      have h5 := (F.side_zero b).sub (F.unit_ratio.const_mul ((e.regime.v : ℝ)/5))
      rw [show (e.regime.v : ℝ)/s/5 = (e.regime.v : ℝ)/5 * (1/s) by ring]
      refine le_of_tendsto_of_tendsto h5 (h4 b) ?_
      filter_upwards [h3, hN] with n g1 g2
      rw [len_zero n b (u n), ← mul_div_assoc, sub_eq_add_neg, ← neg_div]
      have := (abs_lt.1 (g2.osc _ g1 (idx b))).1
      have := div_le_div_of_nonneg_right this.le (F.pos n).le
      linarith
    have hleft : ∀ t ≤ τ, S07.sidePath X.path (continuumSide b) 0 - (e.regime.v : ℝ)/s/5 ≤ S07.sideLeft X.path (continuumSide b) t := by
      intro t ht
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h3 | h3
      · rw [← h3, P142.sideLeft_zero]; linarith [div_pos (div_pos v0 hs) (by norm_num : (0:ℝ) < 5)]
      · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h3⟩
        refine ge_of_tendsto (P183.tendsto_sideLeft X.path (continuumSide b) t) ?_
        filter_upwards [self_mem_nhdsWithin] with q hq using key q (lt_of_lt_of_le hq ht)
    have hright : ∀ t ≤ τ, S07.sidePath X.path (continuumSide b) 0 - (e.regime.v : ℝ)/s/5 ≤ S07.sidePath X.path (continuumSide b) t := by
      intro t ht
      rcases ht.lt_or_eq with h3 | rfl
      · exact key t h3
      · have h4 := hleft τ le_rfl
        have h5 : S07.sideJump X.path (continuumSide b) τ = 0 := by
          by_contra h6
          exact hQ _ h0 (continuumSide b) ⟨Real.toNNReal_pos.2 (div_pos (by exact_mod_cast h0) hs), hτ, h6⟩
        unfold S07.sideJump at h5; linarith
    have h3 : r < S07.contourEnd X.path (continuumSide b) :=
      h2.trans_lt ((P183.before_le_after _ _ _).trans_lt (P183.after_lt_end hv.2.1 _ hτ))
    obtain ⟨t, h4, h5, h6⟩ := P489.exists_time hv h1 h3
    have h7 : t ≤ τ := by
      by_contra hcon
      have := P183.after_lt_before X.path (continuumSide b) (not_le.1 hcon)
      have := P183.before_le_after X.path (continuumSide b) τ
      linarith
    obtain ⟨q, hq, rfl⟩ := P142.exists_ratio h5 h6
    rw [P228.height_param hv h4 hq]
    nlinarith [hleft t h7, hright t h7, hq.1, hq.2]
  · intro a
    obtain ⟨b, rfl⟩ := P490.side_surj a
    set τ := cutTime s e.regime.helperOuter
    have hi : ∀ n, ∃ i, Nums e (ρ n) (unitPerimeter (ρ n)) (G n).trace (o n) →
        i ≤ helperOuterCut e (ρ n) ∧ ((G n).trace.path i (idx b) : ℝ) < -9*(e.regime.D : ℝ)*unitPerimeter (ρ n) := fun n => by
      by_cases hn : Nums e (ρ n) (unitPerimeter (ρ n)) (G n).trace (o n)
      · obtain ⟨i, hi⟩ := hn.dip (idx b); exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h => absurd h hn⟩
    choose i hi using hi
    have hcut := F.cut_ratio hρ h02
    rcases F.mid_or_late i with ⟨t, p, hm⟩ | hL
    swap
    · exfalso
      obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlive
      have h3 : (τ : ℝ) < H := ENNReal.coe_lt_coe.1 h1
      obtain ⟨n, h4, h5, h6⟩ := ((hcut.eventually (gt_mem_nhds h3)).and ((hL H h2).and hN)).exists
      have h7 := P165.time_pos (F.one n)
      rw [div_lt_iff₀ h7] at h4
      have h8 : (i n : ℝ) ≤ helperOuterCut e (ρ n) := by exact_mod_cast (hi n h6).1
      unfold helperOuterCut at h8
      linarith
    have ht : t ≤ τ := by
      refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (F.mid_time hm) hcut ?_)
      filter_upwards [hN] with n h6
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hi n h6).1) (P165.time_pos (F.one n)).le
    refine ⟨stateCoordinate X.path (continuumSide b) t p, (P183.coordinate_mem F.label _ p hm.1).1, ?_, ?_⟩
    · have h1 : stateCoordinate X.path (continuumSide b) t p ≤ S07.contourAfter X.path (continuumSide b) t := by
        unfold stateCoordinate; split_ifs
        · exact le_rfl
        · exact P183.before_le_after _ _ _
      rcases ht.lt_or_eq with h2 | h2
      · exact h1.trans (P183.after_lt_before _ _ h2).le
      · rw [h2] at h1; rw [h2]; exact h1.trans (hquiet _ h02 _).le
    · rw [show S07.contourHeight X.path (continuumSide b) (stateCoordinate X.path (continuumSide b) t p) = _ from
        P183.height_state F.label _ p hm.1 (mid_pos hm)]
      have h5 := (F.side_zero b).sub (F.unit_ratio.const_mul (9*(e.regime.D : ℝ)))
      rw [show 9*((e.regime.D : ℝ)/s) = 9*(e.regime.D : ℝ) * (1/s) by ring]
      refine le_of_tendsto_of_tendsto (F.mid_side hm b) h5 ?_
      filter_upwards [hN] with n g2
      rw [len_zero n b (i n), ← mul_div_assoc, sub_eq_add_neg, ← neg_div]
      have := div_le_div_of_nonneg_right (hi n g2).2.le (F.pos n).le
      rw [show -9*(e.regime.D : ℝ)*unitPerimeter (ρ n) = -(9*(e.regime.D : ℝ)*unitPerimeter (ρ n)) by ring] at this
      linarith

end Flow
end CriticalFK.P2013
