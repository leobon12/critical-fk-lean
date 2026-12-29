import CriticalFK.P2234Run
import CriticalFK.P2185Plan

/-! P2234: **`P2185.Gap6`**: the slots which come with a ring stay near the points of the ring until a later bridge. Just after the birth the slot at the height g lies over the outer base with the number (length of the side) - g, up to 1 (`ring_slot`);
an entry of the side at a later state below the least length in between is the same entry just after the birth (`P1649.side_old`), and the least length converges to `lowLim` (`P1674.win_limit`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2234
open I01 S08 P598 P2067 P1645 P2114 P2137 P2185
open P1153 (path G)
open P1374 (At)
open P1644 (len sw num J mn Fine)
open P1867 (Seen RingRun)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- A step at a jump as a cut: before it (`false`) or after it (`true`). -/
theorem fit_cut {p : PrimaryData Ω} {b : S12.Address} {v : S12.PrimaryNode} {I : ℕ → ℕ} {τ : ℝ≥0} (hI : At p ω b v I τ) (h0 : G (path v) τ ≠ 0) (hl : (τ : ℝ≥0∞) < P1153.life v) :
    P1674.Fit p ω b v I (τ,false) ∧ P1674.Fit p ω b v (fun j => I j + 1) (τ,true) :=
  ⟨⟨⟨P1644.at_here h0 hI, hl, fun h => absurd h h0⟩, fun h => absurd h h0, fun _ => ⟨I, hI, .of_forall fun j => by simp⟩⟩,
    ⟨⟨P1644.at_next h0 hI, hl, fun h => absurd h h0⟩, fun _ => rfl, fun _ => ⟨I, hI, .of_forall fun j => by simp⟩⟩⟩

/-- The numbers: the outer base o belongs to the fraction c. -/
theorem frac {P N l g o S M c δ η : ℝ} (hP : 0 < P) (hM : 0 < M) (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (h1 : |N / P - M| < δ) (h2 : |l / P - S| < δ) (h3 : |g / P - (S - c * M)| < δ) (h4 : 2 / P < δ)
    (h5 : l - g ≤ o) (h6 : o ≤ l - g + 1) (h7 : 4 * δ ≤ (1 - c) * M) (h8 : 2 * δ ≤ M) (h9 : 10 * δ ≤ η * M) : l + 2 ≤ g + N ∧ |o / N - c| < η := by
  rw [abs_lt] at h1 h2 h3
  have a1 := (div_lt_iff₀ hP).1 (show l / P < S + δ by linarith)
  have a2 := (lt_div_iff₀ hP).1 (show S - δ < l / P by linarith)
  have b1 := (div_lt_iff₀ hP).1 (show g / P < S - c * M + δ by linarith)
  have b2 := (lt_div_iff₀ hP).1 (show S - c * M - δ < g / P by linarith)
  have c1 := (div_lt_iff₀ hP).1 (show N / P < M + δ by linarith)
  have c2 := (lt_div_iff₀ hP).1 (show M - δ < N / P by linarith)
  have d := (div_lt_iff₀ hP).1 h4
  have k7 := mul_le_mul_of_nonneg_right h7 hP.le
  have k8 := mul_le_mul_of_nonneg_right h8 hP.le
  have k9 := mul_le_mul_of_nonneg_right h9 hP.le
  have hδP := mul_pos hδ hP
  have hMP := mul_pos hM hP
  have hN : M * P / 2 < N := by nlinarith
  have hN0 : 0 < N := lt_trans (by positivity) hN
  have hη : 0 < η := by by_contra h; nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hM.le]
  have e1 : c * N < c * ((M + δ) * P) := mul_lt_mul_of_pos_left c1 hc0
  have e2 : c * ((M - δ) * P) < c * N := mul_lt_mul_of_pos_left c2 hc0
  have e3 : c * (δ * P) < δ * P := by nlinarith
  have e4 : η * (M * P / 2) < η * N := mul_lt_mul_of_pos_left hN hη
  refine ⟨by nlinarith, ?_⟩
  rw [show o / N - c = (o - c * N) / N by field_simp, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0, abs_lt]
  constructor <;> nlinarith

/-- **New slots of a ring**, at one good sample. -/
theorem news_of (S : P1860.Fit x ω) (S' : Seen x.primary ω) (hF : ∀ b, Fine (P1644.side (path (nd (surfaceInput x ω) b)), P1153.life (nd (surfaceInput x ω) b))) (T : Toured (surfaceInput x ω) D V) : News x ω D V := by
  intro b p n s τ L m ρ M c hp hn hm hc0 hc1 hle hlow I hI ε hε
  have H := S.sam.fine
  have Y := ready S T
  have F := P2066.facts_of S
  have hv := node_nd S Y b
  have hp' := F.node_at b
  cases hp.symm.trans hp'
  set v := nd (surfaceInput x ω) b with hvd
  obtain ⟨K, R, hK, hrun, hstep⟩ := born_run S S' T hm
  have hM := hrun.pos
  have hφ : Continuous (ringPath (surfaceInput x ω) D V (kid b m)) := by
    obtain ⟨h1, d, h2, h3, -⟩ := hm
    exact ring_cont F.tree T (.inr ⟨_, _, _, _, d, rfl, h1, h2, h3⟩)
  obtain ⟨η, hη, hclose⟩ := run_close S T hrun hφ c hε
  have h0 := (jump_of_born S Y hm.1).1
  have h0' := (jump_of_born S Y hn.1).1
  have hlρ := (alive_of hp hm).2.1
  have hlτ := (alive_of hp hn).2.1
  have hlt : ρ < τ := by
    rcases hle with h | ⟨-, h⟩
    · exact h
    · exact absurd (h rfl) (by simp)
  have tK := (P1644.at_next h0 hK).tendsto H.base hv
  have hord : ∀ᶠ j in atTop, K j + 1 < I j := P1374.lt_ev H.base tendsto_id tK (P1374.at_tendsto H.base hv hI) (NNReal.coe_lt_coe.2 hlt)
  have hmn := P1674.win_limit H.base hv (hF b) (fit_cut hK h0 hlρ).2 (fit_cut hI h0' hlτ).1 (hord.mono fun _ h => h.le) s
  have hlen := P1644.lim_after H.base hv hlρ h0 hK le_rfl tK (.of_forall fun _ => Nat.lt_succ_self _) (num s)
  rw [← P1674.side_eq] at hlen
  set S₀ := sideVal (path v) s ρ with hS₀
  set l₀ := lowLim (path v) s (ρ,true) (τ,false) with hl₀
  obtain ⟨A, hA⟩ := P1640.name_exists (P1160.present_all H.good) H.requests b
  obtain ⟨δ, hδ, d1, d2, d3, d4⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ (1 - c) * M ∧ 2 * δ ≤ M ∧ 10 * δ ≤ η * M ∧ 2 * δ ≤ l₀ - (S₀ - c * M) := by
    have g1 : 0 < (1 - c) * M := mul_pos (by linarith) hM
    have g2 : 0 < η * M := mul_pos hη hM
    have g3 : 0 < l₀ - (S₀ - c * M) := by linarith
    refine ⟨min ((1 - c) * M / 4) (min (M / 2) (min (η * M / 10) ((l₀ - (S₀ - c * M)) / 2))), by positivity, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left ((1 - c) * M / 4) (min (M / 2) (min (η * M / 10) ((l₀ - (S₀ - c * M)) / 2)))]
    · linarith [(min_le_right ((1 - c) * M / 4) (min (M / 2) (min (η * M / 10) ((l₀ - (S₀ - c * M)) / 2)))).trans (min_le_left _ _)]
    · linarith [(min_le_right ((1 - c) * M / 4) (min (M / 2) (min (η * M / 10) ((l₀ - (S₀ - c * M)) / 2)))).trans ((min_le_right _ _).trans (min_le_left _ _))]
    · linarith [(min_le_right ((1 - c) * M / 4) (min (M / 2) (min (η * M / 10) ((l₀ - (S₀ - c * M)) / 2)))).trans ((min_le_right _ _).trans (min_le_right _ _))]
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hclose, hstep, hord, hA, hmn.eventually_const_lt (show l₀ - δ < l₀ by linarith), Metric.tendsto_nhds.1 hlen δ hδ, Metric.tendsto_nhds.1 hrun.outer δ hδ,
    H.base.scale.eventually_gt_atTop (2 / δ), H.base.scale.eventually_gt_atTop 0] with j k1 ⟨z, e, runs, a1, a2, a3, a4, a5⟩ k2 k3 k4 k5 k6 k7 hP w hw g u hu hg
  rw [Real.dist_eq] at k5 k6
  have m1 : mosaicState (x.primary.finite j ω) A (K j) = some z := (mos_eq k3 _).trans a1
  have m2 : (mosaicTrace (x.primary.finite j ω) A)[K j]? = some e := by rw [P1374.trace_same k3]; exact a2
  have m4 : mosaicState (x.primary.finite j ω) A (I j) = some w := (mos_eq k3 _).trans hw
  obtain ⟨C, hC⟩ := P1312.caller_of_state (Option.isSome_iff_exists.2 ⟨z, m1⟩)
  obtain ⟨-, -, -, -, -, m3⟩ := P872.step_data hC m2
  -- the slot is there since the birth
  have q0 : g < P965.low (x.primary.finite j ω) A (K j + 1) (I j) s := by
    rw [P1644.low_mn (f := fun j => K j + 1) (f' := I) hC k3 (P1374.state_length (by rw [m4]; rfl)) s]
    have h1 : (g : ℝ) / x.primary.scale j < (mn x.primary ω b (fun j => K j + 1) I (num s) j : ℝ) / x.primary.scale j := by
      have := (abs_lt.1 hg).2; linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hP).1 h1
  have q1 := (P1649.side_old hC (by have := (List.getElem?_eq_some_iff.1 m2).1; omega) k2.le m3 m4 hu).2 q0
  have q2 := (List.getElem?_eq_some_iff.1 q1).1
  rw [len_eq k3 m3] at k5
  rw [a5] at k6
  have h2P : 2 / x.primary.scale j < δ := by rw [div_lt_iff₀ hP]; rwa [div_lt_iff₀ hδ, mul_comm] at k7
  have num1 := frac (o := ((e.after.frame.sideList s).length : ℝ) - g) hP hM hc0 hc1 hδ k6 k5 hg h2P le_rfl (by linarith) d1 d2 d3
  have q3 : (e.after.frame.sideList s).length + 2 ≤ g + runs.length := by exact_mod_cast num1.1
  obtain ⟨o, o1, o2, o3⟩ := ring_slot m1 m2 a3 (by omega) q1 q3
  have o2' : (o : ℝ) + g = (e.after.frame.sideList s).length + (if s = .left then 1 else 0) := by exact_mod_cast o2
  have num2 := (frac (o := (o : ℝ)) hP hM hc0 hc1 hδ k6 k5 hg h2P (by split_ifs at o2' <;> linarith) (by split_ifs at o2' <;> linarith) d1 d2 d3).2
  refine k1 o (by rw [a5]; exact o1) (by rw [a5]; exact num2) u ?_
  rw [a4]; exact o3

/-- **`P2185.Gap6`.** -/
theorem Gap6_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2185.Gap6 := by
  intro κ Ω _ x hx he
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have hQ : P1644.FanAe P1644.NodeTyp := fun _ _ _ _ _ _ h => P1644.fan_typ h
  have h2 : ∀ᵐ ω ∂x.primary.law, ∀ A, P1644.NodeTyp (P1160.val (x.primary.limit ω) A) := by
    rcases hp with h | ⟨n, h⟩
    exacts [P1644.raw_has hQ (fun μ _ => P1644.nodeTyp_null μ) hT hF ⟨h, hm⟩, P1644.exact_has hQ (fun μ _ => P1644.nodeTyp_null μ) hT hF h]
  filter_upwards [P1860.fit_ae hT hF hx, h2] with ω ⟨S, S'⟩ a2 D V T
  exact news_of S S' (fun b => (a2 b).1) T

end CriticalFK.P2234
#print axioms CriticalFK.P2234.Gap6_of
#check (CriticalFK.P2234.Gap6_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2185.Gap6)
