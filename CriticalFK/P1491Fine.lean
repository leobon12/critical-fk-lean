import CriticalFK.P1491Use
import CriticalFK.P1491Assembly
import CriticalFK.P1492Sample
import CriticalFK.P488Children

/-! P1491, law of the disk in use, eighth part: along a converging sequence the step of the disk in use is early, its child has order `P`, and
what is left has order at least `P` (`Fine`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1491
open I01 S03 P579 P503 P578 P1498 F14 S08

theorem Fine.anti {e : PassageCase} {a a' r : ℝ} {y : TargetedSample} (H : Fine e a r y) (ha : 0 < a') (hr : 0 < r) (hP : 0 < unitPerimeter r)
    (h : a' ≤ a) : Fine e a' r y := by
  obtain ⟨h1, h2, h3, m, c, hm, hc, h4, h5⟩ := H
  have ha0 : 0 < a := ha.trans_le h
  obtain ⟨h6, h7⟩ := (mem_win ha0 hP).1 h5
  refine ⟨h1, h2, h3.trans (by gcongr), m, c, hm, hc, le_trans (by gcongr) h4, (mem_win ha hP).2 ⟨le_trans (by gcongr) h6, h7.trans (by gcongr)⟩⟩

theorem sum_step {d c : SideLengths} {g : Step} (h : lengthStep d g = some c) : (d.get g.side : ℝ) + g.increment ≤ c.perimeter := by
  have key : (d.get g.side : ℤ) + g.increment ≤ c.perimeter := by
    rcases g with ⟨_ | _, j⟩ | ⟨_ | _, runs⟩ <;> simp only [lengthStep] at h <;> split_ifs at h with h1 <;> cases h <;>
      simp [Step.side, Step.increment, SideLengths.perimeter, SideLengths.set, SideLengths.get] at h1 ⊢ <;> omega
  exact_mod_cast key

theorem jump_side {X : S48.StepData} (hg : S48.StepGeometry X) {j : ℕ} {c : S05.PinchDisk S05.D} (hc : X.piece j = some c) {a : S07.Side}
    (ha : S07.toBool a = c.side) : 0 < c.perimeter ∧ 0 < S07.sideLeft X.path a c.time + S07.sideJump X.path a c.time := by
  obtain ⟨-, -, hl, -, -, hj, hm, -⟩ := hg
  have h0 := (piece_jordan hj hc).1
  obtain ⟨n, hn⟩ : ∃ n, X.branch.exploration.offspring n = some c := by
    unfold S48.StepData.piece at hc
    split at hc
    · exact absurd hc (by simp)
    · unfold S07.jumpComponent at hc
      split_ifs at hc
      exact ⟨_, hc⟩
  obtain ⟨a', ha', ⟨h1, h2, -⟩, -⟩ := hm.1 n c hn
  have haa : a = a' := by
    rw [← ha'] at ha
    cases a <;> cases a' <;> simp [S07.toBool] at ha ⊢
  subst haa
  have hq := hl.1.2.2.2.1 c.time h2
  refine ⟨h0, ?_⟩
  have e : S07.sideLeft X.path a c.time + S07.sideJump X.path a c.time = S07.sidePath X.path a c.time := by
    unfold S07.sideJump; ring
  rw [e]
  cases a
  · exact hq.1
  · exact hq.2

theorem joinedAt_exact {red : Bool} {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D} (h : Coloured.joinedAt red D = some J) : Coloured.ExactAt red J := by
  unfold Coloured.joinedAt at h
  split_ifs at h with h1
  rw [← Option.some.inj h]
  exact h1.choose_spec

theorem fine_eventual (hL : MainLimit) (hd : Drawing) {red : Bool} {d : ℕ} {e : PassageCase} (he : e.Valid d) (hh : e.hasHelper = true) :
    Eventual red (Reg e) fun r w J h _ ε => ∀ ε' > 0, ε' ≤ ε → Fine e ε' r w.2 := by
  intro ρ hρ w J h _ hT hτ hJ hC s X view σ H
  obtain ⟨θ, hθ, hj, -⟩ := hL hd red d e he ρ hρ w J h hT hτ hJ hC s X view σ H
  obtain ⟨j, c, hc, hσ⟩ := hj hh
  suffices hs : ∃ ε > 0, ∀ᶠ m in atTop, σ j m = ((w m).2.aperture e (ρ m)).step → Fine e ε (ρ m) (w m).2 by
    obtain ⟨ε, hε, h1⟩ := hs
    refine ⟨ε, hε, hθ.tendsto_atTop.frequently (p := fun m => ∀ ε' > 0, ε' ≤ ε → Fine e ε' (ρ m) (w m).2) (Eventually.frequently ?_)⟩
    filter_upwards [hθ.tendsto_atTop.eventually h1, hθ.tendsto_atTop.eventually (hρ.eventually_gt_atTop 0),
      hθ.tendsto_atTop.eventually ((unit_tendsto hρ).eventually_gt_atTop 0)] with n g1 g2 g3 ε' hε' hle
    exact (g1 (hσ n)).anti hε' g2 g3 hle
  -- the value of the side after the jump
  obtain ⟨V, hV, hVa⟩ : ∃ V > 0, ∀ a, S07.toBool a = c.side → V ≤ S07.sideLeft X.path a c.time + S07.sideJump X.path a c.time := by
    by_cases ha : ∃ a, S07.toBool a = c.side
    · obtain ⟨a, ha⟩ := ha
      refine ⟨_, (jump_side H.geometry hc ha).2, fun a' ha' => ?_⟩
      have : a' = a := by rw [← ha] at ha'; cases a <;> cases a' <;> simp [S07.toBool] at ha' ⊢
      rw [this]
    · exact ⟨1, one_pos, fun a h => absurd ⟨a, h⟩ ha⟩
  have hcp : 0 < c.perimeter := by
    obtain ⟨-, -, -, -, -, hg, -⟩ := H.geometry
    exact (piece_jordan hg hc).1
  have hs := H.size_pos
  set q := c.perimeter with hq
  set t : ℝ := (c.time : ℝ) with ht
  have ht0 : 0 ≤ t := NNReal.coe_nonneg _
  obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε > 0, ε ≤ V * s / 4 ∧ ε ≤ q * s / 4 ∧ ε ≤ 1 / (4 * q * s) ∧ ε ≤ 1 / ((t+1) * (s+1)) :=
    ⟨min (V * s / 4) (min (q * s / 4) (min (1 / (4 * q * s)) (1 / ((t+1) * (s+1))))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ε, hε, ?_⟩
  have hη : 0 < min 1 (min (V/4) (q/2)) := by positivity
  filter_upwards [H.jump j c hc _ hη, H.target, H.size.eventually_lt_const (show s < 2 * s by linarith), H.size.eventually_const_lt (show s/2 < s by linarith),
    H.time.eventually_lt_const (lt_add_one s), H.time.eventually_const_lt hs, hρ.eventually_gt_atTop 0, (unit_tendsto hρ).eventually_gt_atTop 0]
    with m g0 g4 g5 g6 g7 g8 g9 g10 hσm
  obtain ⟨g1, ⟨a, ha, step, d', b1, b2, b3, -, b5, b6, -, b8, -⟩, g3, -⟩ := g0
  have hη1 : min 1 (min (V/4) (q/2)) ≤ 1 := min_le_left _ _
  have hη2 : min 1 (min (V/4) (q/2)) ≤ V/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : min 1 (min (V/4) (q/2)) ≤ q/2 := (min_le_right _ _).trans (min_le_right _ _)
  set y := (w m).2 with hy
  set P := unitPerimeter (ρ m) with hP
  have hper : ((drawnMain red y (J m)).trace.perimeter : ℝ) = y.main.1 := rfl
  rw [hper] at g5 g6 g7 g8 b5 b6 b8 g3
  rw [div_lt_iff₀ g10] at g5
  rw [lt_div_iff₀ g10] at g6
  rw [div_lt_iff₀ g9] at g7
  have hp0 : (0:ℝ) < y.main.1 := by have := mul_pos (half_pos hs) g10; linarith
  have hpt : 0 < F05.peelingTime (y.main.1 : ℝ) := by
    by_contra hcon
    push Not at hcon
    have := div_nonpos_of_nonpos_of_nonneg hcon g9.le
    linarith
  have hx1 : 1 ≤ y.target := g4.1
  have hx2 : y.target < y.main.1 := g4.2
  set i := σ j m with hi
  -- the steps
  obtain ⟨mv, hmv, hmv'⟩ : ∃ mv, y.trace.steps[i]? = some mv ∧ mv.1 = step := by
    have : (y.trace.steps.map Prod.fst)[i]? = some step := b1
    rw [List.getElem?_map, Option.map_eq_some_iff] at this
    exact this
  obtain ⟨last, hlast⟩ := Option.isSome_iff_exists.1 (steps_lengths _ y.main y.target y.coins hx1 hx2)
  obtain ⟨d, c', h1, h2, h3⟩ := P488.word_split (w := y.trace.steps.map Prod.fst) hlast b1
  have hdd : d' = d := by
    have h4 := P488.before_word (splitAt y.trace y.target) (y.trace.steps.map Prod.fst) (i := i) (by rw [List.length_map]; exact g1.le)
    have h5 : beforeLengths (splitAt y.trace y.target) (S48.asSequence (y.trace.steps.map Prod.fst)) i = some d' := b2
    rw [h5] at h4
    exact Option.some.inj (h4.trans h1)
  subst hdd
  have hsum := sum_step h2
  have hexact := (joinedAt_exact (hJ m))
  have hfill := (P1492.sample_walk (y := y) hexact).2.2.2.1 i mv hmv
  have hchild : (((drawnMain red y (J m)).child i).filling.1 : ℝ) = mv.2.1 := by rw [hfill]
  rw [hchild] at g3
  refine ⟨hx1, hx2, ?_, mv, c', by rw [← hσm]; exact hmv, by rw [← hσm]; exact h3, ?_, (mem_win hε g10).2 ⟨?_, ?_⟩⟩
  · -- time
    rw [← hσm]
    have h5 := (abs_lt.1 b5).2
    unfold stepTime at h5
    have h6 : ((i:ℝ) + 1) / F05.peelingTime (y.main.1 : ℝ) < t + 1 := by linarith
    rw [div_lt_iff₀ hpt] at h6
    have h7 : (i:ℝ) ≤ (t+1) * (s+1) * ρ m := by nlinarith
    refine h7.trans ?_
    rw [le_div_iff₀ hε]
    have h8 : ε * ((t+1) * (s+1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 e4
    nlinarith
  · -- what is left
    have h5 := hVa a ha
    have h6 := (abs_lt.1 b6).1
    have h7 := (abs_lt.1 b8).1
    have h8 : V / 2 ≤ ((d'.get step.side : ℝ) + step.increment) / y.main.1 := by rw [add_div]; linarith
    rw [le_div_iff₀ hp0] at h8
    calc ε * P ≤ V * s / 4 * P := by gcongr
      _ = V / 2 * (s / 2 * P) := by ring
      _ ≤ V / 2 * y.main.1 := by gcongr
      _ ≤ _ := h8.trans hsum
  · have h6 := (abs_lt.1 g3).1
    have h7 : q / 2 ≤ (mv.2.1 : ℝ) / y.main.1 := by linarith
    rw [le_div_iff₀ hp0] at h7
    calc ε * P ≤ q * s / 4 * P := by gcongr
      _ = q / 2 * (s / 2 * P) := by ring
      _ ≤ q / 2 * y.main.1 := by gcongr
      _ ≤ _ := h7
  · have h6 := (abs_lt.1 g3).2
    have h7 : (mv.2.1 : ℝ) / y.main.1 ≤ 2 * q := by linarith
    rw [div_le_iff₀ hp0] at h7
    rw [le_div_iff₀ hε]
    have h8 : ε * (4 * q * s) ≤ 1 := (le_div_iff₀ (by positivity)).1 e3
    calc (mv.2.1 : ℝ) * ε ≤ 2 * q * (2 * s * P) * ε := by gcongr; exact h7.trans (by gcongr)
      _ = ε * (4 * q * s) * P := by ring
      _ ≤ 1 * P := by gcongr
      _ = P := one_mul P

end CriticalFK.P1491
