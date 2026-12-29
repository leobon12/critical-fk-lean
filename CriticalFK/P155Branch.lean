import CriticalFK.P155Rule
import CriticalFK.P155Post
import CriticalFK.P155Right
import CriticalFK.P155Tree
import CriticalFK.P166Label

/-! P155, part 21: the charts of the cut disks and of the remaining disks do not see the field inside a compact part of
their images. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S07 CriticalFK.P100

variable {K : Set ℂ} {ds ds' : DiskState} {x y : ℂ} {d : MarkedD} {g : Geometry} {n : ℕ}

theorem conf_or (U : Set ℂ) (hU : U ⊆ IGBlueprint.D) : Conf (componentChart U) dWin dWin ∨ ∃ a ∈ points dWin, EqOn (componentChart U) (fun _ => a) (points dWin) := by
  rcases chart_cases U with h | h
  · exact Or.inl (P104.comp_conf h hU)
  · exact Or.inr ⟨0, zero_mem, fun z _ => by rw [h]⟩

theorem target_ball (d : MarkedD) (g : Geometry) (s : ℝ≥0) : targetComponent d g s ⊆ IGBlueprint.D := by
  rcases P103.target_cases d g s with ⟨⟨z, hz, hV⟩, -⟩ | h
  · rw [hV]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  · rw [h]; exact empty_subset _

theorem chC_some {c : PinchDisk S05.D} (h : rawCut 2 d g n = some c) : chC n (cutReadout 2 (d, g)) = c.chart := by
  funext z
  show Option.elim ((rawCut 2 d g n).map (pinchChild 2 d g)) 0 _ = _
  rw [h]; rfl
theorem chC_none (h : rawCut 2 d g n = none) : chC n (cutReadout 2 (d, g)) = fun _ => 0 := by
  funext z
  show Option.elim ((rawCut 2 d g n).map (pinchChild 2 d g)) 0 _ = _
  rw [h]; rfl
theorem chT_some {c : PinchDisk S05.D} (h : rawCut 2 d g n = some c) : chT n (cutReadout 2 (d, g)) = (quantumClock 2 d g c.time).toNNReal := by
  show Option.elim ((rawCut 2 d g n).map (pinchChild 2 d g)) 0 _ = _
  rw [h]; rfl
theorem chT_none (h : rawCut 2 d g n = none) : chT n (cutReadout 2 (d, g)) = 0 := by
  show Option.elim ((rawCut 2 d g n).map (pinchChild 2 d g)) 0 _ = _
  rw [h]; rfl
theorem poC_lt {t : ℝ≥0} (h : (t : ℝ≥0∞) < duration 2 d g) : poC t (cutReadout 2 (d, g)) = componentChart (targetComponent d g (completeAt 2 d g t)) := by
  classical
  funext z
  show Option.elim (if (t : ℝ≥0∞) < duration 2 d g then some (stateAt 2 d g (completeAt 2 d g t)) else none) 0 _ = _
  rw [ite_eq_left h]; rfl
theorem poC_ge {t : ℝ≥0} (h : ¬ (t : ℝ≥0∞) < duration 2 d g) : poC t (cutReadout 2 (d, g)) = fun _ => 0 := by
  classical
  funext z
  show Option.elim (if (t : ℝ≥0∞) < duration 2 d g then some (stateAt 2 d g (completeAt 2 d g t)) else none) 0 _ = _
  rw [ite_eq_right h]; rfl

theorem const_zero {f : ℂ → ℂ} (h : f = fun _ => 0) : Conf f dWin dWin ∨ ∃ a ∈ points dWin, EqOn f (fun _ => a) (points dWin) :=
  Or.inr ⟨0, zero_mem, fun z _ => by rw [h]⟩

theorem chC_or : Conf (chC n (cutReadout 2 (d, g))) dWin dWin ∨ ∃ a ∈ points dWin, EqOn (chC n (cutReadout 2 (d, g))) (fun _ => a) (points dWin) := by
  cases h : rawCut 2 d g n with
  | none => exact const_zero (chC_none h)
  | some c =>
    obtain ⟨-, rfl⟩ := raw_time h
    rw [chC_some h]; exact conf_or _ (region_sub d g _)

theorem poC_or (t : ℝ≥0) : Conf (poC t (cutReadout 2 (d, g))) dWin dWin ∨ ∃ a ∈ points dWin, EqOn (poC t (cutReadout 2 (d, g))) (fun _ => a) (points dWin) := by
  by_cases h : (t : ℝ≥0∞) < duration 2 d g
  · rw [poC_lt h]; exact conf_or _ (target_ball d g _)
  · exact const_zero (poC_ge h)

/-- A conformal chart is onto its domain. -/
theorem image_of_conf {U : Set ℂ} (h : Conf (componentChart U) dWin dWin) : componentChart U '' points dWin = U ∧ IsComponentChart U (componentChart U) := by
  rcases chart_cases U with h1 | h1
  · exact ⟨by rw [P104.ptsD, ← P104.ball_eq]; exact h1.2.image_eq, h1⟩
  · exact (not_const h (a := 0) fun z _ => by rw [h1]).elim

theorem raw_none (h : rawCut 2 ((ds, x), y) g n = none) : rawCut 2 ((ds', x), y) g n = none := by
  cases hc : rawCut 2 ((ds', x), y) g n with
  | none => rfl
  | some c =>
    obtain ⟨h1, h2, -⟩ := raw_iff.1 hc
    rw [s_cuts ds ds'] at h1
    rw [s_region ds ds'] at h2
    have := (raw_iff (γ := 2) (d := ((ds, x), y))).2 ⟨h1, h2, rfl⟩
    rw [h] at this; exact absurd this (by simp)

/-- **Cut disks.** -/
theorem chC_swap (hK : IsCompact K) (S : SwapS K ds ds') (hc : Conf (chC n (cutReadout 2 (((ds, x), y), g))) dWin dWin)
    (hKs : K ⊆ chC n (cutReadout 2 (((ds, x), y), g)) '' points dWin) :
    chC n (cutReadout 2 (((ds', x), y), g)) = chC n (cutReadout 2 (((ds, x), y), g)) := by
  cases h : rawCut 2 ((ds, x), y) g n with
  | none => exact (not_const hc (a := 0) fun z _ => by rw [chC_none h]).elim
  | some c =>
    obtain ⟨h1, rfl⟩ := raw_time h
    rw [chC_some h] at hc hKs ⊢
    have hi := (image_of_conf (U := bornRegion ((ds, x), y) g (rationalPoint n)) hc).1
    have hK2 : K ⊆ bornRegion ((ds, x), y) g (rationalPoint n) := hKs.trans hi.subset
    have h2 := raw_swap (n := n) (g := g) (x := x) (y := y) hK S fun _ => Or.inr hK2
    rw [h] at h2
    rw [chC_some h2]; rfl

theorem post_data {t : ℝ≥0}
    (hc : Conf (poC t (cutReadout 2 (((ds, x), y), g))) dWin dWin) (hKs : K ⊆ poC t (cutReadout 2 (((ds, x), y), g)) '' points dWin) :
    (t : ℝ≥0∞) < duration 2 ((ds, x), y) g ∧ K ⊆ targetComponent ((ds, x), y) g (completeAt 2 ((ds, x), y) g t) := by
  by_cases h : (t : ℝ≥0∞) < duration 2 ((ds, x), y) g
  · rw [poC_lt h] at hc hKs
    exact ⟨h, hKs.trans (image_of_conf hc).1.subset⟩
  · exact (not_const hc (a := 0) fun z _ => by rw [poC_ge h]).elim

/-- **Remaining disks at a time.** -/
theorem poC_swap (hd : P112.Marks ((ds, x), y)) (hg : P103.Tame g) (hK : IsCompact K) (S : SwapS K ds ds') {t : ℝ≥0}
    (hc : Conf (poC t (cutReadout 2 (((ds, x), y), g))) dWin dWin) (hKs : K ⊆ poC t (cutReadout 2 (((ds, x), y), g)) '' points dWin) :
    poC t (cutReadout 2 (((ds', x), y), g)) = poC t (cutReadout 2 (((ds, x), y), g)) := by
  obtain ⟨h1, h2⟩ := post_data hc hKs
  obtain ⟨a, b, -, -⟩ := post_swap hd hg hK S h1 h2
  rw [poC_lt a, poC_lt h1, b, s_target ds ds']

/-- The clock is positive at a cut. -/
theorem clock_pos {c : PinchDisk S05.D} (hm : MatchedJumps (cutReadout 2 (d, g))) (h : rawCut 2 d g n = some c) : 0 < quantumClock 2 d g c.time := by
  obtain ⟨a, -, hj, -⟩ := hm.1 n (pinchChild 2 d g c) (by
    show (rawCut 2 d g n).map (pinchChild 2 d g) = _
    rw [h]; rfl)
  exact Real.toNNReal_pos.1 hj.1

/-- **Remaining disks just after a cut.** -/
theorem poT_swap (hd : P112.Marks ((ds, x), y)) (hf : P100.Fair g) (hr : P230.Read ((ds, x), y) g) (hK : IsCompact K) (S : SwapS K ds ds')
    (hc : Conf (poC (chT n (cutReadout 2 (((ds, x), y), g))) (cutReadout 2 (((ds, x), y), g))) dWin dWin)
    (hKs : K ⊆ poC (chT n (cutReadout 2 (((ds, x), y), g))) (cutReadout 2 (((ds, x), y), g)) '' points dWin) :
    poC (chT n (cutReadout 2 (((ds', x), y), g))) (cutReadout 2 (((ds', x), y), g)) =
      poC (chT n (cutReadout 2 (((ds, x), y), g))) (cutReadout 2 (((ds, x), y), g)) := by
  have e : chT n (cutReadout 2 (((ds', x), y), g)) = chT n (cutReadout 2 (((ds, x), y), g)) := by
    cases h : rawCut 2 ((ds, x), y) g n with
    | none => rw [chT_none h, chT_none (raw_none h)]
    | some c =>
      obtain ⟨h1, h2⟩ := post_data hc hKs
      have hp := clock_pos hr.matched h
      have hle := raw_le_complete (hr.good hd hf).key hp (chT_some h) h1
      obtain ⟨-, -, a, b⟩ := post_swap hd hf.1 hK S h1 h2
      rw [chT_some (b n c h hle), chT_some h]
      exact congrArg Real.toNNReal (a _ hle)
  rw [e]; exact poC_swap hd hf.1 hK S hc hKs

/-! ## The sample -/

/-- The cut read from a rooted disk and a scalar field. -/
def smp (r : ℝ) (w : S05.D × Fld dWin) : CutSample := signedSample 0 (P166.mark r w.1, w.2)

theorem smp_swap {r : ℝ} {e : Fld dWin} (S : SwapS K ds ds') : ∃ y g, smp r ((ds, x), e) = (((ds, x), y), g) ∧ smp r ((ds', x), e) = (((ds', x), y), g) := by
  refine ⟨_, _, rfl, ?_⟩
  show (((ds', x), boundaryLabel ds'.2.2 x r), (signedExploration 0 x (boundaryLabel ds'.2.2 x r) e).geometry) = _
  rw [S.bdy]; rfl

end CriticalFK.P155
