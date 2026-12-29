import CriticalFK.P1413Curves
import CriticalFK.P373Internal
import CriticalFK.P02Exhaustion

/-! P1413: the tie event of a small disk: the shortest way around the disk is as short as the shortest way through its
middle. It is stated with countably many distances, so it is Borel, and it cannot hold for two amplitudes of the
same bump. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1413
open P02

variable {V : Window}

/-- Outside the closed ball of radius 3r. -/
def away (V : Window) (c : ℂ) (r : ℝ) : Set V := {x | (x : ℂ) ∉ Metric.closedBall c (3 * r)}

theorem isOpen_away (c : ℂ) (r : ℝ) : IsOpen (away V c r) :=
  Metric.isClosed_closedBall.isOpen_compl.preimage continuous_subtype_val

/-- The shortest way through the ball of radius r, by a countable dense set of points. -/
def through (e : ℕ → V) (c : ℂ) (r : ℝ) (p q : V) (d : Distance V) : ℝ≥0∞ :=
  ⨅ i : {i : ℕ // dist (e i : ℂ) c < r}, d (p, e i) + d (e i, q)

def Tie (e : ℕ → V) (c : ℂ) (r : ℝ) (p q : V) (d : Distance V) : Prop :=
  internalDistance d (away V c r) p q = through e c r p q d ∧ through e c r p q d < ∞

/-- The Borel version of the tie event. -/
def tieSet (e : ℕ → V) (c : ℂ) (r : ℝ) (p q : V) : Set (Distance V) :=
  {d | P373.chains (away V c r) e d p q = through e c r p q d ∧ through e c r p q d < ∞}

theorem mem_tieSet {e : ℕ → V} (he : DenseRange e) {c : ℂ} {r : ℝ} {p q : V} {d : Distance V}
    (hd : IsLocalLengthMetric d) : d ∈ tieSet e c r p q ↔ Tie e c r p q d := by
  unfold tieSet Tie
  rw [mem_ofPred_eq, P373.internal_eq_chains hd (isOpen_away c r) he]

theorem measurableSet_tieSet (e : ℕ → V) (c : ℂ) (r : ℝ) (p q : V) : MeasurableSet (tieSet e c r p q) := by
  have h1 : Measurable fun d : Distance V => P373.chains (away V c r) e d p q :=
    P373.measurable_chains _ e measurable_id measurable_const measurable_const
  have h2 : Measurable (through e c r p q) := Measurable.iInf fun i =>
    (continuous_eval_const (p, e i)).measurable.add (continuous_eval_const (e i, q)).measurable
  exact (measurableSet_eq_fun h1 h2).inter (measurableSet_lt h2 measurable_const)

theorem tie_exclusive {ξ κ : ℝ} (hξ : 0 < ξ) (hκ : 0 < κ) {g : ℂ → ℝ} (hg : Continuous g) (h0 : ∀ z, 0 ≤ g z)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (h2 : ∀ z ∈ Metric.closedBall c (2 * r), g z = κ)
    (h3 : ∀ z ∉ Metric.closedBall c (3 * r), g z = 0) (hV : Metric.closedBall c (3 * r) ⊆ (V : Set ℂ))
    {d d' : Distance V} (hd : IsLocalLengthMetric d) (h : ∀ x y, d' (x, y) = weylDistance ξ g d x y)
    {e : ℕ → V} {p q : V} (hp : (p : ℂ) ∉ Metric.closedBall c (3 * r))
    (h1 : Tie e c r p q d) (h1' : Tie e c r p q d') : False := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hd hr hV
  let η : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ξ * κ) - 1) * δ
  have hη : 0 < η := ENNReal.mul_pos
    (ENNReal.ofReal_pos.2 (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hξ hκ)))).ne' hδ.ne'
  have hp2 : 2 * r ≤ dist (p : ℂ) c := by
    have := not_le.1 (fun h => hp (Metric.mem_closedBall.2 h)); linarith
  have a1 : internalDistance d' (away V c r) p q ≤ internalDistance d (away V c r) p q :=
    iInf_mono fun w => iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun hw => by
      rw [code_eq hg hd h]; exact length_off d w fun t => h3 _ (hw t)
  have low : ∀ x y, d (x, y) ≤ d' (x, y) := fun x y => by
    rw [h]
    refine le_iInf fun w => le_iInf fun w0 => le_iInf fun w1 => ?_
    have := distance_le_curveLength_from_start d hd w 1
    rw [w0, w1] at this
    exact this.trans (length_mono hξ.le h0 d w)
  have a2 : through e c r p q d + η ≤ through e c r p q d' := by
    refine le_iInf fun i => (add_le_add (iInf_le _ i) le_rfl).trans ?_
    have h4 : d (p, e i) + η ≤ d' (p, e i) := by
      rw [h]
      refine le_iInf fun w => le_iInf fun w0 => le_iInf fun w1 => ?_
      have := distance_le_curveLength_from_start d hd w 1
      rw [w0, w1] at this
      exact (add_le_add this le_rfl).trans (length_through hξ.le h0 hr h2 hκ.le hd hgap w (by rwa [w0])
        (by rw [w1]; exact i.2.le))
    rw [add_right_comm]
    exact add_le_add h4 (low _ _)
  have h5 : through e c r p q d + η ≤ through e c r p q d := by
    refine a2.trans ?_
    rw [← h1'.1, ← h1.1]; exact a1
  exact absurd h5 (not_le.2 (ENNReal.lt_add_right h1.2.ne hη.ne'))

end CriticalFK.P1413
