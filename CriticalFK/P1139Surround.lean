import CriticalFK.P1139Good
import CriticalFK.P1023Couplings
import CriticalFK.P1139Bdry

/-! P1139: almost surely every ball lies in the bounded side of a wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1139
open S10 P202 P209 P38 P203

/-- The walls with the closed ball of radius `r` on their bounded side. -/
def around (r : ℝ) : Set Wall :=
  {W | ∃ t, Metric.closedBall (0 : ℂ) r ⊆ points (sw t W) ∧ pole ∉ W.side t}

theorem measurableSet_around (r : ℝ) : MeasurableSet (around r) := by
  have e : around r = ⋃ t : Side, {W : Wall | Metric.closedBall (0 : ℂ) r ⊆ points (sw t W)} ∩
      {W | pole ∈ W.side t}ᶜ := by
    ext W; simp [around]
  rw [e]
  have h (t : Side) := (measurableSet_sub_sw t (isCompact_closedBall (0 : ℂ) r)).inter
    (measurableSet_pole_side t).compl
  have e2 : (⋃ t : Side, {W : Wall | Metric.closedBall (0 : ℂ) r ⊆ points (sw t W)} ∩ {W | pole ∈ W.side t}ᶜ) =
      ({W : Wall | Metric.closedBall (0 : ℂ) r ⊆ points (sw .left W)} ∩ {W | pole ∈ W.side .left}ᶜ) ∪
      ({W : Wall | Metric.closedBall (0 : ℂ) r ⊆ points (sw .right W)} ∩ {W | pole ∈ W.side .right}ᶜ) := by
    ext W
    simp only [mem_iUnion, mem_union]
    exact ⟨fun ⟨t, ht⟩ => by cases t; exacts [Or.inl ht, Or.inr ht],
      fun h => h.elim (fun h => ⟨.left, h⟩) fun h => ⟨.right, h⟩⟩
  rw [e2]
  exact (h .left).union (h .right)

theorem wallCounting_zero {S : WallSystem} {A : Set Wall} (h : ∀ W, Occurs S W → W ∉ A) :
    wallCounting S A = 0 := by
  have := P206.wall_standardBorel
  rw [wallCounting_eq_sum, Measure.sum_apply_eq_zero]
  rintro ⟨n, hn⟩
  have h1 : Occurs S (selectedWall S n) := by
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hn
    refine ⟨n, ?_⟩
    rw [hW]; simp [selectedWall, hW]
  rw [Measure.dirac_apply, indicator_of_notMem (h _ h1)]

/-- The walls inside the ball which surround a smaller one are read from the local counting. -/
theorem local_around {n : ℕ} {r : ℝ} {S : WallSystem} :
    localWallCounting (S43.disk ((n : ℝ) + 1)) S (around r) = 0 ↔ ∀ W ∈ locW n S, W ∉ around r := by
  rw [localWallCounting, Measure.restrict_apply (measurableSet_around r)]
  constructor
  · intro h W hW hr
    refine ((P1085.wallCounting_singleton_pos S W).2 hW.1).ne' (measure_mono_null ?_ h)
    exact singleton_subset_iff.2 ⟨hr, hW.2⟩
  · exact fun h => wallCounting_zero fun W hW hWA => h W ⟨hW, hWA.2⟩ hWA.1

/-- A node domain between two balls gives a surrounding wall. -/
theorem around_of_annular {p : Bool} {U : Window} {c : ℝ} {k : Fld U} (G : Good p U c k) {n : ℕ} {r : ℝ}
    (h : AnnularCell U c k 0 r ((n : ℝ) + 1)) :
    ∃ W ∈ locW (n + 1) (signedDiskSystem U c k), W ∈ around r := by
  obtain ⟨s, hs, ha, h1, h2⟩ := h
  have hW := Good.occ hs ha
  obtain ⟨t, ht⟩ := G.exists_inner hW
  refine ⟨_, ⟨hW, ?_⟩, t, ?_, ht⟩
  · rw [G.trace hs ha, P38.frontier_onSphere_of_bounded (Metric.isBounded_ball.subset h2)]
    refine image_mono ?_
    refine frontier_subset_closure.trans ((closure_mono h2).trans (Metric.closure_ball_subset_closedBall.trans ?_))
    refine Metric.closedBall_subset_ball ?_
    push_cast; linarith
  · rw [sw_eq (valid_of G.valid hW), G.window_eq hs ha ht]; exact h1

theorem surrounded (hF : S43.U6_1a) (hs : P801.StableDiskCouplings) {p : Bool} {Q : Measure WallSample}
    (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ x ∂Q, ∃ W, Occurs x.2 W ∧ W ∈ around r := by
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨n, N, -, -, hN⟩ := P1023.integer_annular_bound hF hs p r ε hr (by exact_mod_cast hε)
  let B : Set (Measure Wall) := {μ | μ (around r) = 0}
  have hB : MeasurableSet B := (Measure.measurable_coe (measurableSet_around r)) (measurableSet_singleton 0)
  have h1 : Q {x | localWallCounting (S43.disk (((n + 1 : ℕ) : ℝ) + 1)) x.2 ∈ B} ≤ ENNReal.ofReal ε := by
    refine transfer_bound hF hg hl (n + 1) hB ?_
    filter_upwards [eventually_ge_atTop N] with R hR
    have he (e : Bool) : ((gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
        (signedDiskSample (fieldBall R) (diskBoundary p e)))
          {x | localWallCounting (S43.disk (((n + 1 : ℕ) : ℝ) + 1)) x.2 ∈ B} ≤ ENNReal.ofReal ε := by
      rw [(signedDiskSample_embedding hF (fieldBall_boundedDisk R).2 _).map_apply]
      refine (measure_mono_ae ?_).trans (hN R hR e)
      filter_upwards [ae_good hF (fieldBall_boundedDisk R) p e] with k G hk hA
      obtain ⟨W, hW, hWr⟩ := around_of_annular G hA
      exact local_around.1 hk W hW hWr
    rw [mixedDiskSamples, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (add_le_add (mul_le_mul_right (he false) _) (mul_le_mul_right (he true) _)).trans ?_
    rw [← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
  have h2 : ENNReal.ofReal (ε : ℝ) = ε := ENNReal.ofReal_coe_nnreal
  rw [zero_add, ← h2]
  refine (measure_mono fun x hx => ?_).trans h1
  exact local_around.2 fun W hW hWr => hx ⟨W, hW.1, hWr⟩

end CriticalFK.P1139
