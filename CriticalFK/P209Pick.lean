import CriticalFK.P209Low
import CriticalFK.P209SideMeas
import CriticalFK.P202Green

/-! P209: near a point of a loop, a low-variance test is chosen from a fixed sequence. The choice
depends only on the part of the loop inside a rational ball. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open LQGMetric
namespace CriticalFK.P209
open S10

def rc (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

/-- A rational ball and a rational point. -/
abbrev Frame := ((ℚ × ℚ) × ℚ) × (ℚ × ℚ)
def Frame.B (f : Frame) : Set ℂ := ball (rc f.1.1) f.1.2
def Frame.q (f : Frame) : ℂ := rc f.2
def Frame.win (f : Frame) : Window := ⟨f.B, isOpen_ball⟩

/-- The component of the ball without the loop, at the chosen point. -/
def nook (f : Frame) (a : ST3.Loop) : Window :=
  MoT.S05M2.cpt (P39.complementWindow a ⊓ f.win) f.q

abbrev Pick := ((ℚ × ℚ) × ℚ × ℚ) × List BumpData
def Pick.z (j : Pick) : ℂ := rc j.1.1
def Pick.a (j : Pick) : ℝ := j.1.2.1
def Pick.b (j : Pick) : ℝ := j.1.2.2
def Pick.φ (j : Pick) : PlaneTest := fam j.2

/-- The part of the criterion which does not see the loop. -/
def Pick.OK (n : ℕ) (j : Pick) : Prop :=
  0 < j.a ∧ j.a < j.b ∧ mass j.φ = 1 ∧ ∀ Ω : Window, ZBAdmissible Ω →
    tsupport (j.φ : ℂ → ℝ) ⊆ points Ω → (∀ r ∈ Ioo j.a j.b, ∃ w ∈ sphere j.z r, w ∉ points Ω) →
      greenCov (points Ω) j.φ j.φ ≤ (1 / 4) ^ n

def Good (n : ℕ) (f : Frame) (a : ST3.Loop) (j : Pick) : Prop :=
  j.OK n ∧ closedBall j.z j.b ⊆ f.B ∧ tsupport (j.φ : ℂ → ℝ) ⊆ points (nook f a) ∧
    ∀ r : ℚ, (r : ℝ) ∈ Ioo j.a j.b → ¬ sphere j.z r ⊆ points (P39.complementWindow a)

theorem compl_points (a : ST3.Loop) : points (P39.complementWindow a) = (P39.planeTrace a)ᶜ := rfl

theorem nook_congr {f : Frame} {a a' : ST3.Loop}
    (h : P39.planeTrace a ∩ f.B = P39.planeTrace a' ∩ f.B) : nook f a = nook f a' := by
  unfold nook
  congr 1
  ext z
  have h1 := Set.ext_iff.1 h z
  show (z ∉ P39.planeTrace a ∧ z ∈ f.B) ↔ (z ∉ P39.planeTrace a' ∧ z ∈ f.B)
  simp only [mem_inter_iff] at h1
  tauto

theorem good_congr {n : ℕ} {f : Frame} {a a' : ST3.Loop} {j : Pick}
    (h : P39.planeTrace a ∩ f.B = P39.planeTrace a' ∩ f.B) : Good n f a j ↔ Good n f a' j := by
  have key : ∀ {a a' : ST3.Loop}, P39.planeTrace a ∩ f.B = P39.planeTrace a' ∩ f.B →
      Good n f a j → Good n f a' j := by
    rintro a a' h ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, nook_congr h ▸ h3, fun r hr hs => h4 r hr fun w hw hwa => ?_⟩
    have hwB : w ∈ f.B := h2 (mem_closedBall.2 ((mem_sphere.1 hw).le.trans hr.2.le))
    exact hs hw (h ▸ ⟨hwa, hwB⟩ : w ∈ P39.planeTrace a' ∩ f.B).1
  exact ⟨key h, key h.symm⟩

theorem nook_sub (f : Frame) (a : ST3.Loop) : points (nook f a) ⊆ (P39.planeTrace a)ᶜ ∩ f.B :=
  connectedComponentIn_subset _ _

theorem nook_conn (f : Frame) (a : ST3.Loop) : IsPreconnected (points (nook f a)) :=
  isPreconnected_connectedComponentIn

/-- A good test has small variance in every domain which avoids the loop. -/
theorem good_cov {n : ℕ} {f : Frame} {a : ST3.Loop} {j : Pick} (h : Good n f a j) {Ω : Window}
    (hΩ : ZBAdmissible Ω) (hs : tsupport (j.φ : ℂ → ℝ) ⊆ points Ω)
    (hd : Disjoint (points Ω) (P39.planeTrace a)) :
    greenCov (points Ω) j.φ j.φ ≤ (1 / 4) ^ n := by
  refine h.1.2.2.2 Ω hΩ hs fun r hr => ?_
  have hT : IsClosed (P39.planeTrace a) := (isClosed_trace a).preimage hcoe.continuous
  have hK : IsCompact ((fun w => dist w j.z) '' (P39.planeTrace a ∩ closedBall j.z j.b)) :=
    ((isCompact_closedBall _ _).inter_left hT).image (continuous_id.dist continuous_const)
  have hrc : r ∈ closure ((fun w => dist w j.z) '' (P39.planeTrace a ∩ closedBall j.z j.b)) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max j.a (r - ε) < r from max_lt hr.1 (by linarith))
    have hq3 := (max_lt_iff.1 hq1)
    have h5 := h.2.2.2 q ⟨hq3.1, hq2.trans hr.2⟩
    obtain ⟨w, hw, hwa⟩ := not_subset.1 h5
    refine ⟨q, ⟨w, ⟨not_not.1 hwa, mem_closedBall.2 ((mem_sphere.1 hw).le.trans (hq2.trans hr.2).le)⟩,
      mem_sphere.1 hw⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hq3.2]
  rw [hK.isClosed.closure_eq] at hrc
  obtain ⟨w, hw, hwr⟩ := hrc
  exact ⟨w, mem_sphere.2 hwr, fun h' => hd.le_bot ⟨h', hw.1⟩⟩

theorem measurable_nook (f : Frame) : Measurable fun W : Wall => nook f W.loop := by
  have h1 : Measurable fun W : Wall => P39.complementWindow W.loop :=
    Measurable.comp (g := P39.complementWindow) P39.complement_measurable measurable_loop
  have h2 : Measurable fun W : Wall => P39.complementWindow W.loop ⊓ f.win := by
    refine MoT.S05M2.window_iff.2 fun c r _ => ?_
    by_cases hc : closedBall (MoT.S05M2.rpt c) r ⊆ f.B
    · have e : {W : Wall | closedBall (MoT.S05M2.rpt c) r ⊆ points (P39.complementWindow W.loop ⊓ f.win)} =
          {W : Wall | closedBall (MoT.S05M2.rpt c) r ⊆ points (P39.complementWindow W.loop)} := by
        ext W
        exact ⟨fun h w hw => (h hw).1, fun h w hw => ⟨h hw, hc hw⟩⟩
      rw [e]; exact h1 (MoT.S05M2.meas_sub (isCompact_closedBall (MoT.S05M2.rpt c) r))
    · have e : {W : Wall | closedBall (MoT.S05M2.rpt c) r ⊆ points (P39.complementWindow W.loop ⊓ f.win)} = ∅ :=
        eq_empty_of_forall_notMem fun W h => hc fun w hw => (h hw).2
      rw [e]; exact MeasurableSet.empty
  have h3 : Measurable fun W : Wall => (P39.complementWindow W.loop ⊓ f.win, f.q) :=
    h2.prodMk measurable_const
  exact Measurable.comp (g := fun p : Window × ℂ => MoT.S05M2.cpt p.1 p.2)
    MoT.S05M2.measurable_cpt h3

theorem measurableSet_good (n : ℕ) (f : Frame) (j : Pick) :
    MeasurableSet {W : Wall | Good n f W.loop j} := by
  have h1 : Measurable fun W : Wall => P39.complementWindow W.loop :=
    Measurable.comp (g := P39.complementWindow) P39.complement_measurable measurable_loop
  have h2 : MeasurableSet {W : Wall | tsupport (j.φ : ℂ → ℝ) ⊆ points (nook f W.loop)} :=
    (measurable_nook f) (MoT.S05M2.meas_sub j.φ.hasCompactSupport)
  have h3 : MeasurableSet {W : Wall | ∀ r : ℚ, (r : ℝ) ∈ Ioo j.a j.b →
      ¬ sphere j.z r ⊆ points (P39.complementWindow W.loop)} := by
    have e : {W : Wall | ∀ r : ℚ, (r : ℝ) ∈ Ioo j.a j.b →
        ¬ sphere j.z r ⊆ points (P39.complementWindow W.loop)} =
        ⋂ r : ℚ, ⋂ (_ : (r : ℝ) ∈ Ioo j.a j.b),
          {W : Wall | sphere j.z r ⊆ points (P39.complementWindow W.loop)}ᶜ := by
      ext W; simp only [mem_iInter]; exact Iff.rfl
    rw [e]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      MeasurableSet.compl (h1 (MoT.S05M2.meas_sub (isCompact_sphere _ _)))
  exact MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter h2 h3))

theorem exists_en : ∃ e : ℕ → Pick, Function.Surjective e := exists_surjective_nat Pick
def en : ℕ → Pick := Classical.choose exists_en
theorem en_surj : Function.Surjective en := Classical.choose_spec exists_en

/-- `i` is the index of the first good test. -/
def First (n : ℕ) (f : Frame) (a : ST3.Loop) (i : ℕ) : Prop :=
  Good n f a (en i) ∧ ∀ k < i, ¬ Good n f a (en k)

theorem first_congr {n : ℕ} {f : Frame} {a a' : ST3.Loop} {i : ℕ}
    (h : P39.planeTrace a ∩ f.B = P39.planeTrace a' ∩ f.B) : First n f a i ↔ First n f a' i := by
  unfold First; simp only [good_congr h]

theorem exists_first {n : ℕ} {f : Frame} {a : ST3.Loop} (h : ∃ j, Good n f a j) :
    ∃ i, First n f a i := by
  classical
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, rfl⟩ := en_surj j
  exact ⟨Nat.find ⟨i, hj⟩, Nat.find_spec (⟨i, hj⟩ : ∃ i, Good n f a (en i)),
    fun k hk => Nat.find_min _ hk⟩

theorem measurableSet_first (n : ℕ) (f : Frame) (i : ℕ) :
    MeasurableSet {W : Wall | First n f W.loop i} := by
  have e : {W : Wall | First n f W.loop i} = {W : Wall | Good n f W.loop (en i)} ∩
      ⋂ k : ℕ, ⋂ (_ : k < i), {W : Wall | Good n f W.loop (en k)}ᶜ := by
    ext W; simp only [mem_inter_iff, mem_iInter]; exact Iff.rfl
  rw [e]
  exact MeasurableSet.inter (measurableSet_good _ _ _) (MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => MeasurableSet.compl (measurableSet_good _ _ _))

end CriticalFK.P209
