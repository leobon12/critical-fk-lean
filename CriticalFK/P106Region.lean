import CriticalFK.P106Time

/-! P106: the cut region of a rational probe and its chart depend measurably on the branch. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)

theorem En_im (g : Geometry) (s : ℝ≥0) : 0 ≤ (En g s).im := by
  by_cases h : Ok g
  · rw [En_eq h]; exact h.1.2 s
  · rw [En, ite_eq_right h]; simp

/-- The trace in the disk. -/
def PT (g : Geometry) (s : ℝ≥0) : ℂ := S04.cayley (En g s)
theorem PT_eq {g : Geometry} (hg : Gen g) (s : ℝ≥0) : parentTrace d0 g s = PT g s := by
  unfold PT d0; rw [En_eq hg.ok]; exact trace_half 0 hg.tame s
theorem PT_cont (g : Geometry) : Continuous (PT g) := by
  have h : Continuous fun s : ℝ≥0 => (En g s - Complex.I) / (En g s + Complex.I) :=
    ((En_cont g).sub continuous_const).div ((En_cont g).add continuous_const)
      fun s => QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (En_im g s)
  exact h
theorem cayley_meas : Measurable S04.cayley := by unfold S04.cayley; fun_prop
theorem PT_meas {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {S : Ω → ℝ≥0}
    (hG : Measurable G) (hS : Measurable S) : Measurable fun ω => PT (G ω) (S ω) :=
  cayley_meas.comp (En_meas' hG hS)

/-- The complement of the trace in the disk. -/
def CW (g : Geometry) (s : ℝ≥0) : Set ℂ := IGBlueprint.D \ PT g '' Icc 0 s

theorem CW_eq {g : Geometry} (hg : Gen g) (s : ℝ≥0) : complementAt d0 g s = CW g s := by
  unfold complementAt CW
  rw [funext (PT_eq hg)]

theorem CW_open (g : Geometry) (s : ℝ≥0) : IsOpen (CW g s) :=
  Metric.isOpen_ball.sdiff (isCompact_Icc.image (PT_cont g)).isClosed

theorem CW_meas {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {S : Ω → ℝ≥0}
    (hG : Measurable G) (hS : Measurable S) : Measurable fun ω => win (CW (G ω) (S ω)) := by
  have h1 : Measurable fun ω => win ((fun u : ℝ≥0 => PT (G ω) (u * S ω)) '' Icc 0 1)ᶜ :=
    MoT.S05M2.measurable_off_image isCompact_Icc
      (fun ω => ((PT_cont _).comp (continuous_id.mul continuous_const)).continuousOn)
      (fun t _ => PT_meas hG (measurable_const.mul hS))
  have h2 := measurable_inter (measurable_const (a := win IGBlueprint.D)) h1
  convert h2 using 2 with ω
  refine TopologicalSpace.Opens.ext ?_
  show interior (CW (G ω) (S ω)) = interior IGBlueprint.D ∩ interior _
  have e : (fun u : ℝ≥0 => PT (G ω) (u * S ω)) '' Icc 0 1 = PT (G ω) '' Icc 0 (S ω) := by
    have := congrArg (S04.cayley '' ·) (scale_image (G ω) (S ω))
    simp only [image_image] at this
    exact this
  rw [← interior_inter, e]; rfl

/-- The cut time and the cut region. -/
def ct (q : ℂ) (g : Geometry) : ℝ≥0 := (BT q g).toNNReal
theorem ct_meas (q : ℂ) : Measurable (ct q) := (BT_meas q).ennreal_toNNReal
def BW (q : ℂ) (g : Geometry) : Window := MoT.S05M2.cpt (win (CW g (ct q g))) q
theorem BW_meas (q : ℂ) : Measurable (BW q) :=
  MoT.S05M2.measurable_cpt.comp ((CW_meas measurable_id (ct_meas q)).prodMk measurable_const)

theorem BW_eq {g : Geometry} (hg : Gen g) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    points (BW q g) = bornRegion d0 g q := by
  unfold bornRegion
  rw [BT_eq hg hq, CW_eq hg]
  show connectedComponentIn (points (win (CW g (ct q g)))) q = _
  rw [show points (win (CW g (ct q g))) = CW g (ct q g) from (CW_open g _).interior_eq]
  rfl

/-- The probe gives a cut. -/
def Vd (n : ℕ) (g : Geometry) : Prop :=
  rationalPoint n ∈ IGBlueprint.D ∧ BT (rationalPoint n) g < ⊤ ∧
    rationalPoint n ∈ points (BW (rationalPoint n) g) ∧
    (∀ m < n, rationalPoint m ∉ points (BW (rationalPoint n) g)) ∧
    S04.uncayley (rationalPoint n) ∉ DW g (ct (rationalPoint n) g)

theorem Vd_meas (n : ℕ) : MeasurableSet {g | Vd n g} := by
  have h (m : ℕ) : MeasurableSet {g : Geometry | rationalPoint m ∈ points (BW (rationalPoint n) g)} :=
    ((BW_meas (rationalPoint n)).prodMk measurable_const) MoT.S05M2.meas_mem
  refine (MeasurableSet.const _).inter (((BT_meas _) measurableSet_Iio).inter ((h n).inter
    (MeasurableSet.inter ?_ ?_)))
  · have : {g : Geometry | ∀ m < n, rationalPoint m ∉ points (BW (rationalPoint n) g)} =
        ⋂ m, ⋂ _ : m < n, {g | rationalPoint m ∈ points (BW (rationalPoint n) g)}ᶜ := by
      ext g; simp
    show MeasurableSet {g : Geometry | ∀ m < n, rationalPoint m ∉ points (BW (rationalPoint n) g)}
    rw [this]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (h m).compl
  · exact (measurableSet_DW measurable_id (ct_meas _) measurable_const).compl

theorem probe_iff {U : Set ℂ} {n : ℕ} (h : rationalPoint n ∈ U) :
    n = firstProbe U ↔ ∀ m < n, rationalPoint m ∉ U := by
  have hx : ∃ n, rationalPoint n ∈ U := ⟨n, h⟩
  unfold firstProbe
  rw [dite_eq_left hx, eq_comm, Nat.find_eq_iff]
  exact and_iff_right h

theorem Vd_iff {g : Geometry} (hg : Gen g) (n : ℕ) :
    Vd n g ↔ (rationalPoint n ∈ IGBlueprint.D ∧ birthTime d0 g (rationalPoint n) < ⊤ ∧
      rationalPoint n ∈ bornRegion d0 g (rationalPoint n) ∧ n = firstProbe (bornRegion d0 g (rationalPoint n)) ∧
      bornRegion d0 g (rationalPoint n) ≠ targetComponent d0 g (birthTime d0 g (rationalPoint n)).toNNReal) := by
  unfold Vd
  refine and_congr_right fun hq => ?_
  rw [BW_eq hg hq, ← BT_eq hg hq]
  refine and_congr_right fun _ => and_congr_right fun hU => ?_
  rw [probe_iff hU]
  refine and_congr_right fun _ => ?_
  have hc : ct (rationalPoint n) g = (birthTime d0 g (rationalPoint n)).toNNReal := by
    unfold ct; rw [BT_eq hg hq]
  rw [hc, ← mem_target hg hq]
  refine not_congr ⟨fun h => ?_, fun h => h ▸ hU⟩
  exact P112.comp_eq ⟨_, connectedComponentIn_subset _ _ hU, rfl⟩
    (P112.target_spec ⟨by simp [d0, fieldParent, S04.boundaryCircle], by simp [d0, fieldParent, S04.boundaryCircle],
      by simp only [d0, fieldParent]; norm_num⟩ hg.tame _).1 hU h

end CriticalFK.P106
