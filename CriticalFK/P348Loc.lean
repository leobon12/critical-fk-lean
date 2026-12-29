import CriticalFK.P348Sel
import CriticalFK.P348HitSel
import CriticalFK.P53ConformalClass
import CriticalFK.P342Field
import MoT.S03A2E

/-! P348: circle readings, shells and successes depend on the local pair of a disk only; measurability of the selection. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

/-! ### The field modulo the period -/

theorem pull_red {W U : Window} (hne : (points U).Nonempty) {f : ℂ → ℂ} (hf : MoT.Conf f U W) (k : Fld W) :
    scalarPullback W U f (reduceField commonPeriod k) = reduceField commonPeriod (MoT.S03F1.comp U f k) := by
  have : Fact (points W).Nonempty := ⟨hne.elim fun y hy => ⟨_, hf.maps hy⟩⟩
  unfold scalarPullback ModField.inChart
  rw [Lib.N21_2Fin.rep_reduce commonPeriod_pos, Lib.N21_2Fin.canon]
  change reduceField commonPeriod (MoT.S03F1.comp U f (shift k _)) = _
  rw [P53.comp_shift hf, Lib.N28_4Fin.reduce_shift_int]

theorem pull_local {W U : Window} (hne : (points U).Nonempty) {f : ℂ → ℂ} (hf : MoT.Conf f U W) (J : AuxiliaryField) :
    scalarPullback ⊤ U f (localField ⊤ J) = scalarPullback W U f (localField W J) := by
  have hf' : MoT.Conf f U ⊤ := ⟨hf.diff, hf.inj, fun _ _ => trivial⟩
  change scalarPullback ⊤ U f (reduceField commonPeriod (restrictField ⊤ J.rep)) =
    scalarPullback W U f (reduceField commonPeriod (restrictField W J.rep))
  rw [pull_red hne hf', pull_red hne hf, comp_rest hf' le_top, comp_rest hf le_top]

/-! ### Readings of a local pair -/

/-- The local pair of the shell of a code, read from the pair of a window W. -/
def locW {W : Window} (U : Window) (g : ShellGeometry) (p : LocalPair W) (c : GridCode) : LocalPair U :=
  (shift (MoT.S03F1.comp U (aff (gridShell g c).center (gridShell g c).radius) p.1)
      (2 * Real.log (gridShell g c).radius + labelHeight g.displacement (gridShell g c).label),
    scalarPullback W U (aff (gridShell g c).center (gridShell g c).radius) p.2)

def sucW {W U : Window} {V : Type*} (t : ShellTests U V) (g : ShellGeometry) (p : LocalPair W × (GridCode → ℕ → ℝ)) (c : GridCode) : Prop :=
  ∀ j < t.catalogue.count (locW U g p.1 c), t.draw (gridShell g c).label j (locW U g p.1 c) (p.2 c j) ∈ t.event (gridShell g c).label

def qW {W : Window} (p : LocalPair W × (GridCode → ℕ → ℝ)) (z : ℂ) (r : ℝ) : ℝ := quantumCircle p.1.1 z r

/-- The codes whose shell and circle lie in W. -/
structure In (U W : Window) (g : ShellGeometry) (c : GridCode) : Prop where
  conf : MoT.Conf (aff (gridShell g c).center (gridShell g c).radius) U W
  circ : 0 < g.outerCircle * (gridShell g c).radius ∧
    Metric.closedBall (gridShell g c).center (2 * (g.outerCircle * (gridShell g c).radius)) ⊆ points W

theorem in_disk {U : Window} {g : ShellGeometry} (hg : g.Valid) (hM : 2 ≤ g.base) (hU : points U = {z : ℂ | g.inner < ‖z‖ ∧ ‖z‖ < g.outer}) {Rw : ℝ}
    {c : GridCode} (h : ‖(gridShell g c).center‖ + 2 * (g.outerCircle * (gridShell g c).radius) < Rw) : In U (Dk Rw) g c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
  have hr : 0 < (gridShell g c).radius := by
    have : (0 : ℝ) < g.base := by exact_mod_cast (by omega : 0 < g.base)
    change 0 < (g.base : ℝ) ^ _
    positivity
  have hRo : 0 < g.outerCircle := by linarith
  have hRr := mul_pos hRo hr
  refine ⟨⟨(diff_aff _ _).differentiableOn, (inj_aff hr).injOn, fun y hy => mem_Dk.2 ?_⟩, mul_pos hRo hr, fun y hy => mem_Dk.2 ?_⟩
  · have hy' : y ∈ points U := hy
    rw [hU] at hy'
    have h9 := dist_aff_center (z := (gridShell g c).center) hr y
    rw [dist_eq_norm] at h9
    have h10 : ‖aff (gridShell g c).center (gridShell g c).radius y‖ ≤
        ‖aff (gridShell g c).center (gridShell g c).radius y - (gridShell g c).center‖ + ‖(gridShell g c).center‖ := by
      simpa using norm_add_le (aff (gridShell g c).center (gridShell g c).radius y - (gridShell g c).center) (gridShell g c).center
    have h11 : (gridShell g c).radius * ‖y‖ ≤ g.outerCircle * (gridShell g c).radius := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith [hy'.2]) hr.le
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h10 : ‖y‖ ≤ ‖y - (gridShell g c).center‖ + ‖(gridShell g c).center‖ := by simpa using norm_add_le (y - (gridShell g c).center) (gridShell g c).center
    linarith

/-! ### The gauge sample -/

theorem qW_gauge {W U : Window} {g : ShellGeometry} {c : GridCode} (h : In U W g c) (ω : ShellSample) :
    qW (gaugePair W ω.1, ω.2) (gridShell g c).center (g.outerCircle * (gridShell g c).radius) =
      quantumCircle (gaugeField ω.1) (gridShell g c).center (g.outerCircle * (gridShell g c).radius) :=
  MoT.S03A2.qc_window le_top (gaugeField ω.1) h.circ.1 h.circ.2

theorem sucW_gauge {W U : Window} (hne : (points U).Nonempty) {V : Type*} (t : ShellTests U V) {g : ShellGeometry} {c : GridCode} (h : In U W g c) (ω : ShellSample) :
    sucW t g (gaugePair W ω.1, ω.2) c ↔ t.success g ω c := by
  have e : locW U g (gaugePair W ω.1) c = zoomPair U (gridShell g c).center (gridShell g c).radius
      (labelHeight g.displacement (gridShell g c).label) (gaugeField ω.1) ω.1.2 := by
    refine Prod.ext ?_ ?_
    · change shift (MoT.S03F1.comp U _ (restrictField W (gaugeField ω.1))) _ = shift (MoT.S03F1.comp U _ (gaugeField ω.1)) _
      rw [comp_rest h.conf le_top]; rfl
    · exact (pull_local hne h.conf ω.1.2).symm
  unfold sucW ShellTests.success
  simp only [e]

/-! ### The big disk -/

theorem qW_disk {U : Window} {Rw Rb : ℝ} (hR : Rw ≤ Rb) {g : ShellGeometry} {c : GridCode} (h : In U (Dk Rw) g c) (s : Om Rb) :
    qW (readPair (Dk Rw) s.1, s.2) (gridShell g c).center (g.outerCircle * (gridShell g c).radius) =
      qO s (gridShell g c).center (g.outerCircle * (gridShell g c).radius) :=
  MoT.S03A2.qc_window (V := Dk Rw) (Metric.ball_subset_ball hR) s.1.1 h.circ.1 h.circ.2

theorem sucW_disk {U : Window} (hne : (points U).Nonempty) {Rw Rb : ℝ} (hR : Rw ≤ Rb) {V : Type*} (t : ShellTests U V) {g : ShellGeometry} {c : GridCode}
    (h : In U (Dk Rw) g c) (s : Om Rb) : sucW t g (readPair (Dk Rw) s.1, s.2) c ↔ sucO t g s c := by
  have hWb : Dk Rw ≤ Dk Rb := Metric.ball_subset_ball hR
  have e : locW U g (readPair (Dk Rw) s.1) c = locO U g s c := by
    refine Prod.ext ?_ ?_
    · change shift (MoT.S03F1.comp U _ (restrictField (Dk Rw) s.1.1)) _ = shift (MoT.S03F1.comp U _ s.1.1) _
      rw [comp_rest h.conf hWb]
    · change scalarPullback (Dk Rw) U _ (reduceField commonPeriod (restrictField (Dk Rw) s.1.2)) = reduceField commonPeriod _
      rw [pull_red hne h.conf, comp_rest h.conf hWb]
  unfold sucW sucO
  simp only [e]

/-! ### Measurability -/

theorem measurable_pull {W U : Window} (hne : (points U).Nonempty) {f : ℂ → ℂ} (hf : MoT.Conf f U W) : Measurable (scalarPullback W U f) := by
  have h : Measurable fun k : Fld W => scalarPullback W U f (reduceField commonPeriod k) := by
    simp only [pull_red hne hf]
    exact (Lib.N21_2Fin.measurable_reduce _).comp (MoT.S03F1.measurable_comp hf)
  exact fun s hs => h hs

theorem measurable_locW {W U : Window} (hne : (points U).Nonempty) {g : ShellGeometry} {c : GridCode} (h : In U W g c) : Measurable fun p : LocalPair W => locW U g p c :=
  ((Lib.N25_2.measurable_shiftMap.comp (((MoT.S03F1.measurable_comp h.conf).comp measurable_fst).prodMk measurable_const))).prodMk
    ((measurable_pull hne h.conf).comp measurable_snd)

theorem measurable_sucW {W U : Window} (hne : (points U).Nonempty) {V : Type*} [MeasurableSpace V] {t : ShellTests U V} (ht : t.Borel) {g : ShellGeometry} {c : GridCode}
    (h : In U W g c) : MeasurableSet {p : LocalPair W × (GridCode → ℕ → ℝ) | sucW t g p c} := by
  have m1 : Measurable fun p : LocalPair W × (GridCode → ℕ → ℝ) => (locW U g p.1 c, p.2 c) :=
    ((measurable_locW hne h).comp measurable_fst).prodMk ((measurable_pi_apply c).comp measurable_snd)
  have e : {p : LocalPair W × (GridCode → ℕ → ℝ) | sucW t g p c} =
      ((fun p : LocalPair W × (GridCode → ℕ → ℝ) => (locW U g p.1 c, p.2 c)) ⁻¹' failSet t (gridShell g c).label)ᶜ := by
    ext p
    simp only [sucW, failSet, mem_setOf_eq, mem_compl_iff, mem_preimage, not_exists, not_and, not_not]
  rw [e]
  exact (m1 (measurable_failSet ht _)).compl

theorem measurable_alignedW {W : Window} {g : ShellGeometry} {H : ℝ} (c : GridCode) :
    MeasurableSet {p : LocalPair W × (GridCode → ℕ → ℝ) | Aligned g (qW p) H (gridShell g c)} := by
  have m1 : Measurable fun p : LocalPair W × (GridCode → ℕ → ℝ) => qW p (gridShell g c).center (g.outerCircle * (gridShell g c).radius) :=
    (P40.measurable_circle _ _ _).comp (measurable_fst.comp measurable_fst)
  unfold Aligned
  refine (MeasurableSet.const _).inter ?_
  exact measurableSet_le ((m1.add_const _).add_const _).abs measurable_const

/-- **The selection is measurable.** -/
theorem measurable_sel {W U : Window} (hne : (points U).Nonempty) {V : Type*} [MeasurableSpace V] {t : ShellTests U V} (ht : t.Borel) {g : ShellGeometry} {k0 L : ℕ} {H : ℝ}
    {F : Finset GridCode} (hF : ∀ c ∈ F, In U W g c) :
    Measurable fun p : LocalPair W × (GridCode → ℕ → ℝ) => sel g k0 L H F (qW p) (sucW t g p) := by
  refine measurable_finset_iff.2 fun c => ?_
  refine measurableSet_setOf.1 ?_
  by_cases hc : c ∈ F
  · have e : {p : LocalPair W × (GridCode → ℕ → ℝ) | c ∈ sel g k0 L H F (qW p) (sucW t g p)} =
        {p | Aligned g (qW p) H (gridShell g c)} ∩ ({p | sucW t g p c} ∩ ⋂ c' ∈ F, {p | (gridShell g c').label = (gridShell g c).label →
          c'.1 + k0 * L < c.1 → Aligned g (qW p) H (gridShell g c') → ¬ (enlargedDisk g (gridShell g c') ∩ enlargedDisk g (gridShell g c)).Nonempty}) := by
      ext p; simp [sel, hc]
    rw [e]
    refine (measurable_alignedW c).inter ((measurable_sucW hne ht (hF c hc)).inter (Finset.measurableSet_biInter _ fun c' _ => ?_))
    simp only [imp_iff_not_or, setOf_or]
    refine (MeasurableSet.const _).union ((MeasurableSet.const _).union ((measurable_alignedW c').compl.union (MeasurableSet.const _)))
  · have e : {p : LocalPair W × (GridCode → ℕ → ℝ) | c ∈ sel g k0 L H F (qW p) (sucW t g p)} = ∅ := by
      ext p; simp [sel, hc]
    rw [e]; exact MeasurableSet.empty

end CriticalFK.P348
