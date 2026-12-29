import CriticalFK.P230Boundary
import CriticalFK.P100Child
import CriticalFK.P100Match
import CriticalFK.P105Disk
import CriticalFK.P99Raw

/-! P230: what a constant added to the parent field does to the cuts and to the post states:
charts, marks, birth times, sides and signs stay, all lengths get the factor `exp a`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S05

/-- Same marks, field shifted by `a`. -/
structure Shifted (a : ℝ) (d d' : MarkedD) : Prop where
  field : d'.1.1.1 = shift d.1.1.1 a
  src : d'.1.2 = d.1.2
  tgt : d'.2 = d.2

/-- The factor of all lengths. -/
def fac (a : ℝ) : ℝ≥0 := (Real.exp a).toNNReal

theorem fac_coe (a : ℝ) : (fac a : ℝ) = Real.exp a := Real.coe_toNNReal _ (Real.exp_pos a).le
theorem fac_pos (a : ℝ) : 0 < fac a := Real.toNNReal_pos.2 (Real.exp_pos a)
theorem fac_mk (a : ℝ) : (⟨Real.exp a, (Real.exp_pos a).le⟩ : ℝ≥0) = fac a :=
  NNReal.eq (fac_coe a).symm

/-- The shift on complete disk states. -/
def resc (a : ℝ) (D : S04.DiskState) : S04.DiskState :=
  (shift D.1 a, fac (2 * a) • D.2.1, fac a • D.2.2)

theorem diskState_shift (h : S04.StripField) (a : ℝ) :
    S04.diskState 2 (shift h a) = resc a (S04.diskState 2 h) := by
  refine Prod.ext rfl (Prod.ext (P99.areaOf_shift 2 h a) ?_)
  show S04.finiteVersion ((S04.stripLength 2 (shift h a)).map S04.compactify) = _
  rw [stripLength_shift, Measure.map_smul _ P99.measurable_compactify.aemeasurable,
    P99.finiteVersion_smul (Real.exp_pos _)]
  rfl

variable {a : ℝ} {d d' : MarkedD} {g : Geometry}

theorem Shifted.of (a : ℝ) (d : MarkedD) (D' : S04.DiskState) (h : D'.1 = shift d.1.1.1 a) :
    Shifted a d ((D', d.1.2), d.2) := ⟨h, rfl, rfl⟩

theorem Shifted.marks (h : Shifted a d d') (hd : P112.Marks d) : P112.Marks d' := by
  unfold P112.Marks; rw [h.src, h.tgt]; exact hd

theorem Shifted.trace (h : Shifted a d d') : parentTrace d' = parentTrace d := by
  obtain ⟨⟨D, x⟩, y⟩ := d; obtain ⟨⟨D', x'⟩, y'⟩ := d'
  obtain ⟨-, h2, h3⟩ := h
  dsimp only at h2 h3
  subst h2; subst h3; rfl

theorem Shifted.geom (h : Shifted a d d') (g : Geometry) :
    targetComponent d' g = targetComponent d g ∧ birthTime d' g = birthTime d g ∧
      bornRegion d' g = bornRegion d g ∧ birthSide d' g = birthSide d g ∧
      tipPrime d' g = tipPrime d g := by
  obtain ⟨⟨D, x⟩, y⟩ := d; obtain ⟨⟨D', x'⟩, y'⟩ := d'
  obtain ⟨-, h2, h3⟩ := h
  dsimp only at h2 h3
  subst h2; subst h3
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Shifted.cuts (h : Shifted a d d') (q : ℂ) : P100.Cuts d' g q ↔ P100.Cuts d g q := by
  obtain ⟨h1, h2, h3, -, -⟩ := h.geom g
  unfold P100.Cuts; rw [h1, h2, h3]

theorem Shifted.pulled (h : Shifted a d d') {f : ℂ → ℂ} (hf : Conf f dWin dWin) :
    pulledDisk 2 d'.1.1 f = resc a (pulledDisk 2 d.1.1 f) := by
  unfold pulledDisk unitField
  rw [h.field, S08J.chg_shift P104.conf_strip, S08J.chg_shift (hf.comp P105.conf_compactify),
    diskState_shift]

/-- The size of the cut at the probe `n`. -/
def size (d : MarkedD) (g : Geometry) (n : ℕ) : ℝ :=
  ((pulledDisk 2 d.1.1 (componentChart (bornRegion d g (rationalPoint n)))).2.2 univ : ℝ≥0)

theorem resc_mass (a : ℝ) (D : S04.DiskState) :
    (((resc a D).2.2 : Measure ℂ) univ).toReal = Real.exp a * ((D.2.2 : Measure ℂ) univ).toReal := by
  show (((fac a • D.2.2 : FiniteMeasure ℂ) : Measure ℂ) univ).toReal = _
  rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, fac_coe]

theorem size_eq (d : MarkedD) (g : Geometry) (n : ℕ) : size d g n =
    ((((pulledDisk 2 d.1.1 (componentChart (bornRegion d g (rationalPoint n)))).2.2 :
      FiniteMeasure ℂ) : Measure ℂ) univ).toReal := rfl

theorem Shifted.size (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) {n : ℕ}
    (hc : P100.Cuts d g (rationalPoint n)) :
    size d' g n = Real.exp a * P230.size d g n := by
  rw [size_eq, size_eq, (h.geom g).2.2.1,
    h.pulled (P100.Cht.conf (hc.chart hd hg) hc.sub), resc_mass]

/-- The chart of the target component. -/
theorem target_conf (hd : P112.Marks d) (hg : P100.Fair g) (s : ℝ≥0) :
    Conf (componentChart (targetComponent d g s)) dWin dWin := by
  have hc := (P112.target_spec hd hg.1 s).1
  refine P100.Cht.conf (U := targetComponent d g s)
    (P112.comp_chart (P103.pathTo d hg.1 s) ?_ (by rw [P103.range_pathTo]; exact hc)) ?_
  · show ‖parentTrace d g (0 * _)‖ = 1
    rw [zero_mul]; exact P112.trace_zero hd hg.1 hg.2
  · obtain ⟨z, -, hU⟩ := hc
    rw [hU]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- The post states: same chart and accesses, lengths times `exp a`. -/
theorem Shifted.state (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (s : ℝ≥0) :
    (stateAt 2 d' g s).chart = (stateAt 2 d g s).chart ∧
    (stateAt 2 d' g s).source = (stateAt 2 d g s).source ∧
    (stateAt 2 d' g s).target = (stateAt 2 d g s).target ∧
    (stateAt 2 d' g s).boundary = fac a • (stateAt 2 d g s).boundary := by
  obtain ⟨h1, -, -, -, h5⟩ := h.geom g
  refine ⟨?_, ?_, ?_, ?_⟩
  · show componentChart (targetComponent d' g s) = componentChart (targetComponent d g s)
    rw [h1]
  · show tipPrime d' g s (componentChart (targetComponent d' g s)) = _
    rw [h1, h5]; rfl
  · show primePreimage (componentChart (targetComponent d' g s)) d'.2 = _
    rw [h1, h.tgt]; rfl
  · show ((pulledDisk 2 d'.1.1 (componentChart (targetComponent d' g s))).2.2 : Measure ℂ) = _
    rw [h1, h.pulled (target_conf hd hg s)]
    exact FiniteMeasure.toMeasure_smul _ _

theorem Shifted.split (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (s : ℝ≥0) :
    splitAt 2 d' g s = (fac a : ℝ) • splitAt 2 d g s := by
  obtain ⟨-, h2, h3, h4⟩ := h.state hd hg s
  unfold splitAt
  dsimp only
  rw [h2, h3, h4]
  have e : ∀ μ : Measure ℂ, ∀ A : Set ℂ, ((fac a • μ) A).toReal = fac a * (μ A).toReal := by
    intro μ A
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have e2 : ∀ (μ : Measure ℂ) (x y : ℂ), S04.arcMeasure (fac a • μ) x y =
      fac a • S04.arcMeasure μ x y := fun μ x y => Measure.restrict_smul _ _ _
  rw [e2, e, e]
  refine Prod.ext rfl ?_
  show _ - _ = (fac a : ℝ) * (_ - _)
  ring

end CriticalFK.P230
