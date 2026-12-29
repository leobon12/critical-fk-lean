import CriticalFK.P463Cut

/-! P463: the remaining disk with its two marks, and the two lengths, are measurable jointly in sample and time. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open CriticalFK.S05
open QuantumZipper (H fwdMapInv)
open P100 (hc pc)

/-- The length of the arc from one mark to another. -/
theorem arc_meas : Measurable fun p : FiniteMeasure ℂ × ℂ × ℂ => S04.arcMeasure (p.1 : Measure ℂ) p.2.1 p.2.2 univ := by
  have e : (fun p : FiniteMeasure ℂ × ℂ × ℂ => S04.arcMeasure (p.1 : Measure ℂ) p.2.1 p.2.2 univ) =
      fun p => (p.1 : Measure ℂ) univ * P91.lenKer p.1 (S04.initialArc p.2.1 (S04.turn p.2.1 p.2.2)) := by
    funext p
    unfold S04.arcMeasure
    rw [Measure.restrict_apply_univ]; exact P91.len_smul _ _
  rw [e]
  refine (P91.measurable_mass.comp measurable_fst).mul ?_
  have h1 : Measurable fun q : (FiniteMeasure ℂ × ℂ × ℂ) × ℂ => S04.turn q.1.2.1 q.2 :=
    P91.measurable_turn.comp (f := fun q : (FiniteMeasure ℂ × ℂ × ℂ) × ℂ => (q.1.2.1, q.2)) (by fun_prop)
  have h2 : Measurable fun q : (FiniteMeasure ℂ × ℂ × ℂ) × ℂ => S04.turn q.1.2.1 q.1.2.2 :=
    P91.measurable_turn.comp (f := fun q : (FiniteMeasure ℂ × ℂ × ℂ) × ℂ => (q.1.2.1, q.1.2.2)) (by fun_prop)
  have hS : MeasurableSet {q : (FiniteMeasure ℂ × ℂ × ℂ) × ℂ | q.2 ∈ S04.initialArc q.1.2.1 (S04.turn q.1.2.1 q.1.2.2)} :=
    (measurable_snd P91.measurableSet_circle).inter (measurableSet_lt h1 h2)
  exact Kernel.measurable_kernel_prodMk_left (κ := P91.lenKer.comap (Prod.fst : FiniteMeasure ℂ × ℂ × ℂ → FiniteMeasure ℂ) measurable_fst) hS

theorem chart_pc {d : MarkedD} (h : P112.Marks d) {z : ℂ} (hz : 0 ≤ z.im) : value (parentChart d (pt z)) = pc d z := by
  have k := P101.unitChart_eq h.1 h.2.1 h.2.2 hz
  unfold unitParentChart at k
  rwa [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hz] at k

/-- the points of the half-plane leading to the tip -/
def tp (n : ℕ) : ℂ := Complex.I / ((n : ℂ) + 1)
theorem tp_mem (n : ℕ) : tp n ∈ H := by
  show 0 < (Complex.I / ((n : ℂ) + 1)).im
  have : Complex.I / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity

variable {X : Type} [MeasurableSpace X]
namespace Smp
variable (R : Smp X)

/-- the state at a time -/
def St (γ : ℝ) (p : X × ℝ≥0) : Component S05.D := stateAt γ (R.D p.1) (R.G p.1) p.2

theorem St_disk (γ : ℝ) : Measurable fun p => (R.St γ p).disk.1 :=
  R.rgnV.disk_meas γ (d := fun p : X × ℝ≥0 => (R.D p.1).1.1) (R.fld_meas.comp measurable_fst)

theorem St_target (γ : ℝ) : Measurable fun p => (R.St γ p).target := R.rgnV.prime_meas (R.tgt_meas.comp measurable_fst)

theorem St_source (γ : ℝ) : Measurable fun p => (R.St γ p).source := by
  have e : (fun p => (R.St γ p).source) = fun p : X × ℝ≥0 => limUnder atTop fun n : ℕ =>
      inverseChart (componentChart (R.V p.1 p.2)) (hc (R.D p.1) (R.G p.1) p.2 (tp n)) := by
    funext p
    show tipPrime _ _ _ _ = _
    unfold tipPrime
    congr 1
    funext n
    congr 1
    exact chart_pc (R.marks p.1) (le_of_lt (P106.inv_mem (R.gen p.1) p.2 (tp_mem n)).1)
  rw [e]
  refine measurable_limUnder fun n => R.rgnV.inv_meas ?_ fun p => (P100.hc_bij (R.marks p.1) (R.gen p.1) p.2).mapsTo (tp_mem n)
  exact (R.comp measurable_fst).hc_meas measurable_snd measurable_const fun _ => tp_mem n

theorem St_mass (γ : ℝ) : Measurable fun p => ((R.St γ p).boundary univ).toReal := per_meas.comp (R.St_disk γ)

/-- the two lengths of the state -/
theorem split_meas (γ : ℝ) : Measurable fun p : X × ℝ≥0 => splitAt γ (R.D p.1) (R.G p.1) p.2 := by
  have h1 : Measurable fun p => S04.arcMeasure (R.St γ p).boundary (R.St γ p).source (R.St γ p).target univ :=
    arc_meas.comp (f := fun p => ((R.St γ p).disk.1.2.2, (R.St γ p).source, (R.St γ p).target))
      ((measurable_snd.comp (measurable_snd.comp (R.St_disk γ))).prodMk ((R.St_source γ).prodMk (R.St_target γ)))
  exact h1.ennreal_toReal.prodMk ((R.St_mass γ).sub h1.ennreal_toReal)

/-- the marked points of the boundary -/
theorem St_prime (γ : ℝ) (i : Bool) (q : ℝ) : Measurable fun p => (R.St γ p).prime i q :=
  P91.measurable_label.comp (f := fun p => ((R.St γ p).disk.1.2.2, (R.St γ p).target, (if i then q else -q) / ((R.St γ p).boundary univ).toReal))
    ((measurable_snd.comp (measurable_snd.comp (R.St_disk γ))).prodMk ((R.St_target γ).prodMk (measurable_const.div (R.St_mass γ))))

end Smp

/-- A chart set to 0 outside of the closed disk. The present text of `S05.radialExtension` reads there an arbitrary extension. -/
def cl (f : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then f z else 0
def clC (c : Component S05.D) : Component S05.D := { c with chart := cl c.chart }

theorem Rgn.chart_all {Y : Type} [MeasurableSpace Y] {U : Y → Set ℂ} (h : Rgn U) (z : ℂ) :
    Measurable fun y => cl (componentChart (U y)) z := by
  by_cases hz : ‖z‖ ≤ 1
  · have e : (fun y => cl (componentChart (U y)) z) = fun y => componentChart (U y) z := funext fun y => ite_eq_left hz
    rw [e]; exact h.chart_meas measurable_const fun _ => hz
  · have e : (fun y => cl (componentChart (U y)) z) = fun _ => 0 := funext fun y => ite_eq_right hz
    rw [e]; exact measurable_const

theorem component_meas {Y : Type} [MeasurableSpace Y] {c : Y → Component S05.D} (h1 : Measurable fun y => (c y).disk)
    (h2 : ∀ z, Measurable fun y => (c y).chart z) (h3 : Measurable fun y => (c y).source) (h4 : Measurable fun y => (c y).target)
    (h5 : ∀ i q, Measurable fun y => (c y).prime i q) (h6 : Measurable fun y => (c y).boundary) : Measurable c :=
  measurable_comap_iff.2 (h1.prodMk ((measurable_pi_iff.2 h2).prodMk (h3.prodMk (h4.prodMk
    ((measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q => h5 i q).prodMk h6)))))

theorem bdry_meas : Measurable fun d : S04.DiskState => (d.2.2 : Measure ℂ) := measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)

theorem Smp.St_meas (R : Smp X) (γ : ℝ) : Measurable fun p => clC (R.St γ p) :=
  component_meas ((R.St_disk γ).prodMk (R.St_source γ)) R.rgnV.chart_all (R.St_source γ) (R.St_target γ) (R.St_prime γ)
    (bdry_meas.comp (R.St_disk γ))

end CriticalFK.P463
