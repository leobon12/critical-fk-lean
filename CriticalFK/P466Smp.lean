import CriticalFK.P466Rgn

/-!
# Trace, remaining domain, tip and target depend measurably on the sample and the time

-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open CriticalFK.S05
open QuantumZipper (H fwdMapInv)
open P100 (hc pc)

/-- Good marks and a good branch at every point. -/
structure Smp (X : Type*) [MeasurableSpace X] where
  D : X → MarkedD
  G : X → Geometry
  mD : Measurable D
  mG : Measurable G
  marks : ∀ x, P112.Marks (D x)
  gen : ∀ x, P106.Gen (G x)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Another parameter. -/
def Smp.comp (R : Smp X) {f : Y → X} (hf : Measurable f) : Smp Y :=
  ⟨fun y => R.D (f y), fun y => R.G (f y), R.mD.comp hf, R.mG.comp hf, fun _ => R.marks _, fun _ => R.gen _⟩

theorem measurable_mo : Measurable fun p : ℂ × ℂ × ℂ => P110.Mo p.1 p.2.1 p.2.2 := by
  unfold P110.Mo; fun_prop

theorem region_simply {d : MarkedD} {g : Geometry} (hd : P112.Marks d) (hg : P106.Gen g) {s : ℝ≥0} {U : Set ℂ}
    (hU : IsComp (complementAt d g s) U) :
    P112.Cht U (componentChart U) ∧ IsSimplyConnected U ∧ IsConnected U ∧ U ⊆ IGBlueprint.D := by
  have h0 : ‖P103.pathTo d hg.tame s 0‖ = 1 := by
    show ‖parentTrace d g (0 * _)‖ = 1
    rw [zero_mul]; exact P112.trace_zero hd hg.tame hg.full0
  have h1 : IsComp (IGBlueprint.D \ range (P103.pathTo d hg.tame s)) U := by rw [P103.range_pathTo]; exact hU
  exact ⟨P112.comp_chart _ h0 h1, P112.simply _ h0 h1, ⟨P112.comp_ne h1, P112.comp_conn h1⟩,
    (P112.comp_sub h1).trans sdiff_subset⟩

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

namespace Smp
variable (R : Smp X) {S : X → ℝ≥0}

/-- the trace in the disk -/
def T (x : X) (s : ℝ≥0) : ℂ := parentTrace (R.D x) (R.G x) s
/-- the remaining component -/
def V (x : X) (s : ℝ≥0) : Set ℂ := targetComponent (R.D x) (R.G x) s

theorem T_cont (x : X) : Continuous (R.T x) := P103.parentTrace_continuous _ (R.gen x).tame

theorem src_meas : Measurable fun x => (R.D x).1.2 := (measurable_snd.comp measurable_fst).comp R.mD
theorem tgt_meas : Measurable fun x => (R.D x).2 := measurable_snd.comp R.mD
theorem fld_meas : Measurable fun x => (R.D x).1.1.1 := (measurable_fst.comp (measurable_fst.comp measurable_fst)).comp R.mD

theorem mid_meas : Measurable fun x => P101.mid (R.D x).1.2 (R.D x).2 :=
  P101.measurable_mid.comp (f := fun x => ((R.D x).1.2, (R.D x).2)) (R.src_meas.prodMk R.tgt_meas)

theorem T_meas (hS : Measurable S) : Measurable fun x => R.T x (S x) := by
  have e : (fun x => R.T x (S x)) = fun x => P110.Mo (R.D x).1.2 (P101.mid (R.D x).1.2 (R.D x).2) (P106.En (R.G x) (S x)) :=
    funext fun x => by unfold T; rw [P106.En_eq (R.gen x).ok, P112.trace_eq (R.marks x) (R.gen x).tame]
  rw [e]
  exact measurable_mo.comp (f := fun x => ((R.D x).1.2, P101.mid (R.D x).1.2 (R.D x).2, P106.En (R.G x) (S x)))
    (R.src_meas.prodMk (R.mid_meas.prodMk (P106.En_meas' R.mG hS)))

/-- the chart of the remaining component on the half-plane -/
theorem hc_meas (hS : Measurable S) {Z : X → ℂ} (hZ : Measurable Z) (hZH : ∀ x, Z x ∈ H) :
    Measurable fun x => hc (R.D x) (R.G x) (S x) (Z x) := by
  have e : (fun x => hc (R.D x) (R.G x) (S x) (Z x)) =
      fun x => P110.Mo (R.D x).1.2 (P101.mid (R.D x).1.2 (R.D x).2) (fwdMapInv (P106.Wr (R.G x)) (S x) (Z x)) :=
    funext fun x => by unfold hc pc; rw [P106.Wr_eq (R.gen x).ok]
  rw [e]
  exact measurable_mo.comp (f := fun x => ((R.D x).1.2, P101.mid (R.D x).1.2 (R.D x).2, fwdMapInv (P106.Wr (R.G x)) (S x) (Z x)))
    (R.src_meas.prodMk (R.mid_meas.prodMk (P106.minv_meas R.mG hS hZ hZH)))

/-- the complement of the trace -/
def C (x : X) (s : ℝ≥0) : Set ℂ := complementAt (R.D x) (R.G x) s

theorem C_open (x : X) (s : ℝ≥0) : IsOpen (R.C x s) :=
  Metric.isOpen_ball.sdiff (isCompact_Icc.image (R.T_cont x)).isClosed

theorem C_points (x : X) (s : ℝ≥0) : points (win (R.C x s)) = R.C x s := (R.C_open x s).interior_eq

theorem image_scale (f : ℝ≥0 → ℂ) (s : ℝ≥0) : (fun u : ℝ≥0 => f (u * s)) '' Icc 0 1 = f '' Icc 0 s := by
  rcases eq_or_ne s 0 with rfl | hs
  · ext z
    simp only [mul_zero, mem_image, mem_Icc, zero_le, true_and, nonpos_iff_eq_zero]
    exact ⟨fun ⟨u, _, h⟩ => ⟨0, rfl, h⟩, fun ⟨u, h0, h⟩ => ⟨1, le_rfl, h0 ▸ h⟩⟩
  · ext z
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u * s, ⟨zero_le, mul_le_of_le_one_left' hu.2⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u / s, ⟨zero_le, div_le_one_of_le₀ hu.2 zero_le⟩, by simp only [div_mul_cancel₀ u hs]⟩

theorem C_meas (hS : Measurable S) : Measurable fun x => win (R.C x (S x)) := by
  have h1 : Measurable fun x => win ((fun u : ℝ≥0 => R.T x (u * S x)) '' Icc 0 1)ᶜ :=
    MoT.S05M2.measurable_off_image isCompact_Icc
      (fun x => ((R.T_cont x).comp (continuous_id.mul continuous_const)).continuousOn)
      (fun t _ => R.T_meas (measurable_const.mul hS))
  have h2 := P106.measurable_inter (measurable_const (a := win IGBlueprint.D)) h1
  convert h2 using 2 with x
  refine TopologicalSpace.Opens.ext ?_
  show interior (R.C x (S x)) = interior IGBlueprint.D ∩ interior _
  rw [← interior_inter, image_scale]; rfl

/-- a base point of the remaining component -/
def b (x : X) (s : ℝ≥0) : ℂ := hc (R.D x) (R.G x) s Complex.I

theorem V_comp (x : X) (s : ℝ≥0) : IsComp (R.C x s) (R.V x s) :=
  (P112.target_spec (R.marks x) (R.gen x).tame s).1

theorem b_mem (x : X) (s : ℝ≥0) : R.b x s ∈ R.V x s :=
  (P100.hc_bij (R.marks x) (R.gen x) s).mapsTo P106.I_mem

theorem V_eq (x : X) (s : ℝ≥0) : points (MoT.S05M2.cpt (win (R.C x s)) (R.b x s)) = R.V x s := by
  show connectedComponentIn (points (win (R.C x s))) (R.b x s) = _
  rw [C_points]
  obtain ⟨z, hz, e⟩ := R.V_comp x s
  have h := R.b_mem x s
  have e' : connectedComponentIn (R.C x s) z = R.V x s := e.symm
  rw [← e'] at h ⊢
  exact (connectedComponentIn_eq h).symm

theorem V_open (x : X) (s : ℝ≥0) : IsOpen (R.V x s) := by
  rw [← V_eq]; exact (MoT.S05M2.cpt _ _).isOpen

theorem win_V (x : X) (s : ℝ≥0) : win (R.V x s) = MoT.S05M2.cpt (win (R.C x s)) (R.b x s) :=
  TopologicalSpace.Opens.ext ((R.V_open x s).interior_eq.trans (R.V_eq x s).symm)

theorem V_meas (hS : Measurable S) : Measurable fun x => win (R.V x (S x)) := by
  simp only [win_V]
  exact MoT.S05M2.measurable_cpt.comp ((R.C_meas hS).prodMk (R.hc_meas hS measurable_const fun _ => P106.I_mem))

theorem mem_V_meas (hS : Measurable S) {Z : X → ℂ} (hZ : Measurable Z) : MeasurableSet {x | Z x ∈ R.V x (S x)} := by
  have h : Measurable fun x => (win (R.V x (S x)), Z x) := (R.V_meas hS).prodMk hZ
  have := h MoT.S05M2.meas_mem
  convert this using 1
  ext x
  show _ ↔ Z x ∈ interior (R.V x (S x))
  rw [(R.V_open x _).interior_eq]; rfl


end Smp
variable {X : Type} [MeasurableSpace X]
namespace Smp
variable (R : Smp X)

theorem rgnV : Rgn fun p : X × ℝ≥0 => R.V p.1 p.2 := by
  have h := fun p : X × ℝ≥0 => region_simply (R.marks p.1) (R.gen p.1) (R.V_comp p.1 p.2)
  exact ⟨fun p => R.V_open _ _, fun p => (h p).2.2.1, (R.comp measurable_fst).V_meas measurable_snd,
    fun p => (h p).1, fun p => (h p).2.1, fun p => (h p).2.2.2⟩

theorem target_meas : Measurable fun p : X × ℝ≥0 => primePreimage (componentChart (R.V p.1 p.2)) (R.D p.1).2 :=
  R.rgnV.prime_meas (R.tgt_meas.comp measurable_fst)

theorem source_meas : Measurable fun p : X × ℝ≥0 => tipPrime (R.D p.1) (R.G p.1) p.2 (componentChart (R.V p.1 p.2)) := by
  have e : (fun p => tipPrime (R.D p.1) (R.G p.1) p.2 (componentChart (R.V p.1 p.2))) = fun p : X × ℝ≥0 => limUnder atTop fun n : ℕ =>
      inverseChart (componentChart (R.V p.1 p.2)) (hc (R.D p.1) (R.G p.1) p.2 (tp n)) := by
    funext p
    unfold tipPrime
    congr 1
    funext n
    congr 1
    exact chart_pc (R.marks p.1) (le_of_lt (P106.inv_mem (R.gen p.1) p.2 (tp_mem n)).1)
  rw [e]
  refine measurable_limUnder fun n => R.rgnV.inv_meas ?_ fun p => (P100.hc_bij (R.marks p.1) (R.gen p.1) p.2).mapsTo (tp_mem n)
  exact (R.comp measurable_fst).hc_meas measurable_snd measurable_const fun _ => tp_mem n

end Smp
end CriticalFK.P466
