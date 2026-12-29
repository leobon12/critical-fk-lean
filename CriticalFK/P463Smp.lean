import CriticalFK.P463Chord
import CriticalFK.P100Rem
import CriticalFK.P106Prime

/-! P463: a family of marked disks and branches which are good at every point. Trace, remaining
component and windows depend measurably on the parameter, at a measurable random time. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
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

/-- The birth time, read at countably many times. -/
theorem birth_eq (x : X) (q : ℂ) : birthTime (R.D x) (R.G x) q =
    ⨅ n : ℕ, if q ∈ R.V x (rationalTime n) then ⊤ else (rationalTime n : ℝ≥0∞) := by
  refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun s => ?_)
  · split_ifs with h
    · exact le_top
    · exact iInf_le_of_le ⟨rationalTime n, h⟩ le_rfl
  · obtain ⟨s, hs⟩ := s
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    have h1' : s < c' := by exact_mod_cast h1
    obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1')
    refine (iInf_le _ n).trans_lt ?_
    have k0 : q ∉ R.V x (rationalTime n) := fun k => hs (P103.target_antitone (R.D x) (R.G x) hn.1.le k)
    rw [ite_eq_right k0]
    exact lt_of_lt_of_le (by exact_mod_cast hn.2) h2.le

theorem birth_meas (q : ℂ) : Measurable fun x => birthTime (R.D x) (R.G x) q := by
  simp only [birth_eq]
  exact Measurable.iInf fun n => Measurable.ite (R.mem_V_meas measurable_const measurable_const) measurable_const measurable_const

/-- the time of the cut -/
def ct (n : ℕ) (x : X) : ℝ≥0 := (birthTime (R.D x) (R.G x) (rationalPoint n)).toNNReal
theorem ct_meas (n : ℕ) : Measurable (R.ct n) := (R.birth_meas _).ennreal_toNNReal

/-- the cut region -/
def U (n : ℕ) (x : X) : Set ℂ := bornRegion (R.D x) (R.G x) (rationalPoint n)

theorem U_eq (n : ℕ) (x : X) : points (MoT.S05M2.cpt (win (R.C x (R.ct n x))) (rationalPoint n)) = R.U n x := by
  show connectedComponentIn (points (win (R.C x _))) _ = _
  rw [C_points]; rfl
theorem U_open (n : ℕ) (x : X) : IsOpen (R.U n x) := by
  rw [← U_eq]; exact (MoT.S05M2.cpt _ _).isOpen
theorem win_U (n : ℕ) (x : X) : win (R.U n x) = MoT.S05M2.cpt (win (R.C x (R.ct n x))) (rationalPoint n) :=
  TopologicalSpace.Opens.ext ((R.U_open n x).interior_eq.trans (R.U_eq n x).symm)
theorem U_meas (n : ℕ) : Measurable fun x => win (R.U n x) := by
  simp only [win_U]
  exact MoT.S05M2.measurable_cpt.comp ((R.C_meas (R.ct_meas n)).prodMk measurable_const)
theorem mem_U_meas (n : ℕ) (q : ℂ) : MeasurableSet {x | q ∈ R.U n x} := by
  have h : Measurable fun x => (win (R.U n x), q) := (R.U_meas n).prodMk measurable_const
  have := h MoT.S05M2.meas_mem
  convert this using 1
  ext x
  show _ ↔ q ∈ interior (R.U n x)
  rw [(R.U_open n x).interior_eq]; rfl

/-- The probe gives a cut. -/
def Vd (n : ℕ) (x : X) : Prop := rationalPoint n ∈ IGBlueprint.D ∧ birthTime (R.D x) (R.G x) (rationalPoint n) < ⊤ ∧
  rationalPoint n ∈ R.U n x ∧ n = firstProbe (R.U n x) ∧ R.U n x ≠ R.V x (R.ct n x)

theorem Vd_meas (n : ℕ) : MeasurableSet {x | R.Vd n x} := by
  have e : {x | R.Vd n x} = {x | rationalPoint n ∈ IGBlueprint.D} ∩ ({x | birthTime (R.D x) (R.G x) (rationalPoint n) < ⊤} ∩
      ({x | rationalPoint n ∈ R.U n x} ∩ ((⋂ m, ⋂ _ : m < n, {x | rationalPoint m ∈ R.U n x}ᶜ) ∩
        {x | win (R.U n x) = win (R.V x (R.ct n x))}ᶜ))) := by
    ext x
    simp only [Vd, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
    rw [P106.probe_iff h]
    refine and_congr_right fun _ => not_congr ⟨fun h => by rw [h], fun h => ?_⟩
    have := congrArg points h
    exact (R.U_open n x).interior_eq.symm.trans (this.trans (R.V_open x _).interior_eq)
  rw [e]
  exact (MeasurableSet.const _).inter (((R.birth_meas _) measurableSet_Iio).inter ((R.mem_U_meas n _).inter
    ((MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (R.mem_U_meas n _).compl).inter
      (P106.measurableSet_eq_win (R.U_meas n) (R.V_meas (R.ct_meas n))).compl)))

theorem U_comp {n : ℕ} {x : X} (h : R.Vd n x) : IsComp (R.C x (R.ct n x)) (R.U n x) :=
  ⟨_, connectedComponentIn_subset _ _ h.2.2.1, rfl⟩

end Smp
end CriticalFK.P463
