import CriticalFK.P106Unique
import CriticalFK.P106Win
import MoT.Pf.S18_N7m
import InteractingSLE.Spec.Zhan.ConstDriftHeightMeas
import InteractingSLE.Spec.Supplement.GW2LaterMeas
import InteractingSLE.Foundations.Loewner.Capacity
import CriticalFK.S05Statements1

/-! P106: almost every branch is a Loewner chain with its generating trace. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)

theorem geometry_measurable : Measurable fun g : Geometry => (g.full, g.trunk, g.driver, g.force,
    g.clock, g.complete, g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver), decide (Continuous g.force)) := comap_measurable _

theorem measurable_full (t : ℝ≥0) : Measurable fun g : Geometry => g.full t :=
  (measurable_pi_apply t).comp (measurable_fst.comp geometry_measurable)
theorem measurable_driver (t : ℝ≥0) : Measurable fun g : Geometry => g.driver t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    geometry_measurable)))
theorem measurable_force (t : ℝ≥0) : Measurable fun g : Geometry => g.force t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp geometry_measurable))))
theorem measurable_excursion (n : ℕ) : Measurable fun g : Geometry => g.excursion n :=
  (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      geometry_measurable)))))))
theorem measurableSet_driver : MeasurableSet {g : Geometry | Continuous g.driver} := by
  have h : Measurable fun g : Geometry => decide (Continuous g.driver) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd))))))))).comp geometry_measurable
  have := h (measurableSet_singleton true)
  convert this using 1
  ext g; simp
theorem measurableSet_force : MeasurableSet {g : Geometry | Continuous g.force} := by
  have h : Measurable fun g : Geometry => decide (Continuous g.force) :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))))))).comp geometry_measurable
  have := h (measurableSet_singleton true)
  convert this using 1
  ext g; simp

/-- The checkable part of `Gen`. -/
def Ok (g : Geometry) : Prop :=
  P103.Tame g ∧ g.full 0 = 0 ∧ Continuous g.driver ∧ g.driver 0 = 0

theorem measurableSet_ok : MeasurableSet {g : Geometry | Ok g} :=
  P103.measurableSet_tame.inter (((measurable_full 0) (measurableSet_singleton 0)).inter
    (measurableSet_driver.inter ((measurable_driver 0) (measurableSet_singleton 0))))

/-- The driver and the trace, with value zero off the good set. -/
def Wn (g : Geometry) : ℝ≥0 → ℝ := if Ok g then g.driver else 0
def En (g : Geometry) : ℝ≥0 → ℂ := if Ok g then g.full else 0

theorem Wn_eq {g : Geometry} (h : Ok g) : Wn g = g.driver := ite_eq_left h
theorem En_eq {g : Geometry} (h : Ok g) : En g = g.full := ite_eq_left h
theorem Wn_cont (g : Geometry) : Continuous (Wn g) := by
  by_cases h : Ok g
  · rw [Wn_eq h]; exact h.2.2.1
  · rw [Wn, ite_eq_right h]; exact continuous_zero
theorem Wn_zero (g : Geometry) : Wn g 0 = 0 := by
  by_cases h : Ok g
  · rw [Wn_eq h]; exact h.2.2.2
  · rw [Wn, ite_eq_right h]; rfl
theorem En_cont (g : Geometry) : Continuous (En g) := by
  by_cases h : Ok g
  · rw [En_eq h]; exact h.1.1
  · rw [En, ite_eq_right h]; exact continuous_zero
theorem Wn_meas (t : ℝ≥0) : Measurable fun g => Wn g t := by
  have : (fun g => Wn g t) = fun g => if Ok g then g.driver t else 0 := by
    ext g; unfold Wn; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite measurableSet_ok (measurable_driver t) measurable_const
theorem En_meas (t : ℝ≥0) : Measurable fun g => En g t := by
  have : (fun g => En g t) = fun g => if Ok g then g.full t else 0 := by
    ext g; unfold En; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite measurableSet_ok (measurable_full t) measurable_const

/-- The driver on the line. -/
def Wr (g : Geometry) : ℝ → ℝ := fun u => Wn g u.toNNReal
theorem Wr_cont (g : Geometry) : Continuous (Wr g) := (Wn_cont g).comp continuous_real_toNNReal
theorem Wr_zero (g : Geometry) : Wr g 0 = 0 := by simp [Wr, Wn_zero]
theorem Wr_eq {g : Geometry} (h : Ok g) : Wr g = drv g := by unfold Wr; rw [Wn_eq h]; rfl

/-- The inverse Loewner map at a fixed time. -/
theorem minv_meas_fixed {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {Z : Ω → ℂ}
    (hG : Measurable G) (hZ : Measurable Z) (hZH : ∀ ω, Z ω ∈ H) (s : ℝ≥0) :
    Measurable fun ω => fwdMapInv (Wr (G ω)) s (Z ω) := by
  have hB : ∀ t : ℝ≥0, Measurable fun ω => Wn (G ω) t := fun t => (Wn_meas t).comp hG
  exact InteractingSLE.Theorem14.GW2Later.measurable_fwdMapInv_of_continuous
    (B := fun t ω => Wn (G ω) t) hB
    (fun ω => Wn_cont (G ω)) (fun ω => Wn_zero (G ω)) s.coe_nonneg hZ hZH

theorem minv_cont (g : Geometry) {z : ℂ} (hz : z ∈ H) :
    Continuous fun s : ℝ≥0 => fwdMapInv (Wr g) s z :=
  InteractingSLE.Zhan.HeightLaw.continuous_fwdMapInv_time (Wr_cont g) (Wr_zero g) hz

/-- The inverse Loewner map as a function of all variables. -/
theorem minv_meas {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {S : Ω → ℝ≥0} {Z : Ω → ℂ}
    (hG : Measurable G) (hS : Measurable S) (hZ : Measurable Z) (hZH : ∀ ω, Z ω ∈ H) :
    Measurable fun ω => fwdMapInv (Wr (G ω)) (S ω) (Z ω) := by
  let u : ℝ≥0 → Ω → ℂ := fun s ω => fwdMapInv (Wr (G ω)) s (Z ω)
  have h : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => minv_cont (G ω) (hZH ω))
      (minv_meas_fixed hG hZ hZH)
  have h' : Measurable fun ω => Function.uncurry u (S ω, ω) := h.comp (hS.prodMk measurable_id)
  exact h'

/-- The complement of the hull. -/
def DW (g : Geometry) (s : ℝ≥0) : Set ℂ := H \ fwdHull (Wr g) s

theorem conf (g : Geometry) (s : ℝ≥0) :
    SupercriticalConformalCovariance.IsConformalBijection (fwdMapInv (Wr g) s) H (DW g s) :=
  InteractingSLE.isConformalBijection_fwdMapInv (Wr_cont g) (Wr_zero g) s.coe_nonneg

theorem conf_open (g : Geometry) (s : ℝ≥0) {U : Set ℂ} (hU : U ⊆ H) (ho : IsOpen U) :
    IsOpen (fwdMapInv (Wr g) s '' U) :=
  QuantumZipper.CA.isOpen_image_of_injOn isOpen_H (conf g s).1 (conf g s).2.injOn ho hU

theorem DW_open (g : Geometry) (s : ℝ≥0) : IsOpen (DW g s) := by
  rw [← (conf g s).2.image_eq]; exact conf_open g s Subset.rfl isOpen_H

theorem DW_meas {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {S : Ω → ℝ≥0}
    (hG : Measurable G) (hS : Measurable S) : Measurable fun ω => win (DW (G ω) (S ω)) := by
  have h := measurable_image (f := fun ω => fwdMapInv (Wr (G ω)) (S ω))
    (fun ω => (conf _ _).1.continuousOn) (fun ω U hU hUo => conf_open _ _ hU hUo)
    (fun z hz => minv_meas hG hS measurable_const fun _ => hz)
  simpa only [(conf _ _).2.image_eq] using h

/-- The complement in the half-plane of the trace up to time `s`. -/
def OW (g : Geometry) (s : ℝ≥0) : Set ℂ := H \ En g '' Icc 0 s

theorem scale_image (g : Geometry) (s : ℝ≥0) :
    (fun u : ℝ≥0 => En g (u * s)) '' Icc 0 1 = En g '' Icc 0 s := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u * s, ⟨zero_le, by simpa using mul_le_mul_left hu.2 s⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rcases eq_or_ne s 0 with h | h
    · subst h
      exact ⟨0, ⟨le_rfl, zero_le⟩, by simp [le_antisymm hu.2 zero_le]⟩
    · exact ⟨u / s, ⟨zero_le, div_le_one_of_le₀ hu.2 zero_le⟩, by simp [div_mul_cancel₀ _ h]⟩

theorem trace_closed (g : Geometry) (s : ℝ≥0) : IsClosed (En g '' Icc 0 s) :=
  (isCompact_Icc.image (En_cont g)).isClosed

theorem OW_open (g : Geometry) (s : ℝ≥0) : IsOpen (OW g s) :=
  isOpen_H.sdiff (trace_closed g s)

theorem En_meas' {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {S : Ω → ℝ≥0}
    (hG : Measurable G) (hS : Measurable S) : Measurable fun ω => En (G ω) (S ω) := by
  have h : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) => En (G ω) s) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => En_cont (G ω))
      (fun s => (En_meas s).comp hG)
  exact h.comp (hS.prodMk measurable_id)

theorem OW_meas {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {S : Ω → ℝ≥0}
    (hG : Measurable G) (hS : Measurable S) : Measurable fun ω => win (OW (G ω) (S ω)) := by
  have h1 : Measurable fun ω => win ((fun u : ℝ≥0 => En (G ω) (u * S ω)) '' Icc 0 1)ᶜ :=
    MoT.S05M2.measurable_off_image isCompact_Icc
      (fun ω => ((En_cont _).comp (continuous_id.mul continuous_const)).continuousOn)
      (fun t _ => En_meas' hG (measurable_const.mul hS))
  have h2 := measurable_inter (measurable_const (a := win H)) h1
  convert h2 using 2 with ω
  refine TopologicalSpace.Opens.ext ?_
  show interior (OW (G ω) (S ω)) = interior H ∩ interior _
  rw [← interior_inter, scale_image]; rfl

end CriticalFK.P106
