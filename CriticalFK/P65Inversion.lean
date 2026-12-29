import CriticalFK.P65Observables
import CriticalFK.P11SphereInversion

/-! Inversion of the sphere field, recovered from its punctured-plane restriction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

def inversionParameters : P11.PoleParameters := ⟨(0, 1, 0), one_ne_zero⟩
def inversion : Sphere ≃ₜ Sphere := P11.poleHomeomorph inversionParameters

theorem inversion_mobius : IsMobius inversion := P11.poleHomeomorph_mobius _

theorem inversion_pt {z : ℂ} (hz : z ≠ 0) : inversion (pt z) = pt (1 / z) := by
  rw [inversion, P11.poleHomeomorph_values, P10.frac_pt]
  simp [inversionParameters, hz]

theorem inversion_pole : inversion pole = pt 0 := by
  rw [inversion, P11.poleHomeomorph_values]
  simp [inversionParameters, P10.frac, pole, pt]

theorem inversion_zero : inversion (pt 0) = pole := by
  rw [inversion, P11.poleHomeomorph_values, P10.frac_pt]
  simp [inversionParameters]

theorem localField_restrict_injective (q : ℝ) :
    Function.Injective (fun H : HMinusOne => restrictField deletedPlane (localField q H)) := by
  intro H K he
  apply P10.scalar_eq_off_point H K 0
  intro φ hφ
  apply P10.scalar_pair_of_restrict_eq q H K deletedPlane he φ
  intro z hz
  have h0 : z ≠ 0 := fun e => hφ (e ▸ hz)
  change z ∈ interior ({0}ᶜ : Set ℂ)
  simpa only [isOpen_compl_singleton.interior_eq, mem_compl_iff, mem_singleton_iff] using h0

def recoverDeleted (q : ℝ) (h : Fld deletedPlane) : HMinusOne :=
  Classical.epsilon (fun H => restrictField deletedPlane (localField q H) = h)

theorem measurable_recoverDeleted (q : ℝ) : Measurable (recoverDeleted q) :=
  P11.measurable_epsilon_inverse _
    ((Lib.N2_3R.measurable_restrictField le_top).comp (P11.measurable_localField q))
    (localField_restrict_injective q)

theorem recoverDeleted_spec (q : ℝ) (H : HMinusOne) :
    recoverDeleted q (restrictField deletedPlane (localField q H)) = H := by
  apply localField_restrict_injective q
  unfold recoverDeleted
  exact Classical.epsilon_spec (p := fun K => restrictField deletedPlane (localField q K) =
    restrictField deletedPlane (localField q H)) ⟨H, rfl⟩

theorem regular_eq_of_restrict {q : ℝ} {h k : PlaneField}
    (hh : ∃ H : HMinusOne, localField q H = h)
    (hk : ∃ H : HMinusOne, localField q H = k)
    (he : restrictField deletedPlane h = restrictField deletedPlane k) : h = k := by
  obtain ⟨H, rfl⟩ := hh
  obtain ⟨K, rfl⟩ := hk
  exact congrArg (localField q) (localField_restrict_injective q he)

def inverseField (γ : ℝ) (h : PlaneField) : PlaneField :=
  localField (QGamma γ) (recoordinate (QGamma γ) (scalarize (QGamma γ) h) inversion)

theorem measurable_inverseField (γ : ℝ) : Measurable (inverseField γ) := by
  unfold inverseField
  convert (P11.measurable_localField _).comp ((P11.measurable_pole_recoordinate γ).comp
    ((P11.measurable_scalarize _).prodMk (measurable_const (a := inversionParameters)))) using 1
  rfl

theorem inverseField_regular (γ : ℝ) (h : PlaneField) :
    ∃ H : HMinusOne, localField (QGamma γ) H = inverseField γ h := ⟨_, rfl⟩

theorem inverseField_restrict (γ : ℝ) {h : PlaneField}
    (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h) :
    restrictField deletedPlane (inverseField γ h) =
      MoT.chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) := by
  obtain ⟨H, rfl⟩ := hr
  simp only [inverseField, scalarize_localField]
  exact recoordinate_chg γ H inversion inversion_mobius MoT.S04C1.conf_inv_plane
    (fun z hz => inversion_pt (by
      change z ∈ interior ({0}ᶜ : Set ℂ) at hz
      simpa only [isOpen_compl_singleton.interior_eq, mem_compl_iff, mem_singleton_iff] using hz))

theorem inverseField_shift (γ : ℝ) {h : PlaneField}
    (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h) (c : ℝ) :
    inverseField γ (shift h c) = shift (inverseField γ h) c := by
  have hs : ∃ H : HMinusOne, localField (QGamma γ) H = shift h c := by
    obtain ⟨H, rfl⟩ := hr
    exact P11.localField_shift _ H c
  apply regular_eq_of_restrict (inverseField_regular γ _)
    (P11.localField_shift _ _ c)
  rw [inverseField_restrict γ hs, MoT.S04C3.shift_rest]
  change MoT.chg γ deletedPlane (fun z => 1 / z) (shift (restrictField deletedPlane h) c) =
    restrictField deletedPlane (shift (inverseField γ h) c)
  rw [chg_shift γ MoT.S04C1.conf_inv_plane, ← inverseField_restrict γ hr,
    MoT.S04C3.shift_rest]
  rfl

theorem sphereField_inverse_law {γ : ℝ} (hγ : Subcritical γ) :
    (MoT.sphereField γ (4 - γ ^ 2)).map (inverseField γ) =
      MoT.sphereField γ (4 - γ ^ 2) := by
  let N := MoT.sphereField γ (4 - γ ^ 2)
  let R : PlaneField → Fld deletedPlane := restrictField deletedPlane
  let I : PlaneField → Fld deletedPlane := fun h =>
    MoT.chg γ deletedPlane (fun z => 1 / z) (R h)
  let L : Fld deletedPlane → PlaneField :=
    fun h => localField (QGamma γ) (recoverDeleted (QGamma γ) h)
  have hR : Measurable R := Lib.N2_3R.measurable_restrictField le_top
  have hI : Measurable I := (MoT.measurable_chg γ MoT.S04C1.conf_inv_plane).comp hR
  have hL : Measurable L := (P11.measurable_localField _).comp (measurable_recoverDeleted _)
  have hr := sphereField_regular hγ
  have hIL : (fun h => L (I h)) =ᵐ[N] inverseField γ := by
    filter_upwards [hr] with h hh
    change localField (QGamma γ) (recoverDeleted (QGamma γ)
      (MoT.chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h))) = _
    rw [← inverseField_restrict γ hh]
    exact congrArg (localField (QGamma γ)) (recoverDeleted_spec _ _)
  have hRL : (fun h => L (R h)) =ᵐ[N] id := by
    filter_upwards [hr] with h hh
    obtain ⟨H, rfl⟩ := hh
    exact congrArg (localField (QGamma γ)) (recoverDeleted_spec _ H)
  have he : N.map I = N.map R :=
    (((MoT.S04C1.beadSymm (subcritical_parameters hγ).1 zero_lt_one).2.2.2
      (4 - γ ^ 2) (subcritical_parameters hγ).2.1).1).2
  calc
    N.map (inverseField γ) = N.map (fun h => L (I h)) := Measure.map_congr hIL.symm
    _ = (N.map I).map L := (Measure.map_map hL hI).symm
    _ = (N.map R).map L := congrArg (fun μ => μ.map L) he
    _ = N.map (fun h => L (R h)) := Measure.map_map hL hR
    _ = N.map id := Measure.map_congr hRL
    _ = N := Measure.map_id

end CriticalFK.P65
