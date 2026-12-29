import CriticalFK.P622Plan
import CriticalFK.P607Charts
import CriticalFK.P50FieldBasics
import CriticalFK.P613FieldTransport

/-! Finite coordinate changes used for P622.Gap2. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P903
open S49

/-- A sphere coordinate change can be pulled back through any finite chart.
Only the image of that chart needs to avoid the pole. -/
theorem finite_pullback (H : ST2.HMinusOne)
    (N : ST3.Sphere ≃ₜ ST3.Sphere) (hN : ST2.IsMobius N)
    {V U : Window} {f g : ℂ → ℂ} (hf : Conf f V ⊤) (hg : Conf g V U)
    (he : ∀ w ∈ points V, N (pt (f w)) = pt (g w)) :
    chg 2 V f (ST2.localField 2 (ST2.recoordinate 2 H N)) =
      chg 2 V g (restrictField U (ST2.localField 2 H)) := by
  let W : Window := ⟨f '' points V,
    QuantumZipper.CA.isOpen_image_of_injOn V.isOpen hf.diff hf.inj V.isOpen Subset.rfl⟩
  let ψ := P46.planeMap N
  have hfW : Conf f V W := ⟨hf.diff, hf.inj, fun w hw => ⟨w, hw, rfl⟩⟩
  have hp : Conf ψ W U := P46.planeMap_conf N hN (by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨g w, hg.maps hw, (he w hw).symm⟩)
  have hep : ∀ w ∈ points V, ψ (f w) = g w := by
    intro w hw
    change P48.finiteCoordinate (N (pt (f w))) = g w
    rw [he w hw]
    rfl
  have hfield := P65.recoordinate_chg 2 H N hN hp (by
    rintro _ ⟨w, hw, rfl⟩
    rw [he w hw, hep w hw])
  norm_num [ST2.QGamma] at hfield
  rw [← S03S2.chg_rest 2 hfW le_top, hfield, chg_comp 2 hp hfW]
  exact S03S2.chg_congr' 2 (fun w hw => hep w hw) _

/-- Dilations preserve the punctured plane. -/
theorem conf_mul_deleted {a : ℂ} (ha : a ≠ 0) :
    Conf (mulChart a) deletedPlane deletedPlane := by
  refine ⟨(differentiable_id.const_mul a).differentiableOn,
    (mul_right_injective₀ ha).injOn, ?_⟩
  intro w hw
  exact (P50.mem_deleted _).2 (mul_ne_zero ha ((P50.mem_deleted _).1 hw))

/-- Normalizing the area commutes with a finite chart of the sphere. -/
theorem state_pullback {h : CField} {a : ℂ} {x : ST2.State}
    (hs : StateOf h a x) (N : ST3.Sphere ≃ₜ ST3.Sphere) (hN : ST2.IsMobius N)
    {V : Window} {f b : ℂ → ℂ} (hf : Conf f V ⊤)
    (hb : Conf b V deletedPlane)
    (he : ∀ w ∈ points V, N (pt (f w)) = pt (b w / a)) :
    chg 2 V f (ST2.localField 2 (ST2.recoordinate 2 x.1 N)) =
      shift (chg 2 V b h) (-(Real.log (mass 2 h).toReal / 2)) := by
  have hd : Conf (fun w : ℂ => w / a) deletedPlane deletedPlane := by
    convert conf_mul_deleted (inv_ne_zero hs.1) using 1
    ext w
    simp [mulChart, div_eq_mul_inv, mul_comm]
  have hg := hd.comp hb
  rw [finite_pullback x.1 N hN hf hg he, hs.2.2.2.1,
    S08J.chg_shift hg, chg_comp 2 (conf_mul_deleted hs.1) hg]
  apply congrArg (fun k => shift k (-(Real.log (mass 2 h).toReal / 2)))
  apply S03S2.chg_congr'
  intro w _
  dsimp [mulChart]
  exact mul_div_cancel₀ (b w) hs.1

#print axioms finite_pullback
#print axioms state_pullback
end CriticalFK.P903
