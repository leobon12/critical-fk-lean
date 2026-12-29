import CriticalFK.P209Pole
import CriticalFK.P202SideLaw
import CriticalFK.P223Model

/-! P223: what holds almost surely for the constant-mean field in the windows of a class holds almost surely on all
sides of all walls (from `P209.side_transfer`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P223
open S10 P209 P202

variable {G : (V : Window) → ℝ → Fld V → Prop} {𝒱 : Window → Prop}

/-- The property on one side of a wall. -/
def SideAt (G : (V : Window) → ℝ → Fld V → Prop) (s : Side) (W : Wall) (k : PlaneField) : Prop :=
  G (sideWindow W s) (W.datum s) (restrictField (sideWindow W s) k)

theorem ae_sides (hb : U6_1b) (p : Bool) (s : Side)
    (hdir : ∀ W : Wall, W.Valid → pole ∉ W.loop.trace → 𝒱 (sideWindow W s))
    (hm : MeasurableSet {y : Window × ℝ × PlaneField | G y.1 y.2.1 (restrictField y.1 y.2.2)})
    (hG : ∀ V, 𝒱 V → ∀ c, ∀ᵐ T ∂gffLaw V (fun _ => c), G V c T) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), pole ∉ x.2.loop.trace →
      SideAt G s x.2 (liftAtWall x.1.1 x.2) := by
  let S : Set (Window × ℝ × PlaneField) := {y | G y.1 y.2.1 (restrictField y.1 y.2.2)}
  let r : Wall × PlaneField → Window × ℝ × PlaneField := fun x => (sw s x.1, x.1.datum s, x.2)
  let R : Set (Wall × PlaneField) := r ⁻¹' S
  have hR : MeasurableSet R := by
    have h : Measurable r := ((measurable_sw s).comp measurable_fst).prodMk
      (((P202.measurable_datum s).comp measurable_fst).prodMk measurable_snd)
    exact h hm
  have hsw : ∀ W : Wall, W.Valid → ∀ k : PlaneField, (W, k) ∈ R ↔
      SideAt G s W k := fun W hW k => by
    show (sw s W, W.datum s, k) ∈ S ↔ _
    rw [sw_eq hW]
    exact Iff.rfl
  have h := side_transfer hb p s hR fun W hW hp Q _ hQ => by
    have h1 := hG _ (hdir W hW hp) (W.datum s)
    rw [← hQ] at h1
    filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h1] with k hk
    exact (hsw W hW k).2 hk
  filter_upwards [h, ae_valid hb p] with x hx hv hp
  exact (hsw x.2 hv.1 _).1 (hx hp)

end CriticalFK.P223
