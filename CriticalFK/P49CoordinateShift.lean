import CriticalFK.P49StateGiry
import CriticalFK.P11PoleCharts
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N25_2Plane

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P49
open ST2 S01

theorem fieldTransform_shift {q : ℝ} {f : Sphere ≃ₜ Sphere} {k h : PlaneField}
    (ht : FieldTransform q f k h) (c : ℝ) :
    FieldTransform q f (shift k c) (shift h c) := by
  intro U V ψ hc he
  have hb : ContinuousOn (fun z => q * Real.log ‖deriv ψ z‖) (points V) := by
    have hh := (hc.corr_cont 2).const_mul (q / 2)
    convert hh using 1
    ext z
    simp only [MoT.corr, MoT.Q, QuantumZipper.Qc]
    ring
  have hk := P11.pullAdd_of_relation hc hb (ht U V ψ hc he)
  obtain ⟨P, hs, hv, hi, hj⟩ :=
    Lib.N4_6FieldCompose.pullAdd_rule hc.diff hc.inj hc.maps hb
  intro φ
  refine ⟨P φ, hs φ, hj φ, ?_⟩
  rw [Lib.N25_2.restrictField_shift, Lib.N25_2.restrictField_shift,
    Lib.N21_2.shift_apply_window, Lib.N21_2.shift_apply_window, hk, hv]
  have hm : mass (P φ) = mass φ := by
    simpa only [one_mul, mass] using hi (fun _ => 1) φ
  rw [hm]
  ring

def shiftScalar (q : ℝ) (H : HMinusOne) (c : ℝ) : HMinusOne :=
  scalarize q (shift (localField q H) c)

theorem shiftScalar_spec (q : ℝ) (H : HMinusOne) (c : ℝ) :
    localField q (shiftScalar q H c) = shift (localField q H) c :=
  scalarize_spec _ _ (P11.localField_shift q H c)

theorem scalarize_localField (q : ℝ) (H : HMinusOne) : scalarize q (localField q H) = H :=
  P11.localField_injective q (scalarize_spec q _ ⟨H, rfl⟩)

theorem recoordinate_shiftScalar (q : ℝ) (H : HMinusOne) (c : ℝ)
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) :
    shiftScalar q (recoordinate q H f) c = recoordinate q (shiftScalar q H c) f := by
  apply recoordinate_unique q _ f hf
  rw [shiftScalar_spec, shiftScalar_spec]
  exact fieldTransform_shift (recoordinate_spec q H f hf) c

theorem scalarize_shift_recoordinate (q : ℝ) {h : PlaneField}
    (hh : ∃ H, localField q H = h) (c : ℝ) (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) :
    scalarize q (shift (localField q (recoordinate q (scalarize q h) f)) c) =
      recoordinate q (scalarize q (shift h c)) f := by
  have he := recoordinate_shiftScalar q (scalarize q h) c f hf
  simpa only [shiftScalar, scalarize_spec q h hh] using he

end CriticalFK.P49
