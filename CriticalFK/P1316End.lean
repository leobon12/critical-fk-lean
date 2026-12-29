import CriticalFK.P1246Plan
import CriticalFK.P1316Kernel

/-! P1316: construct a countably generated union record from fresh directions. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1316
open S10 P801 P1065 P1180 P1208

theorem union_of_fresh {d : Overlap} {P : Measure d.Ω} {ℛ : MeasurableSpace d.Ω}
    {g : d.Ω → PlaneField} {v : d.Ω → ℂ → ℝ} (H : IsMeeting d P ℛ g v)
    (F : FreshOn (mΩ := d.mΩ) (d.child ⊔ ℛ) P d.K d.G (fun ω => d.childOpen ω ⊓ d.V ω)) :
    ∃ (𝒰 : MeasurableSpace d.Ω) (g' : d.Ω → PlaneField) (v' : d.Ω → ℂ → ℝ),
      P1246.IsUnion d P ℛ 𝒰 g' v' := by
  let : MeasurableSpace d.Ω := d.mΩ
  have := H.isBase.probability
  obtain ⟨g', hg', -, hc⟩ := F.exists_mean
  let 𝒰 := (d.child ⊔ ℛ) ⊔ MeasurableSpace.comap g' inferInstance
  let : MeasurableSpace d.Ω := d.mΩ
  have hle : 𝒰 ≤ d.mΩ := sup_le F.le (hg'.mono F.recd_le' le_rfl).comap_le
  have hrec : 𝒰 ≤ recd (d.child ⊔ ℛ) d.K (fun ω => d.childOpen ω ⊓ d.V ω) :=
    sup_le le_sup_left hg'.comap_le
  refine ⟨𝒰, g', dens g' (fun ω => d.childOpen ω ⊓ d.V ω), ?_⟩
  refine ⟨le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, ?_, ?_, ?_⟩
  · let : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    exact (H.isBase.child_generated.sup H.generated).sup (.comap g')
  · refine ⟨hle, F.hK, (comap_measurable g').mono le_sup_right le_rfl,
      F.hW.mono le_sup_left le_rfl, (le_sup_left : d.child ⊔ ℛ ≤ 𝒰) _ F.hG, ae_of_all _ (fun _ _ => le_top), ?_⟩
    intro E hE hEG φ
    simpa only [one_mul, one_pow] using hc E (hrec _ hE) hEG φ 1
  · filter_upwards [F.harmonic (hg'.mono F.recd_le' le_rfl) hc] with ω hω hG
    exact dens_spec (hω hG)

end CriticalFK.P1316
