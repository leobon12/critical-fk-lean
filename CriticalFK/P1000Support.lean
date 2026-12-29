import CriticalFK.P1000Outline
import CriticalFK.P609Nst
import CriticalFK.P607Mark
import CriticalFK.P610Meas

/-! The root and every recentered cell have simple disjoint half-plane
loops. Area marking preserves this event, even without Borelness of its
uncountable geometric definition. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1000
open S49 ST3 P719

def Geometry (R : Reader) (x : S44.Duo) : Prop :=
  (R.disk x).IsSimpleDisjoint ∧
    ∀ i : Occurrence (R.disk x), (occurrenceLoop i).trace ⊆ half

theorem geometry_root {R : Reader} (hR : Reads R) :
    ∀ᵐ x ∂S44.duoLaw, Geometry R x := by
  filter_upwards [hR.split, hR.inside] with x hx hi
  exact ⟨(hx .left [] ⟨0, x, id⟩ rfl).1, hi⟩

theorem geometry_dil {R : Reader} (hR : Reads R)
    (x : S44.Duo) (a : ℝ) (ha : 0 < a) (hx : Geometry R x) :
    Geometry R (P467.dd a x) := by
  obtain ⟨e, he⟩ := (hR.dil x a ha).1
  refine ⟨⟨fun i => (he i).1, ?_⟩, ?_⟩
  · intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun hij' => hij (e.injective (Subtype.ext hij'))
    have hd := hx.1.2 _ _ hne
    rw [(he i).2.2, (he j).2.2] at hd
    exact (Set.disjoint_image_iff (P609.dil_inj ha)).1 hd
  · intro i z hz
    have him : dilation a z ∈ half := hx.2 (e i).1 ((he i).2.2 ▸ mem_image_of_mem _ hz)
    have hi := (P609.gd_dil (inv_pos.2 ha)).maps him
    have hc : dilation a⁻¹ (dilation a z) = z := by
      change (dilation a⁻¹ ∘ dilation a) z = z
      rw [P609.dil_comp, inv_mul_cancel₀ ha.ne', P609.dil_one]
      rfl
    rwa [hc] at hi

theorem goodSupport : GoodSupport := by
  intro c1 c2 R hR
  have hr := geometry_root hR
  have hc := P626.cells_inherit c1 c2 (geometry_dil hR) hr
  constructor
  · filter_upwards [P607.mark_in_half, P607.ae_mark hr] with p hp hg
    exact ⟨hp, hg⟩
  · intro s σ hσ
    have hm := (P610.free_measurable c1 c2 s hσ).1
    filter_upwards [ae_restrict_of_ae (P607.ae_mark hc), ae_restrict_mem₀ hm]
      with p hp hAt
    obtain ⟨v, hv, z, hz, he⟩ := hAt
    have hm : Function.invFunOn (localCoord v.chart) H p.2 = z := by
      rw [← he]
      exact (P468.cell_charted hv).conf.inj.leftInvOn_invFunOn hz
    change Good R (content s σ (p.1, p.2))
    rw [P610.content_fiber hv, hm]
    exact ⟨hz, hp s σ v hv⟩

end CriticalFK.P1000
#print axioms CriticalFK.P1000.goodSupport
