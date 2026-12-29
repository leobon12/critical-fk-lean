import CriticalFK.P612Rims
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P612: uniqueness of a cut law once its joint base/root marginal is fixed. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S49 ST3

local instance : PolishSpace LoopCollection := collection_polish
local instance : StandardBorelSpace LoopCollection := inferInstance
local instance : PolishSpace Loop := loop_polish
local instance : StandardBorelSpace Loop := inferInstance
local instance (W : Window) : StandardBorelSpace (Fld W) :=
  LQGMetric.standardBorelSpace_distOn W

/-- No finiteness assumption is needed for a law supported on a functional graph. -/
theorem measure_eq_of_ae_inj {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] {G : Ω → Prop} {u : Ω → X}
    (hu : Measurable u) (hi : ∀ p q, G p → G q → u p = u q → p = q)
    {P Q : Measure Ω} (hP : ∀ᵐ p ∂P, G p) (hQ : ∀ᵐ p ∂Q, G p)
    (h : P.map u = Q.map u) : P = Q := by
  have key (P Q : Measure Ω) (hP : ∀ᵐ p ∂P, G p) (hQ : ∀ᵐ p ∂Q, G p)
      (h : P.map u = Q.map u) : P ≤ Q := by
    obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
    have hN (p : Ω) (hp : p ∈ Nᶜ) : G p := by
      by_contra hn; exact hp (hNs hn)
    refine Measure.le_iff.2 fun B hB => ?_
    have hinj : InjOn u (B ∩ Nᶜ) := fun p hp q hq hpq =>
      hi p q (hN p hp.2) (hN q hq.2) hpq
    have hC : MeasurableSet (u '' (B ∩ Nᶜ)) :=
      (hB.inter hNm.compl).image_of_measurable_injOn hu hinj
    calc
      P B ≤ P (B ∩ Nᶜ) + P N := (measure_mono fun p hp => by
        by_cases hn : p ∈ N
        · exact Or.inr hn
        · exact Or.inl ⟨hp, hn⟩).trans (measure_union_le _ _)
      _ = P (B ∩ Nᶜ) := by rw [hN0, add_zero]
      _ ≤ P (u ⁻¹' (u '' (B ∩ Nᶜ))) := measure_mono (subset_preimage_image _ _)
      _ = Q (u ⁻¹' (u '' (B ∩ Nᶜ))) := by
        rw [← Measure.map_apply hu hC, h, Measure.map_apply hu hC]
      _ ≤ Q B := by
        refine measure_mono_ae ?_
        filter_upwards [hQ] with p hp hpC
        obtain ⟨q, hq, hqp⟩ := hpC
        exact hi q p (hN q hq.2) hp hqp ▸ hq.1
  exact le_antisymm (key P Q hP hQ h) (key Q P hQ hP h.symm)

theorem disk_cutLaw_unique_of_root_map
    {M : Measure PField} {ν : Measure LoopCollection} {N : Set (LoopCollection × Loop)}
    {J J' : Measure (Rec pWin)}
    (H : CutLaw pWin (pt 1) M ν N J) (H' : CutLaw pWin (pt 1) M ν N J')
    (he : J.map (fun r => (r.1, r.2.1)) = J'.map (fun r => (r.1, r.2.1))) : J = J' := by
  apply measure_eq_of_ae_inj
    (G := fun r : Rec pWin => LoopHole pWin (pt 1)
      r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core)
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (fun p q hp hq heq => ?_) H.valid H'.valid he
  have hbase := congrArg (fun z : ((PField × LoopCollection) × Loop) × ℂ => z.1) heq
  have hroot := congrArg (fun z : ((PField × LoopCollection) × Loop) × ℂ => z.2) heq
  change p.1 = q.1 at hbase
  change p.2.1 = q.2.1 at hroot
  have hq' : LoopHole pWin (pt 1) p.1.1.1 p.1.1.2 p.1.2 p.2.1 q.rim q.core := by
    rwa [hbase, hroot]
  exact Prod.ext hbase (Prod.ext hroot (cut_unique_at_root hp hq'))

end CriticalFK.P612
