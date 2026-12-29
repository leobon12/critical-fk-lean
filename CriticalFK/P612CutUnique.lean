import CriticalFK.S49Statements2
import CriticalFK.P612SphereRim
import CriticalFK.P612RootIntegral
import CriticalFK.P612FiberIntegral
import CriticalFK.P612CountKernel

/-! P612: uniqueness of the full cut law in the disk and on the sphere. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S49 ST3

local instance : PolishSpace LoopCollection := collection_polish
local instance : StandardBorelSpace LoopCollection := inferInstance
local instance : PolishSpace Loop := loop_polish
local instance : StandardBorelSpace Loop := inferInstance
local instance (W : Window) : StandardBorelSpace (Fld W) :=
  LQGMetric.standardBorelSpace_distOn W

theorem cutLaw_unique_of_root_map {W : Window} {ρ : Sph}
    (hW : (W = pWin ∧ ρ = pt 1) ∨ (W = deletedPlane ∧ ρ = pole))
    {M : Measure (Fld W)} {ν : Measure LoopCollection} {N : Set (LoopCollection × Loop)}
    {J J' : Measure (Rec W)}
    (H : CutLaw W ρ M ν N J) (H' : CutLaw W ρ M ν N J')
    (he : J.map (fun r => (r.1, r.2.1)) = J'.map (fun r => (r.1, r.2.1))) : J = J' := by
  apply measure_eq_of_ae_inj
    (G := fun r : Rec W => LoopHole W ρ r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core)
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (fun p q hp hq heq => ?_) H.valid H'.valid he
  have hbase := congrArg (fun z : ((Fld W × LoopCollection) × Loop) × ℂ => z.1) heq
  have hroot := congrArg (fun z : ((Fld W × LoopCollection) × Loop) × ℂ => z.2) heq
  change p.1 = q.1 at hbase
  change p.2.1 = q.2.1 at hroot
  have hq' : LoopHole W ρ p.1.1.1 p.1.1.2 p.1.2 p.2.1 q.rim q.core := by
    rwa [hbase, hroot]
  exact Prod.ext hbase (Prod.ext hroot (window_cut_unique_at_root hW hp hq'))

theorem Cut_unique_of : S49.Cut_unique := by
  intro W ρ hW M ν N J J' hM hν H H'
  letI := hM
  letI := hν
  have hsf : SFinite (J.map Prod.fst) := by
    rw [H.base]
    exact count_base_sfinite M ν H.count
  letI := hsf
  apply cutLaw_unique_of_root_map hW H H'
  apply Measure.ext_of_lintegral
  intro G hG
  have hm : Measurable (fun r : Rec W => (r.1, r.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [lintegral_map hG hm, lintegral_map hG hm,
    H.uniform G hG, H'.uniform G hG]
  apply lintegral_eq_of_ae_fibers (u := Prod.fst) measurable_fst H.valid H'.valid
  · intro r r' hr hr' he
    exact root_integral_eq (hW.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hr hr' he hG
  · exact H.base.trans H'.base.symm

end CriticalFK.P612
