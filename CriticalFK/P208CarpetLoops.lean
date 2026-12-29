import CriticalFK.P208CarpetCount
import CriticalFK.P209Names

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open S10 P202 P209

/-- The counted loop lies in the interior part of the closed carpet. -/
def carpetLoopEvent (U : Window) (A : Layer) : Set Wall :=
  {W | W.loop.trace ⊆ pt '' (A.trace ∩ points U)}

/-- Countably many fixed compact tests detect containment in a carpet.
This also holds for junk walls and arbitrary closed layers. -/
theorem carpetLoopEvent_iff (U : Window) (A : Layer) (W : Wall) :
    W ∈ carpetLoopEvent U A ↔ W.loop.trace ⊆ onSphere U ∧
      ∀ F : Finset (ℕ × ℕ), kb F ⊆ points (P201.off U A) →
        W.loop.trace ⊆ onSphere (oc F) := by
  constructor
  · intro h
    refine ⟨h.trans (image_mono inter_subset_right), ?_⟩
    intro F hF x hx
    obtain ⟨z, ⟨hzA, hzU⟩, rfl⟩ := h hx
    exact ⟨z, fun hz => (hF hz).2 hzA, rfl⟩
  · rintro ⟨hU, hC⟩ x hx
    obtain ⟨z, hzU, rfl⟩ := hU hx
    refine ⟨z, ⟨?_, hzU⟩, rfl⟩
    by_contra hzA
    obtain ⟨F, hzF, hF⟩ := exists_fb (isCompact_singleton (x := z))
      (P201.off U A).isOpen (singleton_subset_iff.2 ⟨hzU, hzA⟩)
    obtain ⟨w, hw, he⟩ := hC F hF hx
    have he' : w = z := OnePoint.coe_injective he
    exact (he' ▸ hw) (fb_sub_kb F (hzF rfl))

/-- The carpet/loop incidence event is jointly measurable, through the
countable compact tests, including the convention at infinity. -/
theorem measurable_carpetLoopEvent (U : Window) :
    MeasurableSet {x : Layer × Wall | x.2 ∈ carpetLoopEvent U x.1} := by
  have hm : Measurable (P201.off U) := by
    have he : P201.off U = fun A => P202.offL U A := by
      funext A
      apply TopologicalSpace.Opens.ext
      exact (P202.points_offL U A).symm
    rw [he]
    exact P202.measurable_offL.comp (measurable_const.prodMk measurable_id)
  have he : {x : Layer × Wall | x.2 ∈ carpetLoopEvent U x.1} =
      Prod.snd ⁻¹' {W : Wall | W.loop.trace ⊆ onSphere U} ∩
      ⋂ F : Finset (ℕ × ℕ),
        ({x : Layer × Wall | kb F ⊆ points (P201.off U x.1)}ᶜ ∪
          Prod.snd ⁻¹' {W : Wall | W.loop.trace ⊆ onSphere (oc F)}) := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter,
      mem_union, mem_compl_iff, carpetLoopEvent_iff, imp_iff_not_or]
  rw [he]
  refine (measurable_snd (measurableSet_inside U)).inter
    (MeasurableSet.iInter fun F => ?_)
  exact (measurable_fst (hm (MoT.S05M2.meas_sub
    (isCompact_kb F)))).compl.union (measurable_snd (measurableSet_inside (oc F)))

theorem measurableSet_carpetLoopEvent (U : Window) (A : Layer) :
    MeasurableSet (carpetLoopEvent U A) :=
  (measurable_carpetLoopEvent U).preimage (measurable_const.prodMk measurable_id)

/-- Counting loops supported on the revealed carpet does not bias its
full Gaussian field prescription. The hypotheses are the countably many
local intensity identities, before a carpet is selected. -/
theorem fibre_carpet_loop_count_constant {U : Window} (hU : ZBAdmissible U)
    (hne : (points U).Nonempty) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    (K : Kernel (Fld U) Wall)
    (hfin : ∀ᵐ T ∂P.map Prod.fst, K T univ < ∞)
    (hlocal : ∀ F : Finset (ℕ × ℕ), ∃ C : Window, C ≤ U ∧
      Disjoint (points C) (points (fb F)) ∧
      ∃ L : Kernel (Fld C) Wall, ∀ᵐ T ∂P.map Prod.fst,
        (K.restrict (measurableSet_inside (oc F))) T = L (restrictField C T)) :
    ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure Wall, IsFiniteMeasure ν ∧
      ∀ᵐ T ∂fibre U P A, (K.restrict (measurableSet_carpetLoopEvent U A)) T = ν := by
  have := P206.wall_standardBorel
  exact fibre_carpet_count_constant hU hne hP K hfin
    (carpetLoopEvent U) (measurableSet_carpetLoopEvent U)
    (fun F => {W : Wall | W.loop.trace ⊆ onSphere (oc F)})
    (fun F => measurableSet_inside (oc F))
    (fun A F hF W hW => (carpetLoopEvent_iff U A W).1 hW |>.2 F hF) hlocal

end CriticalFK.P208
