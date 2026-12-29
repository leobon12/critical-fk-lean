import CriticalFK.P613Band
import Mathlib.Topology.Piecewise

/-! P613: pasting two comparisons across a removable Jordan seam. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613

structure SplitDomain (D J A K B H : Set ℂ) : Prop where
  open_domain : IsOpen D
  open_inside : IsOpen J
  open_outer : IsOpen A
  open_band : IsOpen B
  frontier : frontier J = K
  outer : D ∩ Jᶜ = A ∪ K
  inner : D ∩ J = B
  hole : H ⊆ J

namespace SplitDomain
variable {D J A K B H : Set ℂ} (S : SplitDomain D J A K B H)
include S

theorem cover : D = A ∪ K ∪ B := by
  rw [← S.outer, ← S.inner, ← inter_union_distrib_left, compl_union_self, inter_univ]

theorem outer_mem {z : ℂ} (hz : z ∈ A ∪ K) : z ∈ D ∧ z ∉ J :=
  (show z ∈ D ∩ Jᶜ from S.outer.symm ▸ hz)

theorem inner_mem {z : ℂ} (hz : z ∈ B) : z ∈ D ∧ z ∈ J :=
  (show z ∈ D ∩ J from S.inner.symm ▸ hz)

theorem inside_mem {z : ℂ} (hz : z ∈ D ∪ H) (hj : z ∈ J) : z ∈ B ∪ H := by
  rcases hz with hz | hz
  · exact Or.inl (S.inner ▸ ⟨hz, hj⟩)
  · exact Or.inr hz

theorem outside_mem {z : ℂ} (hz : z ∈ D ∪ H) (hj : z ∉ J) : z ∈ A ∪ K := by
  rcases hz with hz | hz
  · exact S.outer ▸ ⟨hz, hj⟩
  · exact (hj (S.hole hz)).elim

end SplitDomain

def seamGlue (J : Set ℂ) (f g : ℂ → ℂ) : ℂ → ℂ := J.piecewise f g

theorem seamGlue_inner {D J A K B H : Set ℂ} (S : SplitDomain D J A K B H)
    {f g : ℂ → ℂ} : EqOn (seamGlue J f g) f (B ∪ H) := by
  intro z hz
  exact piecewise_eq_of_mem J f g (hz.elim (fun h => (S.inner_mem h).2) (fun h => S.hole h))

theorem seamGlue_outer {D J A K B H : Set ℂ} (S : SplitDomain D J A K B H)
    {f g : ℂ → ℂ} : EqOn (seamGlue J f g) g (A ∪ K) := by
  intro z hz
  exact piecewise_eq_of_notMem J f g (S.outer_mem hz).2

theorem seamGlue_cont {D J A K B H : Set ℂ} (S : SplitDomain D J A K B H)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (B ∪ K ∪ H)) (hg : ContinuousOn g (A ∪ K))
    (he : EqOn f g K) : ContinuousOn (seamGlue J f g) (D ∪ H) := by
  apply ContinuousOn.piecewise
  · intro z hz; exact he (S.frontier ▸ hz.2)
  · apply hf.mono
    rintro z ⟨hz, hj⟩
    rw [closure_eq_self_union_frontier, S.frontier] at hj
    rcases hj with hj | hj
    · rcases S.inside_mem hz hj with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (Or.inr hj)
  · apply hg.mono
    rintro z ⟨hz, hj⟩
    rw [S.open_inside.isClosed_compl.closure_eq] at hj
    exact S.outside_mem hz hj

theorem seamGlue_band {D J A K B H D' J' A' K' B' H' : Set ℂ}
    (S : SplitDomain D J A K B H) (S' : SplitDomain D' J' A' K' B' H')
    {f g : ℂ → ℂ} (hf : BandMap B K H B' K' H' f) (hg : SideMap A K A' K' g)
    (he : EqOn f g K) (hrem : S41.PairRem univ K K') :
    BandMap D K H D' K' H' (seamGlue J f g) := by
  let T := seamGlue J f g
  have hti : EqOn T f (B ∪ H) := seamGlue_inner S
  have hto : EqOn T g (A ∪ K) := seamGlue_outer S
  have hfc : MapsTo f (B ∪ H) J' := by
    rintro z (hz | hz)
    · exact (S'.inner_mem (hf.image ▸ mem_image_of_mem f hz)).2
    · exact S'.hole (hf.hole ▸ mem_image_of_mem f hz)
  have hgc : MapsTo g (A ∪ K) J'ᶜ := by
    rintro z (hz | hz)
    · exact (S'.outer_mem (Or.inl (hg.image ▸ mem_image_of_mem g hz))).2
    · exact (S'.outer_mem (Or.inr (hg.edge ▸ mem_image_of_mem g hz))).2
  have hc : ContinuousOn T (D ∪ H) := seamGlue_cont S hf.cont hg.cont he
  have hi : InjOn T (D ∪ H) := by
    intro z hz w hw heq
    by_cases hzJ : z ∈ J <;> by_cases hwJ : w ∈ J
    · have hzi := S.inside_mem hz hzJ
      have hwi := S.inside_mem hw hwJ
      rw [hti hzi, hti hwi] at heq
      exact hf.inj (hzi.elim (fun h => Or.inl (Or.inl h)) Or.inr)
        (hwi.elim (fun h => Or.inl (Or.inl h)) Or.inr) heq
    · have hzi := S.inside_mem hz hzJ
      have hwo := S.outside_mem hw hwJ
      rw [hti hzi, hto hwo] at heq
      exact ((hgc hwo) (heq ▸ hfc hzi)).elim
    · have hzo := S.outside_mem hz hzJ
      have hwi := S.inside_mem hw hwJ
      rw [hto hzo, hti hwi] at heq
      exact ((hgc hzo) (heq.symm ▸ hfc hwi)).elim
    · have hzo := S.outside_mem hz hzJ
      have hwo := S.outside_mem hw hwJ
      rw [hto hzo, hto hwo] at heq
      exact hg.inj hzo hwo heq
  have himA : T '' A = A' := (image_congr (hto.mono subset_union_left)).trans hg.image
  have himK : T '' K = K' := (image_congr (hto.mono subset_union_right)).trans hg.edge
  have himB : T '' B = B' := (image_congr (hti.mono subset_union_left)).trans hf.image
  have himH : T '' H = H' := (image_congr (hti.mono subset_union_right)).trans hf.hole
  have himD : T '' D = D' := by rw [S.cover, image_union, image_union, himA, himK, himB, ← S'.cover]
  have hdA : DifferentiableOn ℂ T A := hg.hol.congr (hto.mono subset_union_left)
  have hdB : DifferentiableOn ℂ T B := hf.hol.congr (hti.mono subset_union_left)
  have hd : DifferentiableOn ℂ T D := by
    apply hrem D (subset_univ _) S.open_domain T (hc.mono subset_union_left) (hi.mono subset_union_left)
    · exact fun z hz => himK ▸ mem_image_of_mem T hz.2
    · intro z hz
      have hcover := S.cover ▸ hz.1
      rcases hcover with (hzA | hzK) | hzB
      · exact (hdA.differentiableAt (S.open_outer.mem_nhds hzA)).differentiableWithinAt
      · exact (hz.2 hzK).elim
      · exact (hdB.differentiableAt (S.open_band.mem_nhds hzB)).differentiableWithinAt
  have heD : D ∪ K ∪ H = D ∪ H := by
    have hDK : D ∪ K = D := union_eq_left.mpr (fun z hz => (S.outer_mem (Or.inr hz)).1)
    rw [hDK]
  exact ⟨hd, heD.symm ▸ hc, heD.symm ▸ hi, himD, himK, himH⟩

#print axioms seamGlue_band
end CriticalFK.P613
