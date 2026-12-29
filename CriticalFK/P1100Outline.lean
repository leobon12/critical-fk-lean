import CriticalFK.P1023Plan
import CriticalFK.P38LimitRegularity
import CriticalFK.P38LimitSupport

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1100
open ST3

def LimitExists : Prop := S43.U6_1a → P801.StableDiskCouplings →
  ∃ ν : ProbabilityMeasure LoopCollection, S43.IsWholePlaneNestedCLE4 ν

def LimitCouplings : Prop := S43.U6_1a → P801.StableDiskCouplings →
  ∀ ν : ProbabilityMeasure LoopCollection, S43.IsWholePlaneNestedCLE4 ν →
    P801.CanonicalLocalCoupling ν

def LimitSupport : Prop := S43.U6_1a → P801.StableDiskCouplings →
  ∀ ν : ProbabilityMeasure LoopCollection, S43.IsWholePlaneNestedCLE4 ν →
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), P38.PlaneSupported Γ

def LimitNonempty : Prop := S43.U6_1a → P801.StableDiskCouplings →
  ∀ ν : ProbabilityMeasure LoopCollection, S43.IsWholePlaneNestedCLE4 ν →
    P801.CanonicalLocalCoupling ν →
      ∀ᵐ Γ ∂(ν : Measure LoopCollection), Nonempty (Occurrence Γ)

theorem localCoupling_of_canonical (h : S43.U6_1a)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    (hc : P801.CanonicalLocalCoupling ν) : S43.WholePlaneLocalCoupling := by
  intro μ hμ r ε hr hε
  rw [P38.s43_wholePlane_law_unique hμ hν]
  obtain ⟨R₀, hR₀, hR⟩ := hc r ε hr hε
  refine ⟨R₀, hR₀, ?_⟩
  intro R hRR νR hνR
  have hd := P38.roundWindow_boundedDisk (lt_of_lt_of_le hR₀ hRR)
  have he := P38.s43_disk_law_unique hνR (P38.s43DiskLaw_spec h hd)
  obtain ⟨P, hl, hr', hb⟩ := hR R hRR
  exact ⟨P, by rw [he]; exact hl, hr', hb⟩

theorem Gap1_of_outline (he : LimitExists) (hc : LimitCouplings)
    (hp : LimitSupport) (hn : LimitNonempty) : P1023.Gap1 := by
  intro h hd
  obtain ⟨ν, hν⟩ := he h hd
  have hcouple := hc h hd ν hν
  have hsupp := hp h hd ν hν
  exact ⟨ν, ⟨hν, P38.wholePlane_simpleDisjoint_of_local h
    (localCoupling_of_canonical h hν hcouple) hν hsupp,
    hn h hd ν hν hcouple⟩, hcouple, hsupp⟩

#print axioms Gap1_of_outline
end CriticalFK.P1100
