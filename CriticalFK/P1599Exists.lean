import CriticalFK.P1599Glue
import CriticalFK.I01StatementsActualFamilies

/-! P1599: the existence statements from ONE supply of extractions (`WholeSupply`, `AllSizes`): the raw extraction and the
countable family, both over the shared law of the input (K33). Neither the identification of the limit of a primary
extraction (`P538.Gap3`), nor the neutral embedding of a given extraction (`P538.Gap4`), nor `P599.Gap7` is used. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1599
open I01 P557

/-- One supply for all positive sizes over a shared law. -/
theorem supply_all (h1 : WholeSupply) (h4 : AllSizes) :
    ∃ (Λ : Measure SurfaceInput) (J : ℝ → Measure FullStage), IsSharedInput Λ ∧ Supply Λ J univ := by
  obtain ⟨Λ,J₀,hJ₀,he⟩ := h1
  obtain ⟨J,hJ,-⟩ := h4 Λ J₀ hJ₀
  exact ⟨Λ,J,⟨⟨J₀,hJ₀⟩,he⟩,hJ⟩

/-- **The raw extraction with convergent lengths**, pp. 124--128. -/
theorem rawSurfaceExtractionExists_of (h1 : WholeSupply) (h4 : AllSizes) (hR : RawDecoratedRecoupling) :
    RawSurfaceExtractionExists := by
  obtain ⟨Λ,J,hΛ,hJ⟩ := supply_all h1 h4
  intro P unit hP hlim hu
  obtain ⟨Ω,m,-,y,r,hr,-,hy,hs,-⟩ := hJ P 0 (fun j => ⟨hP j,mem_univ _⟩) hlim
  obtain ⟨Ω',m',z,t,ht,hz,hst,hel,hi⟩ :=
    hR Ω y hy.raw (unit ∘ r) (fun j => hu (r j)) (fun _ => ∅) fun _ => MeasurableSet.empty
  refine ⟨Ω',m',z,r ∘ t,hr.comp ht,?_,hz,hel,?_⟩
  · rw [hst.1,hs]; rfl
  · rw [hi,show inputLaw y = Λ from hy.law]; exact hΛ

/-- **Countably many extractions over one input**, pp. 134, 159, for sequences of sizes and of units. -/
theorem surfaceFamilyExists_of (h1 : WholeSupply) (h4 : AllSizes) (hR : FamilyRecoupling) : SurfaceFamilyExists := by
  obtain ⟨Λ,J,hΛ,hJ⟩ := supply_all h1 h4
  intro P T hP
  obtain ⟨Ω,m,hb,y,r,hr,hy,hyi,hys⟩ := glue (Λ := Λ) P (fun e j => sizeLaw J (P e j)) fun e R hR N => by
    obtain ⟨Ω,m,hb,y,r,hr,h0,hy,hs,hl⟩ := hJ (P e ∘ R) N (fun j => ⟨(hP e).1 _,mem_univ _⟩)
      ((hP e).2.1.comp hR.tendsto_atTop)
    exact ⟨Ω,m,hb,y,r,hr,h0,hy,hs,fun j => by rw [chart_of_stage hy.raw,hl]; rfl⟩
  obtain ⟨Ω',m',z,s,hb',hs,hz,hzi,hzs⟩ := hR Ω y (fun e => (T e).restrict r) hy fun e a j => (hP e).2.2 a (r j)
  refine ⟨Ω',m',hb' hb,z,r ∘ s,hr.comp hs,hz,fun e => ⟨funext fun j => ?_,?_⟩⟩
  · exact (hzs e j).1.trans (hys e (s j)).1
  · rw [hzi e,hyi e]; exact hΛ

end CriticalFK.P1599
#print axioms CriticalFK.P1599.rawSurfaceExtractionExists_of
#print axioms CriticalFK.P1599.surfaceFamilyExists_of
