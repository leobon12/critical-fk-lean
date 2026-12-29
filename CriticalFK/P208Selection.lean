import CriticalFK.P208Checks
import CriticalFK.P208Enumeration
import CriticalFK.P208Conditional

noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.P208
open S10

/-- Removing later repetitions meets the strengthened selector contract without
changing the physical system. -/
theorem wallMapSpec_clean_of_original (hb : S10.U6_1b) (p : Bool)
    {F : AuxiliaryField → WallSystem} (hF : OriginalWallMapSpec p F) :
    WallMapSpec p (fun J => cleanSystem (F J)) := by
  refine ⟨cleanSystem_measurable.comp hF.1, ?_, ?_⟩
  · filter_upwards [(hb p).1.2.2.1, hF.2] with x hx hsame
    exact sameSystem_trans hsame (sameSystem_clean hx.1 hsame)
  · let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
    filter_upwards [conditional_valid_same_of_graph hb p hF.2] with J hJ
    obtain ⟨S, hS, hsame⟩ := hJ.exists
    exact cleanSystem_valid hS hsame

/-- The repair adds no existence obligation beyond measurable determination. -/
theorem exists_wallMapSpec_iff_original (hb : S10.U6_1b) (p : Bool) :
    (∃ F, WallMapSpec p F) ↔ ∃ F, OriginalWallMapSpec p F := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F, hF.1, hF.2.1⟩
  · rintro ⟨F, hF⟩
    exact ⟨_, wallMapSpec_clean_of_original hb p hF⟩

/-- Existential form of the precise remaining determination obligation. -/
theorem U6_1h_iff_exists_original (hb : S10.U6_1b) :
    S10.U6_1h ↔ ∀ p : Bool, ∃ F, OriginalWallMapSpec p F := by
  rw [U6_1h_iff_wallMapSpec hb]
  constructor
  · intro h p
    exact (exists_wallMapSpec_iff_original hb p).mp ⟨_, h p⟩
  · intro h p
    exact Classical.epsilon_spec ((exists_wallMapSpec_iff_original hb p).mpr (h p))

/-- The repaired specification directly supplies the admissibility conjunct. -/
theorem P6_1_validity_of (hh : S10.U6_1h) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ p : Bool, ValidSystem p (walls p J) := by
  filter_upwards [(hh false).1.2.2, (hh true).1.2.2] with J hfalse htrue
  intro p
  cases p <;> assumption

end CriticalFK.P208
