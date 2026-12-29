import CriticalFK.P208Systems
import CriticalFK.S10StatementsWalls

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P208
open S10

/-- Disintegration transfers the complete sample event without assuming it is Borel. -/
theorem conditional_valid_same_of_graph (hb : S10.U6_1b) (p : Bool)
    {F : AuxiliaryField → WallSystem}
    (hF : ∀ᵐ x ∂preliminaryLaw p, SameSystem x.2 (F x.1)) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ S ∂wallKernel p J,
      ValidSystem p S ∧ SameSystem S (F J) := by
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  apply Measure.ae_ae_of_ae_compProd (p := fun x => ValidSystem p x.2 ∧ SameSystem x.2 (F x.1))
  rw [(hb p).2.1.2]
  filter_upwards [(hb p).1.2.2.1, hF] with x hx hsame
  exact ⟨hx.1, hsame⟩

theorem conditional_valid_same (hb : S10.U6_1b) (p : Bool)
    {F : AuxiliaryField → WallSystem} (hF : WallMapSpec p F) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ S ∂wallKernel p J,
      ValidSystem p S ∧ SameSystem S (F J) :=
  conditional_valid_same_of_graph hb p hF.2.1

theorem disjoint_across_sameSystem {p : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (h : SameSystem S T) :
    ∀ W V, Occurs S W → Occurs T V → W.loop ≠ V.loop →
      Disjoint W.loop.trace V.loop.trace := by
  intro W V hW hV hne
  obtain ⟨X, hX, hXV⟩ := h.2 V hV
  have hWX : W.loop ≠ X.loop := by simpa only [hXV.1] using hne
  simpa only [hXV.1] using hS.2.2.2 W X hW hX hWX

/-- The conditional atom and independent-copy clauses need no further geometry
once a measurable physical wall map has been established. -/
theorem conditional_clauses (hb : S10.U6_1b) (p : Bool)
    {F : AuxiliaryField → WallSystem} (hF : WallMapSpec p F) :
    (∀ᵐ J ∂auxiliaryLaw,
      (wallKernel p J).map configuration = Measure.dirac (configuration (F J))) ∧
    ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ pair ∂(wallKernel p J).prod (wallKernel p J),
      SameSystem pair.1 pair.2 ∧
      ∀ W V, Occurs pair.1 W → Occurs pair.2 V → W.loop ≠ V.loop →
        Disjoint W.loop.trace V.loop.trace := by
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  have hgood := conditional_valid_same hb p hF
  constructor
  · filter_upwards [hgood] with J hJ
    calc (wallKernel p J).map configuration
        = (wallKernel p J).map (fun _ => configuration (F J)) :=
          Measure.map_congr (hJ.mono fun _ h => Quot.sound h.2)
      _ = Measure.dirac (configuration (F J)) := by simp
  · filter_upwards [hgood] with J hJ
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ,
      Measure.quasiMeasurePreserving_snd.ae hJ] with pair h₁ h₂
    have hsame := sameSystem_trans h₁.2 (sameSystem_symm h₂.2)
    exact ⟨hsame, disjoint_across_sameSystem h₁.1 hsame⟩

/-- The unresolved part of U6.1h is existence of the physical wall map. -/
theorem U6_1h_iff_wallMapSpec (hb : S10.U6_1b) :
    S10.U6_1h ↔ ∀ p : Bool, WallMapSpec p (walls p) := by
  constructor
  · exact fun h p => (h p).1
  · intro h p
    exact ⟨h p, conditional_clauses hb p (h p)⟩

end CriticalFK.P208
