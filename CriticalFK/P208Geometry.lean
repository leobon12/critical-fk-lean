import CriticalFK.P208Systems

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem sameWall_side {W V : Wall} (h : SameWall W V) (s : Side) :
    W.side s = V.side s := by
  cases s <;> simp only [Wall.side, Side.select, Wall.right, h.1, h.2.1]

theorem sameWall_datum {W V : Wall} (h : SameWall W V) (s : Side) :
    W.datum s = V.datum s := by simp only [Wall.datum, h.2.2]

theorem sameWall_sideChart {W V : Wall} (h : SameWall W V) (s : Side) :
    sideChart W s = sideChart V s := by
  simp only [sideChart, sameWall_side h s]

theorem sameWall_liftAtWall {W V : Wall} (h : SameWall W V) (J : AuxiliaryField) :
    liftAtWall J W = liftAtWall J V := by
  unfold liftAtWall
  congr 1
  funext f
  simp only [LiftAtWall, sameWall_sideChart h, sameWall_datum h]

theorem sameWall_actualLevel {W V : Wall} (h : SameWall W V) (f : PlaneField) :
    actualLevel f W = actualLevel f V := by
  unfold actualLevel
  congr 1
  funext c
  simp only [IsActualLevel, h.2.2, sameWall_sideChart h]

theorem sameWall_noCrossing {W W' V V' : Wall}
    (hW : SameWall W W') (hV : SameWall V V') :
    NoCrossing W V ↔ NoCrossing W' V' := by
  simp only [NoCrossing, hW.1, hV.1, hV.2.1, Wall.right]

theorem sameWall_touchesFrom {W W' V V' : Wall}
    (hW : SameWall W W') (hV : SameWall V V') (s : Side) :
    TouchesFrom W V s ↔ TouchesFrom W' V' s := by
  simp only [TouchesFrom, hW.1, hV.1, sameWall_side hV s]

/-- Actual real lifts and all contact data depend on the physical walls, not
the auxiliary side points or enumeration. -/
theorem compatibleSystem_of_sameSystem {J : AuxiliaryField}
    {S S' T T' : WallSystem} (hS : SameSystem S S') (hT : SameSystem T T')
    (hc : CompatibleSystem J S T) : CompatibleSystem J S' T' := by
  intro W' V' hW' hV'
  obtain ⟨W, hW, hWW'⟩ := hS.2 W' hW'
  obtain ⟨V, hV, hVV'⟩ := hT.2 V' hV'
  obtain ⟨hnc, hcontact⟩ := hc W V hW hV
  refine ⟨(sameWall_noCrossing hWW' hVV').mp hnc, ?_⟩
  intro s hs
  have hactual := hcontact s ((sameWall_touchesFrom hWW' hVV' s).mpr hs)
  simpa only [sameWall_liftAtWall hVV', sameWall_actualLevel hWW',
    sameWall_datum hVV'] using hactual

theorem compatibleSystem_sameSystem_iff {J : AuxiliaryField}
    {S S' T T' : WallSystem} (hS : SameSystem S S') (hT : SameSystem T T') :
    CompatibleSystem J S T ↔ CompatibleSystem J S' T' :=
  ⟨compatibleSystem_of_sameSystem hS hT,
    compatibleSystem_of_sameSystem (sameSystem_symm hS) (sameSystem_symm hT)⟩

end CriticalFK.P208
