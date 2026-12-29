import CriticalFK.S11StatementsPools

/-! The source-independent caller identity, paper p. 101. -/
noncomputable section
open Set IGBlueprint
namespace CriticalFK.P221
open S11

/-- Restricting two open windows does not lose points to `win`'s interior. -/
theorem restrictCaller_domain (C : UnroutedCaller) (U : Window)
    (origins : DepthOrigins) :
    points (restrictCaller C U origins).domain = points C.node.domain ∩ points U := by
  exact (C.node.domain.isOpen.inter U.isOpen).interior_eq

/-- All retained operations factor through the actual node, not its address. -/
theorem restrictCaller_congr (C D : UnroutedCaller) (U : Window)
    (origins : DepthOrigins) (hn : C.node = D.node) (hd : C.depth = D.depth)
    (hk : C.kind = D.kind) (hs : C.interiorSide = D.interiorSide) :
    restrictCaller C U origins = restrictCaller D U origins := by
  change restrictCaller ⟨C.node, [], C.kind, C.interiorSide, C.depth⟩ U origins =
    restrictCaller ⟨D.node, [], D.kind, D.interiorSide, D.depth⟩ U origins
  rw [hn, hd, hk, hs]

/-- D6.caller needs none of the listed probabilistic inputs. -/
theorem D6_caller_of : S11.D6_caller := by
  refine ⟨fun _ _ _ _ => rfl, ?_, restrictCaller_congr⟩
  intro C U origins
  exact ⟨restrictCaller_domain C U origins, rfl, rfl, rfl⟩

end CriticalFK.P221
