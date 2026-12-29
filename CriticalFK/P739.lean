import CriticalFK.P221Plan
import CriticalFK.P221GlobalMesh
import CriticalFK.P201Loops

/-! The local mesh of the full wall graph (`P221.Gap6`).
`S10.U6_1a` is now the corrected statement `S43.U6_1a`, which is proved without
hypotheses (`P201.U6_1a_new`); the transfer in `P221GlobalMesh.lean` therefore
applies as it stands. -/
noncomputable section
namespace CriticalFK.P739

theorem Gap6_of (h0 : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.S10.P6_1) :
    CriticalFK.P221.Gap6 :=
  fun hmesh => P221.graphLocalMesh_ae_of h0 P201.U6_1a_new h1 hmesh

end CriticalFK.P739

#print axioms CriticalFK.P739.Gap6_of
