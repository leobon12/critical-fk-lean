import CriticalFK.P368Mesh
import CriticalFK.P368Upper
import CriticalFK.P368Optima

/-! P368: U9.mesh, D9.1 and U9.optima, each exactly as stated in S17 and without hypotheses. -/

example : CriticalFK.S17.U9_mesh := CriticalFK.P368.U9_mesh_of
example : CriticalFK.S17.D9_1 := CriticalFK.P368.D9_1_of
example : CriticalFK.S17.U9_optima := CriticalFK.P368.U9_optima_of

#print axioms CriticalFK.P368.U9_mesh_of
#print axioms CriticalFK.P368.D9_1_of
#print axioms CriticalFK.P368.U9_optima_of
