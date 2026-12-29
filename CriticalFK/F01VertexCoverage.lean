import CriticalFK.F01ConeChart

/-! Exact facewise coverage of the power charts at vertices. -/

noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem near_corner_propagates {ρ : ℝ} (hρ : 2 * ρ < 1) {s : Fin n × Fin 3}
    {p q : Triangle} {i : Fin n} (hp : ‖triangleCoord (sideReparam s.2 p)‖ < ρ)
    (he : P.face s.1 p = P.face i q) :
    ∃ r : Fin n × Fin 3, r.1 = i ∧ P.vertexMap r = P.vertexMap s ∧
      ‖triangleCoord (sideReparam r.2 q)‖ < ρ := by
  by_cases hc : IsCorner p
  · have hp' := near_corner_isCorner (by linarith : ρ < 1) hp.le hc
    have hqc : IsCorner q := (P.eqv_corner_iff (Quotient.exact he)).mp hc
    obtain ⟨j, rfl⟩ := hqc
    refine ⟨(i, j), rfl, ?_, ?_⟩
    · exact (hp' ▸ he).symm
    · rw [sideReparam_corner_self, triangleCoord_corner_zero, norm_zero]
      exact lt_of_le_of_lt (norm_nonneg _) hp
  rcases (P.face_eq_iff_of_regular hc).mp he with h | h
  · obtain ⟨hi, hpq⟩ := Prod.mk.inj h
    exact ⟨s, hi, rfl, by simpa only [← hpq] using hp⟩
  · obtain ⟨a, t, hx, hy⟩ := h
    have hpi : s.1 = a.1 := (Prod.mk.inj hx).1
    have hpe : p = edge a.2 t := (Prod.mk.inj hx).2
    have hqi : i = (P.pair a).1 := (Prod.mk.inj hy).1
    have hqe : q = edge (P.pair a).2 (reverseParam t) := (Prod.mk.inj hy).2
    rcases near_corner_edge_sides hρ s.2 a.2 t (hpe ▸ hp.le) with hs | hs
    · have hsa : s = a := Prod.ext hpi hs
      refine ⟨P.vertexPerm s, ?_, P.vertexMap_perm s, ?_⟩
      · rw [hsa, P.vertexPerm_apply]
        exact hqi.symm
      · rw [hsa, P.vertexPerm_apply, hqe, incoming_sideCoord_norm]
        simpa only [hpe, hs, sideCoord_edge_norm] using hp
    · have hstep : P.vertexPerm (P.pair a) = s := by
        rw [P.vertexPerm_apply, P.involutive]
        exact Prod.ext hpi.symm hs.symm
      refine ⟨P.pair a, hqi.symm, ?_, ?_⟩
      · rw [← P.vertexMap_perm (P.pair a), hstep]
      · rw [hqe, sideCoord_edge_norm]
        change 1 - t.val < ρ
        simpa only [hpe, hs, sideCoord_incoming_norm] using hp

theorem vertexChart_source_faces (S : P.Space ≃ₜ Sph) (s : Fin n × Fin 3)
    (i : Fin n) (p : Triangle) (hp : P.face i p ∈ (P.vertexChart S s).source) :
    ∃ k : Fin (P.vertexDegree s), (P.vertexCorner s k).1 = i ∧
      ‖triangleCoord (sideReparam (P.vertexCorner s k).2 p)‖ < 1 / 4 := by
  rw [P.vertexChart_source] at hp
  obtain ⟨z, hz⟩ := hp
  let zc : closedBall (0 : ℂ) (P.coneRadius s (1 / 4)) :=
    ⟨z.val, ball_subset_closedBall z.property⟩
  obtain ⟨x, hx⟩ := P.coneDiskMap_surjective s (by norm_num : (0 : ℝ) ≤ 1 / 4) zc
  have hvalue : conePower (P.vertexDegree s) x.1.val x.2.val = z.val :=
    congrArg Subtype.val hx
  have hnorm : ‖x.2.val‖ < 1 / 4 := by
    apply (Real.rpow_lt_rpow_iff (norm_nonneg _) (by norm_num)
      (coneExponent_pos (P.vertexDegree_pos s))).mp
    rw [← norm_conePower (P.vertexDegree s) x.1.val x.2.val, hvalue]
    exact mem_ball_zero_iff.mp z.property
  have hface : P.coneFaceMap s (1 / 4) (by norm_num) x = P.face i p := by
    rw [← P.coneClosedMap_diskMap s (1 / 4) (by norm_num) (by norm_num) x, hx]
    exact hz
  have hnear : ‖triangleCoord (sideReparam (P.vertexCorner s x.1).2
      (coneTriangle (1 / 4) (by norm_num) (P.vertexCorner s x.1).2 x.2))‖ < 1 / 4 := by
    rw [coneTriangle_coord]
    exact hnorm
  obtain ⟨r, hri, hrvertex, hrnear⟩ := P.near_corner_propagates (by norm_num) hnear hface
  obtain ⟨k, hk⟩ := P.exists_vertexCorner (hrvertex.trans (P.vertexMap_vertexCorner s x.1))
  exact ⟨k, by simpa only [hk] using hri, by simpa only [hk] using hrnear⟩

end CriticalFK.F01.SidePairing
