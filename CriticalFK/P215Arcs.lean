import CriticalFK.P215Graph
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.DefectA06Cut

/-! Elementary tests and finite-concatenation operations for the actual-wall
arc predicate in L6.9. In particular, zero arcs retain constant paths. -/
noncomputable section
open Set Topology IGBlueprint
namespace CriticalFK.P215
open S10 IGBlueprint.Lib

theorem curve_start_mem (a : Curve) : a.start ∈ a.trace :=
  ⟨0, unitInterval.zero_mem, rfl⟩

theorem curve_finish_mem (a : Curve) : a.finish ∈ a.trace :=
  ⟨1, unitInterval.one_mem, rfl⟩

theorem const_finish (z : Sph) : (Curve.const z).finish = z := by
  have h := curve_finish_mem (Curve.const z)
  rwa [DefectA06.trace_const, mem_singleton_iff] at h

theorem finiteWallArcs_trace {G : WallGraph} {j : ℕ} {a : Curve}
    (h : FiniteWallArcs G j a) : a.trace ⊆ graphBall G j := by
  induction h with
  | point z hz => simpa only [DefectA06.trace_const, singleton_subset_iff] using hz
  | arc a L hv hd _ ha =>
    exact fun z hz => (mem_graphBall_iff _ _ _).mpr ⟨L, hv, hd, ha hz⟩
  | join ha hb he ia ib =>
    rw [N42_1JoinGeometry.trace_join he]
    exact union_subset ia ib

theorem finiteWallArcs_mono {G : WallGraph} {i j : ℕ} {a : Curve}
    (hij : i ≤ j) (h : FiniteWallArcs G i a) : FiniteWallArcs G j a := by
  induction h with
  | point z hz => exact .point z (graphBall_mono G hij hz)
  | arc a L hv hd hs ha =>
    exact .arc a L hv (hd.trans (WithTop.coe_le_coe.mpr hij)) hs ha
  | join _ _ he ia ib => exact .join ia ib he

/-- Reversing the finite list of pieces produces the opposite traversal
inside the same trace, without requiring a separate quotient identity for
reversal of a join. -/
theorem finiteWallArcs_reverse {G : WallGraph} {j : ℕ} {a : Curve}
    (h : FiniteWallArcs G j a) :
    ∃ b, FiniteWallArcs G j b ∧ b.start = a.finish ∧
      b.finish = a.start ∧ b.trace ⊆ a.trace := by
  induction h with
  | point z hz =>
    refine ⟨Curve.const z, .point z hz, ?_, ?_, Subset.rfl⟩
    · rw [DefectA06.start_const, const_finish]
    · rw [DefectA06.start_const, const_finish]
  | arc a L hv hd hs ha =>
    refine ⟨a.rev, .arc _ L hv hd (N14_1.simple_rev hs) ?_,
      N31_6.start_rev a, N31_6.finish_rev a, ?_⟩
    · simpa only [N14_1.trace_rev_eq] using ha
    · rw [N14_1.trace_rev_eq]
  | @join a b _ _ he ia ib =>
    obtain ⟨ar, har, has, haf, hat⟩ := ia
    obtain ⟨br, hbr, hbs, hbf, hbt⟩ := ib
    have hj : br.finish = ar.start := hbf.trans (he.symm.trans has.symm)
    refine ⟨br.join ar, .join hbr har hj, ?_, ?_, ?_⟩
    · rw [N31_6.start_join hj, hbs, N31_6.finish_join he]
    · rw [N31_6.finish_join hj, haf, N31_6.start_join he]
    · rw [N42_1JoinGeometry.trace_join hj, N42_1JoinGeometry.trace_join he]
      exact union_subset (hbt.trans subset_union_right) (hat.trans subset_union_left)

/-- Finite actual-wall joinability inside a prescribed region. -/
def WallJoin (G : WallGraph) (j : ℕ) (N : Region) (x y : Sph) : Prop :=
  ∃ a : Curve, FiniteWallArcs G j a ∧ a.start = x ∧ a.finish = y ∧ a.trace ⊆ N

theorem wallJoin_mono {G : WallGraph} {i j : ℕ} {N M : Region} {x y : Sph}
    (hij : i ≤ j) (hNM : N ⊆ M) (h : WallJoin G i N x y) : WallJoin G j M x y := by
  obtain ⟨a, ha, has, haf, hat⟩ := h
  exact ⟨a, finiteWallArcs_mono hij ha, has, haf, hat.trans hNM⟩

theorem wallJoin_refl {G : WallGraph} {j : ℕ} {N : Region} {x : Sph}
    (hx : x ∈ graphBall G j) (hxN : x ∈ N) : WallJoin G j N x x := by
  refine ⟨Curve.const x, .point x hx, DefectA06.start_const x, const_finish x, ?_⟩
  simpa only [DefectA06.trace_const, singleton_subset_iff] using hxN

theorem wallJoin_symm {G : WallGraph} {j : ℕ} {N : Region} {x y : Sph}
    (h : WallJoin G j N x y) : WallJoin G j N y x := by
  obtain ⟨a, ha, hax, hay, haN⟩ := h
  obtain ⟨b, hb, hbs, hbf, hbt⟩ := finiteWallArcs_reverse ha
  exact ⟨b, hb, hbs.trans hay, hbf.trans hax, hbt.trans haN⟩

theorem wallJoin_trans {G : WallGraph} {j : ℕ} {N : Region} {x y z : Sph}
    (hxy : WallJoin G j N x y) (hyz : WallJoin G j N y z) :
    WallJoin G j N x z := by
  obtain ⟨a, ha, hax, hay, haN⟩ := hxy
  obtain ⟨b, hb, hby, hbz, hbN⟩ := hyz
  have he : a.finish = b.start := hay.trans hby.symm
  refine ⟨a.join b, .join ha hb he, (N31_6.start_join he).trans hax,
    (N31_6.finish_join he).trans hbz, ?_⟩
  rw [N42_1JoinGeometry.trace_join he]
  exact union_subset haN hbN

/-- An already finite wall traversal needs no modification, even with an
arbitrarily thin prescribed neighborhood and every protected compact set. -/
theorem approximation_of_finiteWallArcs {G : WallGraph} {j : ℕ} {a : Curve}
    (ha : FiniteWallArcs G j a) {ε : ℝ} (hε : 0 < ε)
    {N : Region} (hN : a.trace ⊆ N) {Z : Set ℂ}
    (hZ : Disjoint (pt '' Z) a.trace) :
    ∃ k : ℕ, ∃ b : Curve,
      FiniteWallArcs G k b ∧ b.start = a.start ∧ b.finish = a.finish ∧
      Curve.fd a b < ε ∧ b.trace ⊆ N ∧ Disjoint (pt '' Z) b.trace ∧
      (a.start = a.finish → ∀ z ∈ Z, ∀ n : ℤ, a.winds z n ↔ b.winds z n) := by
  exact ⟨j, a, ha, rfl, rfl, (N1_1J.fd_self a).symm ▸ hε, hN, hZ,
    fun _ _ _ _ => Iff.rfl⟩

end CriticalFK.P215
