import CriticalFK.F01Fibers
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! The corners incident to one quotient vertex form exactly one cyclic link. -/

noncomputable section

namespace CriticalFK.F01

theorem corner_injective : Function.Injective corner := by
  intro i j h
  have he := congrArg (fun p : Triangle => p.val) h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [corner] at he)

def cornerPoint {n : ℕ} (s : Fin n × Fin 3) : Fin n × Triangle := (s.1, corner s.2)

theorem cornerPoint_injective {n : ℕ} : Function.Injective (@cornerPoint n) := by
  intro s r h
  exact Prod.ext (Prod.mk.inj h).1 (corner_injective (Prod.mk.inj h).2)

def cornerShift (n : ℕ) : Equiv.Perm (Fin n × Fin 3) where
  toFun s := (s.1, s.2 + 1)
  invFun s := (s.1, s.2 + 2)
  left_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl
  right_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

def pairEquiv : Equiv.Perm (Fin n × Fin 3) where
  toFun := P.pair
  invFun := P.pair
  left_inv := P.involutive
  right_inv := P.involutive

/-- Cross the outgoing side and take its other endpoint in the paired face. -/
def vertexPerm : Equiv.Perm (Fin n × Fin 3) := P.pairEquiv.trans (cornerShift n)

theorem vertexPerm_apply (s : Fin n × Fin 3) :
    P.vertexPerm s = ((P.pair s).1, (P.pair s).2 + 1) := rfl

def vertexMap (s : Fin n × Fin 3) : P.Space := P.face s.1 (corner s.2)

theorem vertexMap_perm (s : Fin n × Fin 3) : P.vertexMap (P.vertexPerm s) = P.vertexMap s := by
  have he := P.paired_edges_eq s ⟨0, by norm_num⟩
  have hr : reverseParam ⟨0, by norm_num⟩ = ⟨1, by norm_num⟩ := by
    apply Subtype.ext
    simp [reverseParam]
  rw [edge_zero, hr, edge_one] at he
  exact he.symm

theorem vertexMap_pow (s : Fin n × Fin 3) (k : ℕ) :
    P.vertexMap ((P.vertexPerm ^ k) s) = P.vertexMap s := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, P.vertexMap_perm, ih]

theorem vertexMap_eq_of_sameCycle {s r : Fin n × Fin 3} (h : P.vertexPerm.SameCycle s r) :
    P.vertexMap s = P.vertexMap r := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk, P.vertexMap_pow]

theorem rel_corners_sameCycle {s r : Fin n × Fin 3}
    (h : P.Rel (cornerPoint s) (cornerPoint r)) : P.vertexPerm.SameCycle s r := by
  obtain ⟨a, t, hx, hy⟩ := h
  have he : corner s.2 = edge a.2 t := (Prod.mk.inj hx).2
  have ht : IsCorner (edge a.2 t) := ⟨s.2, he.symm⟩
  rcases (edge_isCorner_iff a.2 t).mp ht with ht | ht
  · have ht' : t = ⟨0, by norm_num⟩ := Subtype.ext ht
    subst t
    have hr : reverseParam ⟨0, by norm_num⟩ = ⟨1, by norm_num⟩ := by
      apply Subtype.ext
      simp [reverseParam]
    rw [edge_zero] at hx
    rw [hr, edge_one] at hy
    have hs : s = a := cornerPoint_injective hx
    have hr' : r = P.vertexPerm a := cornerPoint_injective hy
    rw [hs, hr']
    exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  · have ht' : t = ⟨1, by norm_num⟩ := Subtype.ext ht
    subst t
    have hr : reverseParam ⟨1, by norm_num⟩ = ⟨0, by norm_num⟩ := by
      apply Subtype.ext
      simp [reverseParam]
    rw [edge_one] at hx
    rw [hr, edge_zero] at hy
    have hs : s = cornerShift n a := cornerPoint_injective hx
    have hr' : r = P.pair a := cornerPoint_injective hy
    have hstep : P.vertexPerm r = s := by
      rw [hr', vertexPerm_apply, P.involutive, hs]
      rfl
    rw [← hstep]
    exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl

theorem eqv_corners_sameCycle {x y : Fin n × Triangle} (h : Relation.EqvGen P.Rel x y) :
    ∀ s r, x = cornerPoint s → y = cornerPoint r → P.vertexPerm.SameCycle s r := by
  induction h with
  | rel x y h =>
      intro s r hx hy
      rw [hx, hy] at h
      exact P.rel_corners_sameCycle h
  | refl x =>
      intro s r hx hy
      exact (cornerPoint_injective (hx.symm.trans hy)).sameCycle _
  | symm x y h ih =>
      intro s r hx hy
      exact (ih r s hy hx).symm
  | trans x y z hxy hyz ihxy ihyz =>
      intro s r hx hz
      have hxC : IsCorner x.2 := by rw [hx]; exact ⟨s.2, rfl⟩
      obtain ⟨j, hj⟩ := (P.eqv_corner_iff hxy).mp hxC
      have hy : y = cornerPoint (y.1, j) := Prod.ext rfl hj
      exact (ihxy s (y.1, j) hx hy).trans (ihyz (y.1, j) r hy hz)

theorem vertexMap_eq_iff (s r : Fin n × Fin 3) :
    P.vertexMap s = P.vertexMap r ↔ P.vertexPerm.SameCycle s r := by
  constructor
  · intro h
    exact P.eqv_corners_sameCycle (Quotient.exact h) s r rfl rfl
  · exact P.vertexMap_eq_of_sameCycle

/-- The number of triangle corners around the vertex, including valence one. -/
def vertexDegree (s : Fin n × Fin 3) : ℕ := Function.minimalPeriod P.vertexPerm s

theorem vertexDegree_pos (s : Fin n × Fin 3) : 0 < P.vertexDegree s :=
  Function.minimalPeriod_pos_of_mem_periodicPts (P.vertexPerm.injective.mem_periodicPts s)

theorem vertexDegree_le (s : Fin n × Fin 3) : P.vertexDegree s ≤ n * 3 := by
  have h := Function.minimalPeriod_le_card (f := P.vertexPerm) (x := s)
  simpa [vertexDegree] using h

theorem vertexDegree_eq_of_vertexMap_eq {s r : Fin n × Fin 3}
    (h : P.vertexMap s = P.vertexMap r) : P.vertexDegree s = P.vertexDegree r := by
  obtain ⟨k, hk⟩ := ((P.vertexMap_eq_iff s r).mp h).exists_nat_pow_eq
  rw [← hk]
  exact (Function.minimalPeriod_apply_iterate
    (P.vertexPerm.injective.mem_periodicPts s) k).symm

def vertexCorner (s : Fin n × Fin 3) (k : Fin (P.vertexDegree s)) : Fin n × Fin 3 :=
  (P.vertexPerm ^ k.val) s

theorem vertexCorner_injective (s : Fin n × Fin 3) : Function.Injective (P.vertexCorner s) := by
  intro j k h
  apply Fin.ext
  exact Function.iterate_injOn_Iio_minimalPeriod j.isLt k.isLt h

theorem vertexMap_vertexCorner (s : Fin n × Fin 3) (k : Fin (P.vertexDegree s)) :
    P.vertexMap (P.vertexCorner s k) = P.vertexMap s := P.vertexMap_pow s k.val

theorem exists_vertexCorner {s r : Fin n × Fin 3} (h : P.vertexMap r = P.vertexMap s) :
    ∃ k : Fin (P.vertexDegree s), P.vertexCorner s k = r := by
  obtain ⟨j, hj⟩ := ((P.vertexMap_eq_iff s r).mp h.symm).exists_nat_pow_eq
  refine ⟨⟨j % P.vertexDegree s, Nat.mod_lt _ (P.vertexDegree_pos s)⟩, ?_⟩
  exact (Function.iterate_mod_minimalPeriod_eq (f := P.vertexPerm) (x := s) (n := j)).trans hj

/-- A cyclic enumeration of every corner occurrence over a chosen vertex. -/
def vertexCornerEquiv (s : Fin n × Fin 3) :
    Fin (P.vertexDegree s) ≃ {r : Fin n × Fin 3 // P.vertexMap r = P.vertexMap s} :=
  Equiv.ofBijective (fun k => ⟨P.vertexCorner s k, P.vertexMap_vertexCorner s k⟩) ⟨
    fun j k h => P.vertexCorner_injective s (congrArg Subtype.val h),
    fun r => by
      obtain ⟨k, hk⟩ := P.exists_vertexCorner r.property
      exact ⟨k, Subtype.ext hk⟩⟩

def nextVertexIndex (s : Fin n × Fin 3) (k : Fin (P.vertexDegree s)) : Fin (P.vertexDegree s) :=
  ⟨(k.val + 1) % P.vertexDegree s, Nat.mod_lt _ (P.vertexDegree_pos s)⟩

theorem vertexCorner_next (s : Fin n × Fin 3) (k : Fin (P.vertexDegree s)) :
    P.vertexCorner s (P.nextVertexIndex s k) = P.vertexPerm (P.vertexCorner s k) := by
  have h := Function.iterate_mod_minimalPeriod_eq (f := P.vertexPerm) (x := s) (n := k.val + 1)
  change (P.vertexPerm ^ ((k.val + 1) % P.vertexDegree s)) s = _
  rw [show (P.vertexPerm ^ ((k.val + 1) % P.vertexDegree s)) s =
    (P.vertexPerm ^ (k.val + 1)) s from h]
  rw [pow_succ', Equiv.Perm.mul_apply]
  rfl

end SidePairing
end CriticalFK.F01
