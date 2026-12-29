import CriticalFK.P656PlacedJoin

/-! P656: the boundary lists of an exact bridge or face decomposition. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 P490

variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}

theorem bridge_boundary {A B : Filling} {e} (hj : BJoin A.2 B.2 D.filling e)
    (hp : A.1+B.1+2=D.filling.1) (t u : ST1.Flag n) (ca cb : Bool) :
    D.boundary = sideNumber (D.dart (e (.inr false))) ::
      ((inPiece D ⟨A, fun a => e (.inl (.inl a))⟩ t ca).boundary ++
        sideNumber (D.dart (e (.inr true))) ::
          (inPiece D ⟨B, fun a => e (.inl (.inr a))⟩ u cb).boundary) := by
  let DA := inPiece D ⟨A, fun a => e (.inl (.inl a))⟩ t ca
  let DB := inPiece D ⟨B, fun a => e (.inl (.inr a))⟩ u cb
  have hA : DA.boundary.length = A.1 := boundary_length DA
  have hB : DB.boundary.length = B.1 := boundary_length DB
  change D.boundary = _ :: (DA.boundary ++ _ :: DB.boundary)
  apply List.ext_getElem?
  intro i
  by_cases hi : i < D.filling.1
  · cases i with
    | zero =>
      rw [boundary_get_eq D hi (hj.2.2.2 0 hi)]
      rfl
    | succ i =>
      by_cases hleft : i < A.1
      · obtain ⟨a, ha⟩ := bd_exists A.2 (by omega) i
        have hb := hj.2.2.2 (i+1) hi
        rw [iter_left hleft ha] at hb
        rw [boundary_get_eq D hi hb, List.getElem?_cons_succ,
          List.getElem?_append_left (by omega), boundary_get_eq DA hleft ha]
        rfl
      · by_cases hmid : i = A.1
        · subst i
          have hb := hj.2.2.2 (A.1+1) hi
          rw [iter_mid] at hb
          rw [boundary_get_eq D hi hb, List.getElem?_cons_succ,
            List.getElem?_append_right (by omega), hA, Nat.sub_self]
          rfl
        · let j := i-A.1-1
          have hj' : j < B.1 := by dsimp [j]; omega
          have hidx : A.1+2+j=i+1 := by dsimp [j]; omega
          obtain ⟨a, ha⟩ := bd_exists B.2 (by omega) j
          have hb := hj.2.2.2 (i+1) hi
          rw [← hidx, iter_right hj' ha] at hb
          rw [hidx] at hb
          rw [boundary_get_eq D hi hb, List.getElem?_cons_succ,
            List.getElem?_append_right (by omega), hA,
            show i-A.1=j+1 by dsimp [j]; omega,
            List.getElem?_cons_succ, boundary_get_eq DB hj' ha]
          rfl
  · rw [List.getElem?_eq_none (by rw [boundary_length]; omega),
      List.getElem?_eq_none (by simp only [List.length_cons, List.length_append, hA, hB]; omega)]

theorem face_boundary {A B : Filling} {w : List Bool} {e} (H : RW A.2 B.2 w)
    (hj : FJoin A.2 B.2 w D.filling e)
    (hp : B.1+2=D.filling.1+ct w true w.length)
    (hpos : 2 ≤ D.filling.1) (t : ST1.Flag n) (blue : Bool) :
    D.boundary = sideNumber (D.dart (e (.inl (.inr false)))) ::
      (inPiece D ⟨B, fun a => e (.inl (.inl (.inr a)))⟩ t blue).boundary.drop
        (ct w true w.length-1) := by
  let DB := inPiece D ⟨B, fun a => e (.inl (.inl (.inr a)))⟩ t blue
  have hB : DB.boundary.length = B.1 := boundary_length DB
  have hh := H.ct_pos H.pos
  have hq := H.outer
  change D.boundary = _ :: DB.boundary.drop _
  apply List.ext_getElem?
  intro i
  by_cases hi : i < D.filling.1
  · cases i with
    | zero =>
      rw [boundary_get_eq D hi (hj.2.2.2 0 hi)]
      rfl
    | succ i =>
      have hidx : ct w true w.length-1+i < B.1 := by omega
      obtain ⟨a, ha⟩ := bd_exists B.2 (by omega) (ct w true w.length-1+i)
      have hb := hj.2.2.2 (i+1) hi
      rw [H.iter (by omega) ha] at hb
      rw [boundary_get_eq D hi hb, List.getElem?_cons_succ, List.getElem?_drop,
        boundary_get_eq DB hidx ha]
      rfl
  · rw [List.getElem?_eq_none (by rw [boundary_length]; omega),
      List.getElem?_eq_none (by simp only [List.length_cons, List.length_drop, hB]; omega)]

theorem face_new_slots {A B : Filling} {w : List Bool} {e} (H : RW A.2 B.2 w)
    (hj : FJoin A.2 B.2 w D.filling e)
    (hp : B.1+2=D.filling.1+ct w true w.length)
    (hinj : Function.Injective D.dart) (t : ST1.Flag n) (blue : Bool) :
    let DB := inPiece D ⟨B, fun a => e (.inl (.inl (.inr a)))⟩ t blue
    ∀ v ∈ DB.boundary.take (ct w true w.length-1), v ∈ DB.boundary ∧ v ∉ D.boundary := by
  intro DB v hv
  refine ⟨List.mem_of_mem_take hv, ?_⟩
  obtain ⟨j, hj', hv⟩ := List.mem_iff_getElem.mp hv
  have hB : DB.boundary.length = B.1 := boundary_length DB
  have hlt : j < B.1 := by simp only [List.length_take] at hj'; omega
  have hnew : j < ct w true w.length-1 := by simp only [List.length_take] at hj'; omega
  obtain ⟨a, ha⟩ := bd_exists B.2 (by omega) j
  have he : sideNumber (D.dart (e (.inl (.inl (.inr a))))) = v := by
    have hg := boundary_get_eq DB hlt ha
    rw [List.getElem?_eq_getElem (by omega)] at hg
    have hh : DB.boundary[j] = v := by simpa using hv
    exact (Option.some.inj hg).symm.trans hh
  intro hvD
  obtain ⟨i, hi, d, hd, hvd⟩ := (boundary_mem D).mp hvD
  have hd' : d = e (.inl (.inl (.inr a))) := hinj (sideNumber_injective (hvd.trans he.symm))
  rw [hd'] at hd
  rcases face_slots H hj hp ⟨i, hd⟩ with hh | ⟨b, m, hh, hm, hmc, hmb⟩
  · cases hh
  · cases hh
    have := bd_inj B.2 hlt hmb (ha.trans hm.symm)
    omega

end CriticalFK.P656
