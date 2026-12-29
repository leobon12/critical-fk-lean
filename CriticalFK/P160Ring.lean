import CriticalFK.S08DefsIncidence
import CriticalFK.P73FaceCycles

/-! Vertex rotation around the central ring, in terms of the two disks. The label of a
dart is the vertex of the disk to which its origin belongs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P160
open S08 S03

/-- The boundary vertex of index `n`; the point disk has one vertex. -/
def boundaryVertex {p : ℕ} (D : Disk p) (n : ℕ) : FillingVertex ⟨p, D⟩ :=
  match D with
  | .inl _ => ()
  | .inr T => (ST1.vertexGraph (ST1.representative T.2.val).1.val).connectedComponentMk
      ((ST1.faceRotation (ST1.representative T.2.val).1.val)^[n] (ST1.root T.1))

theorem mk_symm {e : ℕ+} (σ : ST1.Rotation e) (a : ST1.Dart e) :
    (ST1.vertexGraph σ).connectedComponentMk (σ.symm a) =
      (ST1.vertexGraph σ).connectedComponentMk a := by
  have h := P73.permGraph_step σ (σ.symm a)
  rw [Equiv.apply_symm_apply] at h
  exact SimpleGraph.ConnectedComponent.sound h

theorem face_flip {e : ℕ+} (σ : ST1.Rotation e) (a : ST1.Dart e) :
    ST1.faceRotation σ (ST1.edgeFlip e a) = σ.symm a := by
  change σ.symm (ST1.edgeFlip e (ST1.edgeFlip e a)) = _
  congr 1
  rcases a with ⟨i, _ | _⟩ <;> rfl

/-- A function on darts which is constant along the rotation descends to vertices. -/
theorem vertex_lift {e : ℕ+} {β : Type} (σ : ST1.Rotation e) (v : ST1.Dart e → β)
    (h : ∀ a, v (σ.symm a) = v a) :
    ∃ g : ST1.Vertex σ → β, ∀ a, g ((ST1.vertexGraph σ).connectedComponentMk a) = v a := by
  have h' : ∀ a, v (σ a) = v a := fun a => by rw [← h (σ a), Equiv.symm_apply_apply]
  refine ⟨SimpleGraph.ConnectedComponent.lift v ?_, fun a => rfl⟩
  intro a b w _
  induction w with
  | nil => rfl
  | cons hab _ ih =>
    refine Eq.trans ?_ (ih ?_)
    · rcases hab.2 with h | h
      · rw [← h, h']
      · rw [← h, h']
    · rename_i q hp
      exact (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp |>.1

theorem disk_vertex_step {p : ℕ} (D : Disk p) (a : DiskDart D) :
    diskVertex D (diskNext D (diskFlip D a)) = diskVertex D a := by
  rcases D with u | T
  · exact a.elim0
  · exact (congrArg (ST1.vertexGraph _).connectedComponentMk (face_flip _ _)).trans (mk_symm _ _)

theorem disk_flip_flip {p : ℕ} (D : Disk p) (a : DiskDart D) :
    diskFlip D (diskFlip D a) = a := by
  rcases D with u | T
  · exact a.elim0
  · rcases a with ⟨i, _ | _⟩ <;> rfl

theorem boundary_some {p : ℕ} {D : Disk p} {n : ℕ} {a : DiskDart D}
    (h : boundaryDart D n = some a) :
    diskVertex D a = boundaryVertex D n ∧ boundaryDart D (n + 1) = some (diskNext D a) := by
  rcases D with u | T
  · exact a.elim0
  · cases h
    exact ⟨rfl, congrArg some (Function.iterate_succ_apply' _ _ _)⟩

theorem boundary_exists {p : ℕ} (hp : 0 < p) (D : Disk p) (n : ℕ) :
    ∃ a, boundaryDart D n = some a := by
  rcases D with ⟨u, h⟩ | T
  · omega
  · exact ⟨_, rfl⟩

theorem boundary_period {p : ℕ} (D : Disk p) (n : ℕ) :
    boundaryDart D (n + p) = boundaryDart D n := by
  rcases D with u | T
  · rfl
  · refine congrArg some ?_
    rw [Function.iterate_add_apply]
    congr 1
    have h := P73.face_iterate_degree (ST1.representative T.2.val).1 (ST1.root T.1)
    rwa [T.2.property.2.1] at h

theorem boundary_mod {p : ℕ} (D : Disk p) (n : ℕ) :
    boundaryDart D (n % p) = boundaryDart D n := by
  have : ∀ q r, boundaryDart D (r + p * q) = boundaryDart D r := by
    intro q r
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, boundary_period, ih]
  conv_rhs => rw [← Nat.mod_add_div n p]
  exact (this _ _).symm

theorem boundaryVertex_period {p : ℕ} (D : Disk p) (n : ℕ) :
    boundaryVertex D (n + p) = boundaryVertex D n := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rfl
  · obtain ⟨a, ha⟩ := boundary_exists hp D n
    rw [← (boundary_some ha).1, ← (boundary_some ((boundary_period D n).trans ha)).1]

theorem boundaryVertex_intrinsic {p : ℕ} (D : Disk p) (n : ℕ) :
    IntrinsicBoundary ⟨p, D⟩ (boundaryVertex D n) := by
  rcases D with u | T
  · trivial
  · exact ⟨n, _, rfl, rfl⟩

/-- Descent to the vertices of a disk; on the point disk the value is prescribed. -/
theorem disk_lift {p : ℕ} {β : Type} (D : Disk p) (v : DiskDart D → β) (d : β)
    (h : ∀ a, v (diskNext D (diskFlip D a)) = v a) :
    ∃ g : FillingVertex ⟨p, D⟩ → β, (∀ a, g (diskVertex D a) = v a) ∧
      (p = 0 → ∀ x, g x = d) ∧ ∀ x, p = 0 ∨ ∃ a, x = diskVertex D a := by
  rcases D with ⟨u, hu⟩ | T
  · exact ⟨fun _ => d, fun a => a.elim0, fun _ _ => rfl, fun _ => .inl hu⟩
  · obtain ⟨g, hg⟩ := vertex_lift (ST1.representative T.2.val).1.val v
      (fun a => by rw [← face_flip]; exact h a)
    refine ⟨g, hg, fun hp => absurd hp T.2.property.1.ne', fun x => .inr ?_⟩
    induction x using SimpleGraph.ConnectedComponent.ind with
    | _ a => exact ⟨a, rfl⟩

/-! ### Counting bases before a position -/

def cnt {k l : ℕ} (w : RingWord k l) (n : ℕ) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin (k+l) => j.val < n ∧ w.val j = b)).card

theorem cnt_zero {k l : ℕ} (w : RingWord k l) (b : Bool) : cnt w 0 b = 0 := by simp [cnt]

theorem cnt_succ {k l : ℕ} (w : RingWord k l) (i : Fin (k+l)) (b : Bool) :
    cnt w (i.val + 1) b = cnt w i.val b + if w.val i = b then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · rw [← Finset.card_insert_of_notMem (a := i) (by simp)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
      · exact .inr ⟨h3, h2⟩
      · exact .inl (Fin.ext h3)
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Nat.lt_succ_self _, h⟩
      · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
  · refine (congrArg Finset.card (Finset.ext fun j => ?_)).trans (Nat.add_zero _).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
      · exact ⟨h3, h2⟩
      · exact absurd (Fin.ext h3 ▸ h2) h
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩

theorem cnt_total_true {k l : ℕ} (w : RingWord k l) : cnt w (k+l) true = k := by
  have h := w.property
  unfold cnt
  simpa only [Fin.is_lt, true_and] using h

theorem cnt_total_false {k l : ℕ} (w : RingWord k l) : cnt w (k+l) false = l := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k+l))))
    (fun i => w.val i = true)
  rw [w.property, Finset.card_univ, Fintype.card_fin] at h
  unfold cnt
  simp only [Fin.is_lt, true_and]
  simp only [Bool.not_eq_true] at h
  omega

theorem next_cases {m : ℕ} (i : Fin m) :
    (cyclicNext i).val = i.val + 1 ∨ (cyclicNext i).val = 0 ∧ i.val + 1 = m := by
  have := i.isLt
  change (i.val + 1) % m = _ ∨ (i.val + 1) % m = 0 ∧ _
  rcases Nat.lt_or_ge (i.val + 1) m with h | h
  · exact .inl (Nat.mod_eq_of_lt h)
  · have h : i.val + 1 = m := by omega
    exact .inr ⟨by rw [h, Nat.mod_self], h⟩

theorem prev_cases {m : ℕ} (i : Fin m) :
    i.val = (cyclicPrev i).val + 1 ∨ i.val = 0 ∧ (cyclicPrev i).val + 1 = m := by
  have := i.isLt
  change i.val = (i.val + m - 1) % m + 1 ∨ i.val = 0 ∧ (i.val + m - 1) % m + 1 = m
  rcases Nat.eq_zero_or_pos i.val with h | h
  · refine .inr ⟨h, ?_⟩
    rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · refine .inl ?_
    rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

end CriticalFK.P160
