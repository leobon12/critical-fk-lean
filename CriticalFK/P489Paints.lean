import CriticalFK.P489Field

/-! P489: the comparison maps of all disks of a level, with errors `err n → 0`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L} {n : ℕ}

theorem level_pos (hL : Level T ω L) (n : ℕ) : 0 < (L.x n).1.1 := by have := (hL.2.1 n).1; omega

/-- The piece of a used jump. -/
def pcs {j : ℕ} (h : Used T ω L F n j) : Piece (L.x n).1 := (num_ready F n j h.1 h.2).2.1.choose
theorem pcs_get {j : ℕ} (h : Used T ω L F n j) : (L.pieces n)[L.step j n]? = some (pcs h) := (num_ready F n j h.1 h.2).2.1.choose_spec.1
theorem pcs_pos {j : ℕ} (h : Used T ω L F n j) : 0 < (pcs h).filling.1 := (num_ready F n j h.1 h.2).2.1.choose_spec.2
/-- Its frame. -/
def frm {j : ℕ} (h : Used T ω L F n j) : Frame (pcs h).filling := F n _ _ (pcs_get h) (pcs_pos h)

/-- The matched pieces of one disk. -/
def kit (hL : Level T ω L) (V : Vals T ω L) (hg : V.g = gv T ω L F) (hf : ∀ n a, V.f n a ∈ Metric.closedBall (0 : ℂ) 1)
    {J : JoinedDisk (L.x n).1.1 (L.x n).1.2} (hJ : J.Exact) : Kit J where
  κ := {j // Used T ω L F n j}
  Q k := (pcs k.2).filling
  u k := (pcs k.2).dart
  K k := (frm k.2).cap
  Φ k := ph T ω k.1 (frm k.2)
  f := V.f n
  pos := level_pos hL n
  hJ := hJ
  hK k := (frm k.2).exact
  emb k := (V.fill n).emb _ _ (pcs_get k.2)
  disj k k' a a' h := Subtype.ext (used_inj k.2 k'.2 ((V.fill n).disj _ _ _ _ a a' (pcs_get k.2) (pcs_get k'.2) h))
  cont k := ph_cont hL k.2.2 _
  ball k := fun x hx => image_sub hL k.2.2 (ph_image _ _ hx)
  vf := (V.fill n).vf
  fball := hf n
  val k a := by rw [(V.fill n).piece _ _ a (pcs_get k.2), hg]; exact gv_used k.2 (pcs_get k.2) (pcs_pos k.2) a

theorem kit_small (hL : Level T ω L) (V : Vals T ω L) (hg : V.g = gv T ω L F) (hf : ∀ n a, V.f n a ∈ Metric.closedBall (0 : ℂ) 1)
    {J : JoinedDisk (L.x n).1.1 (L.x n).1.2} (hJ : J.Exact) : (kit hL V hg hf hJ).RingSmall (2 * err T ω L F n) := by
  intro k i b t ht p q hp hq
  have h1 := (num_ready F n k.1 k.2.1 k.2.2).2.2.1 _ (pcs_get k.2) (pcs_pos k.2) _ _ _ (ringFlag_iff.2 ⟨i.isLt, ht⟩)
  have h2 := h1 p hp
  have h3 := h1 q hq
  refine (dist_triangle_right _ _ _).trans ((add_le_add h2.le h3.le).trans ?_)
  unfold err; rw [two_mul]

/-- What the comparison map of one disk does. -/
structure Painted (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L) (V : Vals T ω L) (n : ℕ)
    (J : JoinedDisk (L.x n).1.1 (L.x n).1.2) (hp : 0 < (L.x n).1.1) (G : Cap J → ℂ) : Prop where
  cont : Continuous G
  ball : ∀ x, G x ∈ Metric.closedBall (0 : ℂ) 1
  orig : ∀ a, dist (G (origin J a)) (V.f n a) < err T ω L F n
  same : ∀ j (_ : Used T ω L F n j) P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1) t t',
    SameFlag J P (F n _ P h hp).cap t t' → ∀ p,
      dist (G (spot J t' (samePoint t t' p))) (ph T ω j (F n _ P h hp) (spot (F n _ P h hp).cap t p)) < err T ω L F n
  rim : ∀ i b t, RFlag J i b t → ∀ p, ST1.barycentric p 2 ≤ 1 / 3 → dist (G (spot J t p)) (V.f n (slot (L.x n).1.2 hp i.val)) <
    err T ω L F n + 3 * (2 * err T ω L F n + dist (V.f n (slot (L.x n).1.2 hp i.val)) (V.f n (slot (L.x n).1.2 hp (i.val + 1))))
  free : ∀ t' d, J.darts (.inl t') = .inl (.inl d) → (∀ j P, Used T ω L F n j → (L.pieces n)[L.step j n]? = some P → ∀ a, P.dart a ≠ d) →
    ∃ d', diskCrossed (L.x n).1.2 d' ∧ (∀ j P, Used T ω L F n j → (L.pieces n)[L.step j n]? = some P → ∀ a, P.dart a ≠ d') ∧
      ∀ p, dist (G (spot J t' p)) (V.f n d) < err T ω L F n + 3 * (2 * err T ω L F n +
        (dist (V.f n d) (V.f n (diskFlip _ d)) + dist (V.f n d') (V.f n (diskFlip _ d'))))

theorem pcs_eq {j : ℕ} (h : Used T ω L F n j) {P : Piece (L.x n).1} (hP : (L.pieces n)[L.step j n]? = some P) : P = pcs h := by
  have := pcs_get h; rw [hP] at this; exact Option.some.inj this

theorem exists_painted (hL : Level T ω L) (V : Vals T ω L) (hg : V.g = gv T ω L F)
    (hf : ∀ n a, V.f n a ∈ Metric.closedBall (0 : ℂ) 1) {J : JoinedDisk (L.x n).1.1 (L.x n).1.2} (hJ : J.Exact) :
    ∃ G : Cap J → ℂ, Painted T ω L F V n J (level_pos hL n) G := by
  obtain ⟨G, h1, h2, h3, h4, h5, h6⟩ := (kit hL V hg hf hJ).brush (err_pos (T := T) (ω := ω) F n) (by have := err_pos (T := T) (ω := ω) F n; positivity)
    (kit_small hL V hg hf hJ)
  refine ⟨G, h1, h2, h3, ?_, h5, ?_⟩
  · intro j hj P h hp t t' hs p
    obtain rfl := pcs_eq hj h
    exact h4 ⟨j, hj⟩ t t' hs p
  · intro t' d hd hu
    obtain ⟨d', -, k1, k2, k3⟩ := h6 t' d hd fun k a => hu k.1 _ k.2 (pcs_get k.2) a
    refine ⟨d', k1, fun j P hj h a => ?_, k3⟩
    obtain rfl := pcs_eq hj h
    exact k2 ⟨j, hj⟩ a

/-- Points of the cells of the darts. -/
theorem mem_cell {D : Filling} {J : JoinedDisk D.1 D.2} {d : DiskDart D.2} {u : Cap J} (hu : u ∈ dartCell J d) :
    (∃ t p, J.darts (.inl t) = .inl (.inl d) ∧ u = spot J t p) ∨ u = origin J d := by
  unfold dartCell at hu
  unfold origin
  rcases e : J.darts.symm (.inl (.inl d)) with t | q
  · rw [e] at hu
    obtain ⟨p, rfl⟩ := hu
    exact .inl ⟨t, p, by rw [← e, Equiv.apply_symm_apply], rfl⟩
  · rw [e] at hu; exact .inr hu

end CriticalFK.P489
