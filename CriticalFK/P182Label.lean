import CriticalFK.P182Raw
import CriticalFK.P70PairLabels
import CriticalFK.S09DefsBoundary

/-! Dictionary between the disks of S03 and rooted maps on arbitrary dart sets,
and Euler's inequality for the latter. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P182
open ST1 S03 P73 Equiv Function

section
variable {n : ℕ+}

def rawOf (T : Decorated n) : Raw (Dart n) where
  f := faceRotation T.1.val
  e := edgeFlip n
  A := fun a => a.1 ∈ T.2
  r := root n
  ee := edgeFlip_involutive'
  ne := edgeFlip_ne'
  Ae := fun a => by rw [P70.edgeFlip_apply]

theorem rawOf_v (T : Decorated n) : (rawOf T).v = T.1.val⁻¹ := by
  ext1 a
  change T.1.val.symm (edgeFlip n (edgeFlip n a)) = _
  rw [edgeFlip_involutive']; rfl

theorem cycleCount_vertexCount (σ : Rotation n) : cycleCount σ = vertexCount σ := by
  unfold vertexCount; rw [← Nat.card_eq_fintype_card]; rfl

theorem cycleCount_inv {α : Type} [Finite α] (f : Perm α) : cycleCount f⁻¹ = cycleCount f :=
  Nat.card_congr (componentEquiv _ _ fun a b => by
    rw [permGraph_reachable_iff, permGraph_reachable_iff, Perm.sameCycle_inv])

theorem card_dart : Nat.card (Dart n) = 2 * n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Connectedness of a labelled map in terms of closed sets. -/
theorem conn_iff (M : Raw (Dart n)) (σ : Rotation n) (hf : M.f = faceRotation σ)
    (he : M.e = edgeFlip n) :
    M.Conn ↔ ∀ x y, (clusterGraph σ Finset.univ).Reachable x y := by
  have hrot : ∀ a, M.f a = σ.symm (edgeFlip n a) := fun a => by rw [hf]; rfl
  have hs : ∀ a, (clusterGraph σ Finset.univ).Reachable a (edgeFlip n a) :=
    fun a => cluster_flip σ _ a (Finset.mem_univ _)
  have hv : ∀ a, (clusterGraph σ Finset.univ).Reachable a (σ.symm a) := fun a => by
    have := cluster_rotate σ Finset.univ (σ.symm a)
    rw [Equiv.apply_symm_apply] at this; exact this.symm
  constructor
  · intro h
    have : ∀ a, (clusterGraph σ Finset.univ).Reachable M.r a := by
      refine h _ .rfl (fun a ha => ha.trans ?_) (fun a ha => ha.trans ?_)
      · rw [hrot]; exact (hs a).trans (hv _)
      · rw [he]; exact hs a
    exact fun x y => (this x).symm.trans (this y)
  · intro h S hr h1 h2 a
    have h2' : ∀ a, S a → S (edgeFlip n a) := fun a ha => by rw [← he]; exact h2 a ha
    have h3 : ∀ a, S a → S (σ.symm a) := fun a ha => by
      have := h1 _ (h2' a ha)
      rwa [hrot, edgeFlip_involutive'] at this
    have h4 : ∀ a, S a → S (σ a) := fun a ha =>
      closed_sameCycle σ⁻¹ S h3 (Perm.sameCycle_inv.mpr (sameCycle_iterate σ a 1)) ha
    obtain ⟨w⟩ := h M.r a
    clear h
    generalize M.r = b at w hr
    induction w with
    | nil => exact hr
    | cons hab _ ih =>
      apply ih
      rcases hab.2 with (h | ⟨-, h⟩) | (h | ⟨-, h⟩)
      · rw [← h]; exact h4 _ hr
      · rw [← h]; exact h2' _ hr
      · have := h3 _ hr; rwa [← h, Equiv.symm_apply_apply] at this
      · have := h2' _ hr; rwa [← h, edgeFlip_involutive'] at this

/-- Euler's inequality for a connected labelled map. -/
theorem euler_labelled (σ : Rotation n)
    (h : ∀ x y, (clusterGraph σ Finset.univ).Reachable x y) :
    vertexCount σ + vertexCount (faceRotation σ) ≤ (n : ℕ) + 2 := by
  have h1 := ribbonDefect_mono σ (Finset.subset_univ ∅)
  have h2 := k_univ_of_connected σ h
  rw [ribbonDefect_empty] at h1
  unfold ribbonDefect at h1
  rw [h2, cycleCount_boundary_univ, Finset.card_univ, Fintype.card_fin] at h1
  omega
end

section label
variable {D : Type} [Finite D] (M : Raw D)

include M in
theorem card_even : ∃ n : ℕ+, Nat.card D = 2 * (n : ℕ) := by
  let := Fintype.ofFinite D
  have hp : 0 < Nat.card D := Nat.card_pos_iff.mpr ⟨⟨M.r⟩, inferInstance⟩
  have h := Nat.card_congr (P70.pairProductEquiv M.e M.ee M.ne M.r)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  exact ⟨⟨Nat.card (P70.PairOrbit M.e M.ee), by omega⟩, by
    change _ = 2 * Nat.card (P70.PairOrbit M.e M.ee); omega⟩

def size : ℕ+ := (card_even M).choose
theorem size_spec : Nat.card D = 2 * (size M : ℕ) := (card_even M).choose_spec

def label : Dart (size M) ≃ D :=
  letI := Fintype.ofFinite D
  P70.involutionDartEquiv M.e M.ee M.ne M.r (size M)
    (by rw [← Nat.card_eq_fintype_card]; exact size_spec M)
theorem label_flip (a : Dart (size M)) : label M (edgeFlip _ a) = M.e (label M a) := by
  letI := Fintype.ofFinite D
  exact P70.involutionDartEquiv_flip M.e M.ee M.ne M.r (size M) _ a
theorem label_root : label M (root _) = M.r := by
  letI := Fintype.ofFinite D
  exact P70.involutionDartEquiv_root M.e M.ee M.ne M.r (size M) _

/-- The vertex rotation in the labels. -/
def labRot : Rotation (size M) := ((label M).trans (M.v⁻¹ : Perm D)).trans (label M).symm
theorem label_face (a : Dart (size M)) : label M (faceRotation (labRot M) a) = M.f (label M a) := by
  have h : label M (labRot M (faceRotation (labRot M) a)) = label M (edgeFlip _ a) := by
    change label M (labRot M ((labRot M).symm _)) = _
    rw [Equiv.apply_symm_apply]
  have h1 : ∀ b, label M (labRot M b) = M.v⁻¹ (label M b) := fun b =>
    (label M).apply_symm_apply _
  rw [h1, label_flip, Perm.inv_eq_iff_eq, Raw.v_apply, M.ee] at h
  exact h

def labRaw : Raw (Dart (size M)) where
  f := faceRotation (labRot M)
  e := edgeFlip _
  A := fun a => M.A (label M a)
  r := root _
  ee := edgeFlip_involutive'
  ne := edgeFlip_ne'
  Ae := fun a => by rw [label_flip, M.Ae]

def labIso : (labRaw M).Iso M where
  ψ := label M
  f := label_face M
  e := label_flip M
  A := fun _ => Iff.rfl
  r := label_root M

theorem conn_congr {D D' : Type} {M : Raw D} {N : Raw D'} (i : M.Iso N) (h : M.Conn) : N.Conn := by
  intro S hr hf he b
  obtain ⟨a, rfl⟩ := i.ψ.surjective b
  exact h (fun a => S (i.ψ a)) (by rw [i.r]; exact hr) (fun a ha => by rw [i.f]; exact hf _ ha)
    (fun a ha => by rw [i.e]; exact he _ ha) a

theorem labRot_v : (labRaw M).v = (labRot M)⁻¹ := by
  ext1 a
  change (labRot M).symm (edgeFlip _ (edgeFlip _ a)) = _
  rw [edgeFlip_involutive']; rfl

theorem lab_counts : cycleCount M.f = vertexCount (faceRotation (labRot M)) ∧
    cycleCount M.v = vertexCount (labRot M) := by
  constructor
  · rw [← cycleCount_congr _ _ (labIso M).ψ (labIso M).f]
    exact cycleCount_vertexCount _
  · rw [← cycleCount_congr _ _ (labIso M).ψ (labIso M).v, labRot_v, cycleCount_inv]
    exact cycleCount_vertexCount _

theorem lab_connected (h : M.Conn) :
    ∀ x y, (clusterGraph (labRot M) Finset.univ).Reachable x y :=
  (conn_iff (labRaw M) (labRot M) rfl rfl).mp (conn_congr (labIso M).symm h)

/-- Euler's inequality for a connected rooted map. -/
theorem euler_le (h : M.Conn) : 2 * (cycleCount M.f + cycleCount M.v) ≤ Nat.card D + 4 := by
  have := euler_labelled (labRot M) (lab_connected M h)
  rw [(lab_counts M).1, (lab_counts M).2, size_spec M]
  omega

/-- A labelled decorated map realizing a given rooted disk. -/
def labDec {p : ℕ} (h : M.IsDisk p) : Decorated (size M) :=
  (⟨labRot M, lab_connected M h.conn, by
    have := h.euler
    rw [(lab_counts M).1, (lab_counts M).2, size_spec M] at this
    omega⟩, Finset.univ.filter fun i => M.A (label M (i, false)))

theorem edge_crossed (a : Dart (size M)) : M.A (label M (a.1, false)) ↔ M.A (label M a) := by
  rcases a with ⟨i, b⟩
  cases b
  · rfl
  · have := label_flip M (i, false)
    rw [P70.edgeFlip_apply] at this
    change _ ↔ M.A (label M (i, !false))
    rw [this, M.Ae]

def labDecIso {p : ℕ} (h : M.IsDisk p) : (rawOf (labDec M h)).Iso M where
  ψ := label M
  f := label_face M
  e := label_flip M
  A := fun a => by
    change a.1 ∈ Finset.univ.filter _ ↔ _
    rw [Finset.mem_filter, edge_crossed]; simp
  r := label_root M
end label
end CriticalFK.P182
