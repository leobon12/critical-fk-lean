import CriticalFK.P182Cut
import CriticalFK.P182Dict

/-! The cut at two equal boundary occurrences as a bijection of the disks of S03,
with volume, loops and all equalities of boundary occurrences. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P182
open ST1 S03 S09

theorem boundaryEqual_mod {p : ℕ} (D : Disk p) (s t : ℕ) :
    boundaryEqual D s t ↔ boundaryEqual D (s % p) (t % p) := by
  cases D with
  | inl u => exact Iff.rfl
  | inr D => rw [← rawD_beq, ← rawD_beq]; exact Raw.beq_mod _ (rawD_isDisk D) s t

theorem boundaryEqual_symm {p : ℕ} (D : Disk p) (s t : ℕ) :
    boundaryEqual D s t ↔ boundaryEqual D t s := by
  cases D with
  | inl u => exact Iff.rfl
  | inr D => exact eq_comm

def posEquiv {p : ℕ} (hp : 0 < p) : PositiveDisk p ≃ Disk p where
  toFun := .inr
  invFun D := match D with
    | .inl u => absurd u.property hp.ne'
    | .inr T => T
  left_inv _ := rfl
  right_inv D := by
    rcases D with ⟨u, hu⟩ | T
    · omega
    · rfl

section
variable {p i d : ℕ}

/-- `D`, read from occurrence `i`, is the wedge of the two disks. -/
def CutRel (i : ℕ) (D : PositiveDisk p) (x : PositiveDisk d × PositiveDisk (p - d)) : Prop :=
  Nonempty (((rawD x.1).glue (rawD x.2)).Iso ((rawD D).reroot i))

theorem cutRel_exists (hd : 0 < d) (hdp : d < p) (D : PositiveDisk p)
    (h : (rawD D).beq i (i + d)) : ∃ x : PositiveDisk d × PositiveDisk (p - d), CutRel i D x := by
  obtain ⟨P, M₁, M₂, h1, h2, ⟨j⟩⟩ := exists_cut ((rawD D).reroot i)
    (Raw.reroot_isDisk _ (rawD_isDisk D) i) hd hdp ((Raw.reroot_beq _ _ _ _).mpr h)
  obtain ⟨D₁, ⟨j₁⟩⟩ := rawD_surjective M₁ h1
  obtain ⟨D₂, ⟨j₂⟩⟩ := rawD_surjective M₂ h2
  exact ⟨(D₁, D₂), ⟨(j₁.symm.glue j₂.symm).trans j⟩⟩

theorem cutRel_right_unique {D : PositiveDisk p} {x y : PositiveDisk d × PositiveDisk (p - d)}
    (h : CutRel i D x) (h' : CutRel i D y) : x = y := by
  obtain ⟨j⟩ := h
  obtain ⟨j'⟩ := h'
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := Raw.glue_iso_split (rawD_isDisk x.1) (rawD_isDisk x.2)
    (rawD_isDisk y.1) (rawD_isDisk y.2) (j.trans j'.symm)
  exact Prod.ext (rawD_injective a) (rawD_injective b)

theorem cutRel_left_unique {D E : PositiveDisk p} {x : PositiveDisk d × PositiveDisk (p - d)}
    (h : CutRel i D x) (h' : CutRel i E x) : D = E := by
  obtain ⟨j⟩ := h
  obtain ⟨j'⟩ := h'
  exact rawD_injective (Raw.Iso.ofReroot i (j.symm.trans j'))

theorem cutRel_surjective (hi : i < p) (hdp : d < p)
    (x : PositiveDisk d × PositiveDisk (p - d)) : ∃ D : PositiveDisk p, CutRel i D x := by
  have h := Raw.glue_isDisk _ _ (rawD_isDisk x.1) (rawD_isDisk x.2)
  rw [Nat.add_sub_cancel' hdp.le] at h
  obtain ⟨D, ⟨j⟩⟩ := rawD_surjective _ (Raw.reroot_isDisk _ h (p - i))
  refine ⟨D, ⟨?_⟩⟩
  have := j.reroot i
  rwa [Raw.reroot_full _ h hi.le] at this

theorem cutRel_beq {D : PositiveDisk p} {x : PositiveDisk d × PositiveDisk (p - d)}
    (h : CutRel i D x) (s t : ℕ) :
    (rawD D).beq (i + s) (i + t) ↔ ((rawD x.1).glue (rawD x.2)).beq s t := by
  obtain ⟨j⟩ := h
  rw [← Raw.reroot_beq, j.beq_iff]

theorem cutRel_event {D : PositiveDisk p} {x : PositiveDisk d × PositiveDisk (p - d)}
    (h : CutRel i D x) : (rawD D).beq i (i + d) := by
  have h1 := rawD_isDisk x.1
  have h2 := rawD_isDisk x.2
  exact (cutRel_beq h 0 (d + 0)).mpr ((Raw.glue_beq_lr _ _ h1 h2 h1.pos h2.pos).mpr ⟨.rfl, .rfl⟩)

def posCut (hi : i < p) (hd : 0 < d) (hdp : d < p) :
    {D : PositiveDisk p // (rawD D).beq i (i + d)} ≃ PositiveDisk d × PositiveDisk (p - d) :=
  Equiv.ofBijective (fun D => (cutRel_exists hd hdp D.val D.property).choose) ⟨by
    intro D E h
    have h1 := (cutRel_exists hd hdp D.val D.property).choose_spec
    have h2 := (cutRel_exists hd hdp E.val E.property).choose_spec
    dsimp only at h
    rw [h] at h1
    exact Subtype.ext (cutRel_left_unique h1 h2), by
    intro x
    obtain ⟨D, hD⟩ := cutRel_surjective hi hdp x
    exact ⟨⟨D, cutRel_event hD⟩, cutRel_right_unique
      (cutRel_exists hd hdp D (cutRel_event hD)).choose_spec hD⟩⟩

theorem posCut_spec (hi : i < p) (hd : 0 < d) (hdp : d < p)
    (D : {D : PositiveDisk p // (rawD D).beq i (i + d)}) :
    CutRel i D.val (posCut hi hd hdp D) := (cutRel_exists hd hdp D.val D.property).choose_spec
end

/-- What is kept by the cut at the occurrences `i` and `i + d`. -/
structure CutSpec {p d : ℕ} (i : ℕ) (D : Disk p) (x : Disk d × Disk (p - d)) : Prop where
  volume : diskVolume D = diskVolume x.1 + diskVolume x.2
  loops : diskLoops D = diskLoops x.1 + diskLoops x.2
  inner : ∀ s t, s < d → t < d → (boundaryEqual D (i + s) (i + t) ↔ boundaryEqual x.1 s t)
  outer : ∀ s t, s < p - d → t < p - d →
    (boundaryEqual D (i + (d + s)) (i + (d + t)) ↔ boundaryEqual x.2 s t)
  mixed : ∀ s t, s < d → t < p - d →
    (boundaryEqual D (i + s) (i + (d + t)) ↔ boundaryEqual x.1 0 s ∧ boundaryEqual x.2 0 t)

theorem cutRel_spec {p i d : ℕ} {D : PositiveDisk p} {x : PositiveDisk d × PositiveDisk (p - d)}
    (h : CutRel i D x) : CutSpec i (.inr D : Disk p) (.inr x.1, .inr x.2) := by
  have h1 := rawD_isDisk x.1
  have h2 := rawD_isDisk x.2
  constructor
  · obtain ⟨j⟩ := h
    simp only [← rawD_vol]
    rw [← Raw.glue_vol, j.vol_eq]; rfl
  · obtain ⟨j⟩ := h
    simp only [← rawD_loops]
    rw [← Raw.glue_loops _ _ h1 h2, j.loops_eq]; rfl
  · intro s t hs ht
    rw [← rawD_beq, ← rawD_beq, cutRel_beq h, Raw.glue_beq_l _ _ h1 hs ht]
  · intro s t hs ht
    rw [← rawD_beq, ← rawD_beq, cutRel_beq h, Raw.glue_beq_r _ _ h1 h2 hs ht]
  · intro s t hs ht
    rw [← rawD_beq, ← rawD_beq, ← rawD_beq, cutRel_beq h, Raw.glue_beq_lr _ _ h1 h2 hs ht]

/-- The cut of the disks of S03; any second index `j` with the residue of `i + d`. -/
theorem exists_diskCut {p i d j : ℕ} (hi : i < p) (hd : 0 < d) (hdp : d < p) (hj : j = (i + d) % p) :
    ∃ cut : {D : Disk p // boundaryEqual D i j} ≃ Disk d × Disk (p - d),
      ∀ D, CutSpec i D.val (cut D) := by
  have he : ∀ D : PositiveDisk p, (rawD D).beq i (i + d) ↔ boundaryEqual (.inr D : Disk p) i j := by
    intro D
    rw [rawD_beq, boundaryEqual_mod, Nat.mod_eq_of_lt hi, ← hj]
  let e₀ : {D : PositiveDisk p // (rawD D).beq i (i + d)} ≃ {D : Disk p // boundaryEqual D i j} :=
    (posEquiv (by omega)).subtypeEquiv he
  refine ⟨e₀.symm.trans ((posCut hi hd hdp).trans
    (Equiv.prodCongr (posEquiv hd) (posEquiv (by omega)))), fun D => ?_⟩
  obtain ⟨E, rfl⟩ := e₀.surjective D
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact cutRel_spec (posCut_spec hi hd hdp E)
end CriticalFK.P182
