import CriticalFK.P70Colored

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

structure MapRelabelling {n : ℕ+} (M N : Decorated n) where
  darts : Equiv.Perm (Dart n)
  root_eq : darts (root n) = root n
  flip : ∀ d, darts (edgeFlip n d) = edgeFlip n (darts d)
  rotation : ∀ d, darts (M.1.val d) = N.1.val (darts d)
  occupied : ∀ d, d.1 ∈ M.2 ↔ (darts d).1 ∈ N.2

namespace MapRelabelling
variable {n : ℕ+} {M N : Decorated n} (r : MapRelabelling M N)

def flags : Flag n ≃ Flag n := Equiv.prodCongr r.darts (Equiv.refl Bool)

theorem flags_apply (t : Flag n) : r.flags t = (r.darts t.1, t.2) := rfl

theorem across_map (i : Fin 3) (t : Flag n) :
    r.flags (across M.1.val i t) = across N.1.val i (r.flags t) := by
  fin_cases i
  · simp [across_zero, flags_apply, r.flip]
  · cases hb : t.2
    · simp [across_one, hb, flags_apply, r.rotation]
    · have h : r.darts (M.1.val.symm t.1) = N.1.val.symm (r.darts t.1) := by
        apply N.1.val.injective
        rw [← r.rotation, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp [across_one, hb, flags_apply, h]
  · simp [across_two, flags_apply]

theorem seam_map (t : Flag n) : r.flags (seam M t) = seam N (r.flags t) := by
  unfold seam
  rw [← r.across_map]
  congr 2
  exact if_congr (r.occupied t.1) rfl rfl

theorem firstFlag_map (t : Flag n) : firstFlag N (r.flags t) ↔ firstFlag M t := by
  simp [firstFlag, flags, ← r.occupied]

def triangles : TutteTriangle M ≃ TutteTriangle N :=
  ((triangleEquivDart M).trans r.darts).trans (triangleEquivDart N).symm

theorem triangleFlag_map (q : TutteTriangle M) :
    triangleFlag N (r.triangles q) = r.flags (triangleFlag M q) := by
  apply Prod.ext
  · change triangleEquivDart N (r.triangles q) = r.darts (triangleEquivDart M q)
    simp [triangles]
  · have hn := triangleFlag_first N (r.triangles q)
    have hm := (r.firstFlag_map (triangleFlag M q)).mpr (triangleFlag_first M q)
    have hd : (triangleFlag N (r.triangles q)).1 = (r.flags (triangleFlag M q)).1 := by
      change triangleEquivDart N (r.triangles q) = r.darts (triangleEquivDart M q)
      simp [triangles]
    exact hn.trans ((congrArg (fun d : Dart n => decide (d.1 ∉ N.2)) hd).trans hm.symm)

theorem triangleOf_map (t : Flag n) : r.triangles (triangleOf M t) = triangleOf N (r.flags t) := by
  by_cases ht : firstFlag M t
  · have h := triangleOf_triangleFlag N (r.triangles (triangleOf M t))
    rw [r.triangleFlag_map, triangleFlag_of_first M t ht] at h
    exact h.symm
  · have h := triangleOf_triangleFlag N (r.triangles (triangleOf M t))
    rw [r.triangleFlag_map, triangleFlag_of_second M t ht, r.seam_map, triangleOf_seam] at h
    exact h.symm

def sides : TutteSide M ≃ TutteSide N := Equiv.sumCongr r.flags r.triangles

theorem next_map (a : TutteSide M) : r.sides (tutteNext M a) = tutteNext N (r.sides a) := by
  cases a with
  | inl t =>
    by_cases ht : firstFlag M t
    · rw [tutteNext_first M t ht]
      change Sum.inl (r.flags (seam M t)) = tutteNext N (.inl (r.flags t))
      rw [tutteNext_first N _ ((r.firstFlag_map t).mpr ht), r.seam_map]
    · rw [tutteNext_second M t ht]
      change Sum.inr (r.triangles (triangleOf M t)) = tutteNext N (.inl (r.flags t))
      rw [tutteNext_second N _ (by simpa only [r.firstFlag_map] using ht), r.triangleOf_map]
  | inr q => exact congrArg Sum.inl (r.triangleFlag_map q).symm

theorem otherSeam_map (t : Flag n) :
    r.flags (otherSeam M t) = otherSeam N (r.flags t) := by
  unfold otherSeam
  rw [← r.across_map]
  congr 2
  exact if_congr (r.occupied t.1) rfl rfl

theorem flip_map (a : TutteSide M) : r.sides (tutteFlip M a) = tutteFlip N (r.sides a) := by
  cases a with
  | inl t => exact congrArg Sum.inl (r.across_map 1 t)
  | inr q =>
    change Sum.inr (r.triangles (triangleOf M (otherSeam M (triangleFlag M q)))) =
      Sum.inr (triangleOf N (otherSeam N (triangleFlag N (r.triangles q))))
    rw [r.triangleOf_map, r.otherSeam_map, r.triangleFlag_map]

theorem root_map : r.sides (.inl (root n, false)) = .inl (root n, false) := by
  change Sum.inl (r.darts (root n), false) = _
  rw [r.root_eq]

end MapRelabelling

def OccurrenceEncoding.relabel {n m : ℕ+} {M N : Decorated n} {T : Decorated m}
    (enc : OccurrenceEncoding M T) (r : MapRelabelling M N) : OccurrenceEncoding N T where
  darts := enc.darts.trans r.sides
  flip a := by change r.sides (enc.darts (edgeFlip m a)) = _; rw [enc.flip, r.flip_map]; rfl
  face a := by change r.sides (enc.darts (faceRotation T.1.val a)) = _; rw [enc.face, r.next_map]; rfl
  crossed a := by
    rw [enc.crossed]
    change (∃ t, enc.darts a = .inl t) ↔ ∃ t, r.sides (enc.darts a) = .inl t
    cases h : enc.darts a <;> simp [MapRelabelling.sides]
  root_eq := by change r.sides (enc.darts (root m)) = _; rw [enc.root_eq, r.root_map]

theorem OccurrenceEncoding.targetIsom {n m : ℕ+} {M : Decorated n} {T U : Decorated m}
    (enc : OccurrenceEncoding M T) (enc' : OccurrenceEncoding M U) : Isom T U := by
  let p := enc.darts.trans enc'.darts.symm
  have hp : ∀ a, enc'.darts (p a) = enc.darts a := fun a => enc'.darts.apply_symm_apply _
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · apply enc'.darts.injective
    rw [hp, enc.root_eq, enc'.root_eq]
  · intro a; apply enc'.darts.injective
    rw [hp, enc.flip, enc'.flip, hp]
  · intro a; apply enc'.darts.injective
    rw [hp, enc.rotation, enc'.rotation, hp]
  · intro a; rw [enc.crossed, enc'.crossed, hp]

theorem tutteClass_isom {n : ℕ+} (M N : Decorated n) (h : Isom M N) :
    tutteClass M = tutteClass N := by
  obtain ⟨p, hr, hf, hv, ha⟩ := h
  apply Quotient.sound
  exact ((tutteEncoding M).relabel ⟨p, hr, hf, hv, ha⟩).targetIsom (tutteEncoding N)

theorem tutteSphere_isom {n : ℕ+} (M N : Decorated n) (h : Isom M N) :
    tutteSphere M = tutteSphere N := by
  have hc := tutteClass_isom M N h
  exact congrArg (fun T => Sigma.mk (tutteEdges n) T)
    (Subtype.ext (p := fun T => IsColoredSphere (representative T)) hc)

/-- The forward construction descends to rooted oriented map classes. -/
def tutteForward (n : ℕ+) : ST1.F n → {T : ColoredSphere // sphereVolume T = 2 * (n : ℕ)} :=
  Quotient.lift (fun M => ⟨tutteSphere M, tutteSphere_volume M⟩)
    (fun M N h => Subtype.ext (tutteSphere_isom M N h))

theorem tutteForward_representative {n : ℕ+} (M : ST1.F n) :
    (tutteForward n M).val = tutteSphere (representative M) := by
  conv_lhs => rw [← Quotient.out_eq M]
  rfl

theorem tutteForward_relation {n : ℕ+} (M : ST1.F n) :
    TutteRelation (representative M) (tutteForward n M).val := by
  rw [tutteForward_representative]
  exact tutteSphere_relation _

#print axioms tutteForward
#print axioms tutteForward_relation
end CriticalFK.P70
