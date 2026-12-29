import CriticalFK.P1490Pair
import CriticalFK.P1253Root
import CriticalFK.P160Incidence
import CriticalFK.P266Geometry

/-! P1490, second part: the map between the two cells of a disk which is embedded in two spheres. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P1490
open ST1 S03 I01 P490

section Pair
variable {m n : ℕ+} {M : Decorated m} {N : Decorated n} {F : S08.Filling}
variable {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N} {s : Flag m} {s' : Flag n} {b : Bool}

abbrev cellL (F : S08.Filling) (u : DiskDart F.2 → TutteSide M) (s : Flag m) (b : Bool) : Set (FlagSphere M.1.val) :=
  (⟨F, u, s, b⟩ : EmbeddedDisk M).cell

/-- Every point of the cell lies admissibly in a twin. -/
theorem Pair.cell_iff (h : Pair F u v s s' b) (x : FlagSphere M.1.val) :
    x ∈ cellL F u s b ↔ ∃ t t' p, Near u v t t' ∧ Adm u t p ∧ x = pt M t p := by
  have hg := P1487.good h.left
  constructor
  · rintro ((hx | hx) | ⟨h0, -⟩)
    · obtain ⟨t, ht, p, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨a, ha⟩ := (hg.flags_iff t).1 ht
      obtain ⟨t', -, h2⟩ := h.twin ha
      exact ⟨t, t', p, h2, .inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hx
      change DiskDart F.2 at a
      change x ∈ tutteSideTrace M (u a) at ha
      cases hu : u a with
      | inl t =>
        rw [hu] at ha
        obtain ⟨p, -, rfl⟩ := ha
        obtain ⟨t', -, h2⟩ := h.twin hu
        exact ⟨t, t', p, h2, .inl ⟨a, hu⟩, rfl⟩
      | inr q =>
        have hv : ∃ q', v a = .inr q' := by
          cases hv : v a with
          | inr q' => exact ⟨q', rfl⟩
          | inl t' =>
            obtain ⟨w, hw, -⟩ := h.symm.twin hv
            rw [hu] at hw; cases hw
        obtain ⟨q', hv⟩ := hv
        rw [hu] at ha
        rcases ha with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · exact ⟨_, _, p, ⟨a, q, q', hu, hv, .inl ⟨rfl, rfl⟩⟩, .inr hp, rfl⟩
        · exact ⟨_, _, p, ⟨a, q, q', hu, hv, .inr ⟨rfl, rfl⟩⟩, .inr (by rw [base_seam]; exact hp), rfl⟩
    · exact absurd h0 h.pos.ne'
  · rintro ⟨t, t', p, ⟨c, q, q', h1, -, h3⟩, ha, rfl⟩
    rcases ha with ⟨a, ha⟩ | hz
    · exact hg.range_subset ⟨a, ha⟩ ⟨p, rfl⟩
    · refine .inl (.inr (mem_iUnion.2 ⟨c, ?_⟩))
      change pt M t p ∈ tutteSideTrace M (u c)
      rw [h1]
      rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl ⟨p, hz, rfl⟩
      · rw [base_seam] at hz; exact .inr ⟨p, hz, rfl⟩

/-- The map from the left cell to the right sphere. -/
def phi (F : S08.Filling) (u : DiskDart F.2 → TutteSide M) (v : DiskDart F.2 → TutteSide N) (s' : Flag n)
    (x : FlagSphere M.1.val) : FlagSphere N.1.val :=
  if h : ∃ y, ∃ t t' p, Near u v t t' ∧ Adm u t p ∧ x = pt M t p ∧ y = pt N t' p then h.choose
  else pt N s' (triangleCorner 0)

theorem Pair.phi_eq (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} {p : Triangle} (ht : Near u v t t')
    (ha : Adm u t p) : phi F u v s' (pt M t p) = pt N t' p := by
  have hx : ∃ y, ∃ w w' q, Near u v w w' ∧ Adm u w q ∧ pt M t p = pt M w q ∧ y = pt N w' q :=
    ⟨_, t, t', p, ht, ha, rfl, rfl⟩
  unfold phi
  rw [dite_eq_left hx]
  obtain ⟨w, w', q, h1, h2, h3, h4⟩ := hx.choose_spec
  rw [h4]
  exact (h.move ht h1 ha h2 h3).symm

theorem Pair.back (h : Pair F u v s s' b) {x : FlagSphere M.1.val} (hx : x ∈ cellL F u s b) :
    phi F u v s' x ∈ cellL F v s' b ∧ phi F v u s (phi F u v s' x) = x := by
  obtain ⟨t, t', p, h1, h2, rfl⟩ := (h.cell_iff x).1 hx
  have h3 := (h.adm h1 p).1 h2
  rw [h.phi_eq h1 h2]
  exact ⟨(h.symm.cell_iff _).2 ⟨t', t, p, h1.symm, h3, rfl⟩, h.symm.phi_eq h1.symm h3⟩

theorem Pair.inj (h : Pair F u v s s' b) : InjOn (phi F u v s') (cellL F u s b) := fun x hx y hy he => by
  rw [← (h.back hx).2, ← (h.back hy).2, he]

theorem Pair.image_cell (h : Pair F u v s s' b) : phi F u v s' '' cellL F u s b = cellL F v s' b := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (h.back hx).1
  · intro hy; exact ⟨_, (h.symm.back hy).1, (h.symm.back hy).2⟩

/-- Images of subsets of one flag. -/
theorem Pair.image_part (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} (ht : Near u v t t') {A : Set Triangle}
    (hA : ∀ p ∈ A, Adm u t p) :
    phi F u v s' '' (flagInclusion M.1.val t '' A) = flagInclusion N.1.val t' '' A := by
  rw [image_image]
  exact image_congr fun p hp => h.phi_eq ht (hA p hp)

theorem Pair.image_side (h : Pair F u v s s' b) (a : DiskDart F.2) :
    phi F u v s' '' tutteSideTrace M (u a) = tutteSideTrace N (v a) := by
  cases hu : u a with
  | inl t =>
    obtain ⟨t', h1, h2⟩ := h.twin hu
    rw [h1]
    exact h.image_part h2 fun p _ => .inl ⟨a, hu⟩
  | inr q =>
    have hv : ∃ q', v a = .inr q' := by
      cases hv : v a with
      | inr q' => exact ⟨q', rfl⟩
      | inl t' =>
        obtain ⟨w, hw, -⟩ := h.symm.twin hv
        rw [hu] at hw; cases hw
    obtain ⟨q', hv⟩ := hv
    rw [hv]
    have e1 : Near u v (triangleFlag M q) (triangleFlag N q') := ⟨a, q, q', hu, hv, .inl ⟨rfl, rfl⟩⟩
    have eb := h.base e1
    change phi F u v s' '' (flagInclusion M.1.val _ '' {p | barycentric p (baseAt M (triangleFlag M q)) = 0} ∪
      flagInclusion M.1.val _ '' {p | barycentric p (baseAt M (triangleFlag M q)) = 0}) =
      flagInclusion N.1.val _ '' {p | barycentric p (baseAt N (triangleFlag N q')) = 0} ∪
      flagInclusion N.1.val _ '' {p | barycentric p (baseAt N (triangleFlag N q')) = 0}
    have a1 := h.image_part e1 (A := {p | barycentric p (baseAt M (triangleFlag M q)) = 0}) (fun p hp => .inr hp)
    have a2 := h.image_part e1.seam (A := {p | barycentric p (baseAt M (triangleFlag M q)) = 0})
      (fun p hp => .inr (by rw [base_seam]; exact hp))
    rw [image_union, a1, a2, eb]

theorem tri_compact : CompactSpace Triangle := inferInstance

theorem bary_closed (i : Fin 3) : IsClosed {p : Triangle | barycentric p i = 0} := by
  refine isClosed_eq ?_ continuous_const
  unfold barycentric
  fin_cases i <;> simp <;> fun_prop

theorem Pair.cont (h : Pair F u v s s' b) : ContinuousOn (phi F u v s') (cellL F u s b) := by
  have := P70.flagSphere_t2 M.1.val
  let I := {t : Flag m // ∃ t', Near u v t t'}
  let A : I → Set Triangle := fun t => {p | Adm u t.1 p}
  have hA : ∀ t, IsClosed (A t) := by
    intro t
    by_cases hi : ∃ a, u a = .inl t.1
    · have : A t = univ := eq_univ_of_forall fun p => .inl hi
      rw [this]; exact isClosed_univ
    · have : A t = {p | barycentric p (baseAt M t.1) = 0} := by
        ext p; exact ⟨fun hp => hp.resolve_left hi, .inr⟩
      rw [this]; exact bary_closed _
  have hc : cellL F u s b = ⋃ t : I, flagInclusion M.1.val t.1 '' A t := by
    ext x
    rw [h.cell_iff, mem_iUnion]
    constructor
    · rintro ⟨t, t', p, h1, h2, rfl⟩; exact ⟨⟨t, t', h1⟩, p, h2, rfl⟩
    · rintro ⟨⟨t, t', h1⟩, p, h2, rfl⟩; exact ⟨t, t', p, h1, h2, rfl⟩
  rw [hc]
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
    (fun t => ((hA t).isCompact.image (P84.inclusion_continuous _ _)).isClosed) fun t => ?_
  obtain ⟨t, t', h1⟩ := t
  have hq : IsQuotientMap fun p : A ⟨t, t', h1⟩ => (⟨_, p.1, p.2, rfl⟩ : flagInclusion M.1.val t '' A ⟨t, t', h1⟩) := by
    have : CompactSpace (A ⟨t, t', h1⟩) := isCompact_iff_compactSpace.1 (hA _).isCompact
    refine IsClosedMap.isQuotientMap (Continuous.isClosedMap ?_) ?_ ?_
    all_goals first
      | exact Continuous.subtype_mk ((P84.inclusion_continuous _ _).comp continuous_subtype_val) _
      | (rintro ⟨_, p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩)
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  have hr : Continuous fun p : A ⟨t, t', h1⟩ => pt N t' p.1 :=
    (P84.inclusion_continuous N.1.val t').comp continuous_subtype_val
  exact hr.congr fun p => (h.phi_eq h1 p.2).symm

end Pair
end CriticalFK.P1490
