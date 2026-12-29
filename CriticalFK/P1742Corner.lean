import CriticalFK.P1257Initial
import CriticalFK.P1257RedContact
import CriticalFK.P1284Transfer
import CriticalFK.P1260Links

/-! P1742, corners of the flag sphere and orbits of the vertex rotation on the Tutte sides; the joined
sphere of a disk with a boundary of EITHER colour: the ring flags lie at the cap point, every other
corner is a corner of the disk, and two darts of the disk with the same corner are in one orbit of
the disk. No hypotheses. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1742
open ST1 S03 I01 P490

section Sphere
variable {n : ℕ+} (M : Decorated n)

theorem origin_rotate (a : TutteSide M) : sideOrigin M (P70.tutteRotate M a) = sideOrigin M a := by
  rw [P70.tutteRotate_apply, ← origin_end, P70.tutteNext_cube]

theorem flag_iff (t u : Flag n) : pt M t (triangleCorner (cr t.2)) = pt M u (triangleCorner (cr u.2)) ↔
    P70.sideVertex M (.inl t) = P70.sideVertex M (.inl u) := by
  refine (P266.corner_eq_iff M.1.val (t, cr t.2) (u, cr u.2)).trans ?_
  obtain ⟨d, b⟩ := t
  obtain ⟨e, c⟩ := u
  cases b <;> cases c <;> simp [P266.label, P70.sideVertex, cr, -SimpleGraph.ConnectedComponent.eq]

theorem origin_iff (x y : TutteSide M) :
    sideOrigin M x = sideOrigin M y ↔ P70.sideVertex M x = P70.sideVertex M y := by
  have key : ∀ x, sideOrigin M x = sideOrigin M (.inl (P70.sideAnchor M x)) := by
    rintro (t | q)
    · rfl
    · rw [← origin_rotate, P70.tutteRotate_base]; rfl
  rw [key x, key y, ← P70.sideVertex_anchor M x, ← P70.sideVertex_anchor M y]
  exact flag_iff M _ _

/-- A function on the sides which is constant on turns is a function of the corner. -/
theorem orbit {β : Type*} (F : TutteSide M → β) (hF : ∀ a, F (tutteNext M (tutteFlip M a)) = F a)
    {x y : TutteSide M} (h : sideOrigin M x = sideOrigin M y) : F x = F y := by
  have hr : ∀ a, F (P70.tutteRotate M a) = F a := by
    intro a
    rw [← hF (P70.tutteRotate M a), P70.tutteRotate_apply, P70.tutteFlip_involutive, P70.tutteNext_cube]
  obtain ⟨w⟩ := (P70.tutteVertex_reachable_iff M x y).2 ((origin_iff M x y).1 h)
  clear h
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [← ih]
    rcases h.2 with h | h
    · rw [← h, hr]
    · rw [← h, hr]

theorem color_of_origin {x y : TutteSide M} (h : sideOrigin M x = sideOrigin M y) :
    P70.sideColor M x = P70.sideColor M y := orbit M _ (P656.color_turn (M := M)) h

/-- Two flags with a common point share every corner at which the point has a positive coordinate. -/
theorem share {t u : Flag n} {p q : Triangle} (h : pt M t p = pt M u q) {i : Fin 3}
    (hi : barycentric p i ≠ 0) : P266.label M.1.val (t, i) = P266.label M.1.val (u, i) := by
  have key : ∀ s s' : Flag n, P368.Chain M.1.val p s s' →
      P266.label M.1.val (s, i) = P266.label M.1.val (s', i) := by
    intro s s' hs
    induction hs with
    | rel s s' hs =>
      obtain ⟨k, hk, rfl⟩ := hs
      refine (P266.label_across M.1.val s i k ?_).symm
      have : i ≠ k := by rintro rfl; exact hi hk
      rw [bary_corner, ite_eq_right this]
    | refl s => rfl
    | symm s s' _ ih => exact ih.symm
    | trans s s' s'' _ _ h1 h2 => exact h1.trans h2
  exact key _ _ (P368.chain_of_eq M.1.val h).2

theorem share_corner {t u : Flag n} {p q : Triangle} (h : pt M t p = pt M u q) {i : Fin 3}
    (hi : barycentric p i ≠ 0) : pt M t (triangleCorner i) = pt M u (triangleCorner i) :=
  (P266.corner_eq_iff M.1.val (t, i) (u, i)).2 (share M h hi)

theorem share_bary {t u : Flag n} {p q : Triangle} (h : pt M t p = pt M u q) : p = q :=
  (P368.chain_of_eq M.1.val h).1

theorem bary_exists (p : Triangle) : ∃ i, barycentric p i ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : 1 - p.val.1 - p.val.2 = 0 := h 0
  have h1 : p.val.1 = 0 := h 1
  have h2 : p.val.2 = 0 := h 2
  rw [h1, h2] at h0; norm_num at h0
end Sphere

section Cap
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D}

abbrev mp (J : JoinedDisk p D) : Decorated (ST4.size J.index) := representative J.sample.1
/-- A dart of the disk in the joined sphere. -/
abbrev inn (J : JoinedDisk p D) (a : DiskDart D) : TutteSide (mp J) := J.interior.dart a
abbrev RingFlag (J : JoinedDisk p D) (t : Flag (ST4.size J.index)) : Prop := P490.Ring (D := ⟨p, D⟩) J t
/-- The point of the cap, for both colours. -/
def cap (J : JoinedDisk p D) : FlagSphere (mp J).1.val := sideOrigin (mp J) (tutteFlip (mp J) (.inl J.anchor))

theorem cap_red (h : Coloured.ExactAt true J) : cap J = Coloured.capPoint J := by
  unfold cap
  rw [flip_origin, h.1]
  exact P368.V_eq _ J.anchor

theorem geo (h : Coloured.ExactAt red J) : P506.DiskGeometry (Coloured.interiorAt red J) :=
  P1257.Initial.Gap1_of red p D J h

theorem ring_seam_iff (h : Coloured.ExactAt red J) (t) : RingFlag J (seam (mp J) t) ↔ RingFlag J t := by
  have key : ∀ t, RingFlag J t → RingFlag J (seam (mp J) t) := by
    rintro t ⟨⟨i, b⟩, ht⟩
    cases b
    · exact ⟨_, P1257.Initial.ring_seam' (D := ⟨p, D⟩) h ht⟩
    · exact ⟨_, (P1257.Initial.ring_seam (D := ⟨p, D⟩) h ht).2⟩
  exact ⟨fun ht => by have := key _ ht; rwa [P70.seam_involutive] at this, key t⟩

theorem ring_one (h : Coloured.ExactAt red J) {t} (ht : RingFlag J t) :
    RingFlag J (across (mp J).1.val 1 t) := by
  obtain ⟨⟨i, b⟩, ht⟩ := ht
  have h1 := h.2.1 (.inl t)
  rw [ht] at h1
  cases b <;> exact ⟨_, h1⟩

/-- All ring flags have their corner of the inner colour at the cap point. -/
theorem ring_cap (h : Coloured.ExactAt red J) {t} (ht : RingFlag J t) :
    pt (mp J) t (triangleCorner (cr (!red))) = cap J := by
  refine P1257.Initial.ring_ind (D := ⟨p, D⟩) h
    (Q := fun t => pt (mp J) t (triangleCorner (cr (!red))) = cap J) ?_ ?_ ?_ ht
  · change _ = sideOrigin _ _
    rw [flip_origin, h.1]
  · intro t _ hq; rw [← hq]; exact one_corner (mp J) t _
  · intro t ht hq
    rw [← hq]
    have hb := P1257.Initial.ring_bit (D := ⟨p, D⟩) h ht
    by_cases hf : P70.firstFlag (mp J) t
    · have := seam_corner (mp J) hf
      rwa [hb.2 hf] at this
    · have hf' : P70.firstFlag (mp J) (seam (mp J) t) := by rw [P70.firstFlag_seam]; exact hf
      have hr := (P1257.Initial.ring_bit (D := ⟨p, D⟩) h ((ring_seam_iff h t).2 ht)).2 hf'
      have := seam_corner (mp J) hf'
      rw [P70.seam_involutive, hr] at this
      exact this.symm

/-- A crossed side which is no ring flag is a dart of the disk. -/
theorem disk_or_ring (_ : Coloured.ExactAt red J) (t : Flag (ST4.size J.index)) :
    (∃ a, inn J a = .inl t) ∨ RingFlag J t := by
  rcases hx : J.darts (.inl t) with (a | a) | y
  · exact .inl ⟨a, by change J.darts.symm _ = _; rw [← hx, Equiv.symm_apply_apply]⟩
  · exact Fin.elim0 a
  · exact .inr ⟨y, hx⟩

/-- Every uncrossed side is a dart of the disk. -/
theorem base_in (h : Coloured.ExactAt red J) (q : TutteTriangle (mp J)) : ∃ a, inn J a = .inr q := by
  rcases hx : J.darts (.inr q) with (a | a) | y
  · exact ⟨a, by change J.darts.symm _ = _; rw [← hx, Equiv.symm_apply_apply]⟩
  · exact Fin.elim0 a
  · obtain ⟨t, ht⟩ := (h.2.2.2.1 (.inr q)).2 (by rw [hx]; trivial)
    cases ht

theorem darts_inn (a : DiskDart D) : J.darts (inn J a) = .inl (.inl a) := J.darts.apply_symm_apply _

theorem inn_of {x : TutteSide (mp J)} {a : DiskDart D} (h : J.darts x = .inl (.inl a)) : inn J a = x := by
  change J.darts.symm _ = _; rw [← h, Equiv.symm_apply_apply]

/-- A function on the darts of the disk which is constant on turns extends to the joined sphere, with
the value `none` at the cap point. -/
theorem lift {β : Type*} (h : Coloured.ExactAt red J) (v : DiskDart D → β)
    (hv : ∀ a, v (diskNext D (diskFlip D a)) = v a) : ∃ F : TutteSide (mp J) → Option β,
      (∀ a, F (tutteNext (mp J) (tutteFlip (mp J) a)) = F a) ∧ (∀ a, F (inn J a) = some (v a)) ∧
      F (tutteFlip (mp J) (.inl J.anchor)) = none := by
  let G : RingDart D pointDisk → Option β
    | .inl (.inl a) => some (v a)
    | .inl (.inr a) => Fin.elim0 a
    | .inr (i, true) => (boundaryDart D (i.val + 1)).map v
    | .inr (_, false) => none
  refine ⟨fun x => G (J.darts x), ?_, fun a => by simp only [darts_inn, G], ?_⟩
  · intro x
    rcases hx : J.darts x with (a | a) | ⟨i, b⟩
    · have hy : J.darts (tutteFlip (mp J) x) = .inl (.inl (diskFlip D a)) := by rw [h.2.1, hx]; rfl
      rcases P1257.Initial.darts_next (D := ⟨p, D⟩) h hy with ⟨i, h1, h2⟩ | ⟨-, h2⟩
      · simp only [hx, h2, G]
        have h3 : boundaryDart D (i.val + 1) = some (diskNext D (diskFlip D a)) := bd_next D h1
        rw [h3, Option.map_some, hv]
      · simp only [hx, h2, G]; exact congrArg some (hv a)
    · exact Fin.elim0 a
    · cases b
      · have hy : J.darts (tutteFlip (mp J) x) = .inr (cyclicPrev i, true) := by rw [h.2.1, hx]; rfl
        have h2 : J.darts (tutteNext (mp J) (tutteFlip (mp J) x)) = .inr (cyclicPrev i, false) := by
          rw [h.2.2.1, hy]; exact cap_next (D := ⟨p, D⟩)
        simp only [hx, h2, G]
      · have hy : J.darts (tutteFlip (mp J) x) = .inr (cyclicNext i, false) := by rw [h.2.1, hx]; rfl
        obtain ⟨d, h1, h2⟩ := P1257.Initial.ring_base (D := ⟨p, D⟩) h hy
        have h3 : boundaryDart D (i.val + 1) = some d := by
          rw [← h1, ← P160.boundary_mod]; rfl
        simp only [hx, h2, G, h3, Option.map_some]
  · obtain ⟨i, -, hi⟩ := h.2.2.2.2
    have : J.darts (tutteFlip (mp J) (.inl J.anchor)) = .inr (cyclicNext i, false) := by
      rw [h.2.1, hi]; rfl
    simp only [this, G]

/-- Darts of the disk with the same corner in the joined sphere have the same value. -/
theorem corner_eq_of {β : Type*} (h : Coloured.ExactAt red J) (v : DiskDart D → β)
    (hv : ∀ a, v (diskNext D (diskFlip D a)) = v a) {a b : DiskDart D}
    (hab : sideOrigin (mp J) (inn J a) = sideOrigin (mp J) (inn J b)) : v a = v b := by
  obtain ⟨F, h1, h2, -⟩ := lift h v hv
  have := orbit (mp J) F h1 hab
  rw [h2, h2] at this
  exact Option.some.inj this

theorem ne_cap (h : Coloured.ExactAt red J) (a : DiskDart D) : sideOrigin (mp J) (inn J a) ≠ cap J := by
  intro he
  obtain ⟨F, h1, h2, h3⟩ := lift h (fun _ => ()) (fun _ => rfl)
  have := orbit (mp J) F h1 he
  rw [h2, h3] at this; cases this

theorem inn_flip (h : Coloured.ExactAt red J) (a : DiskDart D) :
    tutteFlip (mp J) (inn J a) = inn J (diskFlip D a) := ((geo h).flip a).symm

/-- The links `(i, false)` of the ring start at the cap point. -/
theorem link_cap (h : Coloured.ExactAt red J) {x : TutteSide (mp J)} {i : Fin (p+0)}
    (hx : J.darts x = .inr (i, false)) : sideOrigin (mp J) x = cap J := by
  obtain ⟨t, rfl⟩ := (h.2.2.2.1 x).2 (by rw [hx]; trivial)
  have hr : RingFlag J t := ⟨_, hx⟩
  have h2 : t.2 = !red := by
    have h3 := P1257.Initial.ring_bit (D := ⟨p, D⟩) h hr
    have h4 := (P1257.Initial.ring_seam (D := ⟨p, D⟩) h (P1257.Initial.ring_seam' (D := ⟨p, D⟩) h hx)).1
    rw [P70.firstFlag_seam] at h4
    have := fun e => h4 (h3.1 e)
    cases hb : t.2 <;> cases red <;> simp_all
  rw [← ring_cap h hr, ← h2]; rfl

/-- A corner of the sphere is a corner of the disk or the cap point. -/
theorem corner_in (h : Coloured.ExactAt red J) (x : TutteSide (mp J)) (hx : sideOrigin (mp J) x ≠ cap J) :
    ∃ a, sideOrigin (mp J) (inn J a) = sideOrigin (mp J) x := by
  rcases x with t | q
  · rcases disk_or_ring h t with ⟨a, ha⟩ | ⟨⟨i, b⟩, ht⟩
    · exact ⟨a, by rw [ha]⟩
    · cases b
      · exact absurd (link_cap h ht) hx
      · obtain ⟨d, -, h2⟩ := P1257.Initial.link_origin (D := ⟨p, D⟩) h ht
        exact ⟨d, h2⟩
  · obtain ⟨a, ha⟩ := base_in h q
    exact ⟨a, by rw [ha]⟩

/-- Both corners of a dart of the disk are different from the cap point. -/
theorem flag_ne_cap (h : Coloured.ExactAt red J) {t} (ht : ¬ RingFlag J t) (b : Bool) :
    pt (mp J) t (triangleCorner (cr b)) ≠ cap J := by
  obtain ⟨a, ha⟩ := (disk_or_ring h t).resolve_right ht
  have h1 := ne_cap h a
  have h2 := ne_cap h (diskFlip D a)
  rw [← inn_flip h, ha, flip_origin] at h2
  rw [ha, origin_inl] at h1
  cases b <;> cases hb : t.2 <;> rw [hb] at h1 h2 <;> assumption

theorem ring_iff (h : Coloured.ExactAt red J) (t) :
    RingFlag J t ↔ pt (mp J) t (triangleCorner (cr (!red))) = cap J :=
  ⟨ring_cap h, fun he => by_contra fun hn => flag_ne_cap h hn _ he⟩

/-- A point of the closed disk which is not on the side opposite to the inner corner sees an inner
corner different from the cap point, in every flag which contains it. -/
theorem cell_ne_cap (h : Coloured.ExactAt red J) {t : Flag (ST4.size J.index)} {q : Triangle}
    (hz : pt (mp J) t q ∈ (Coloured.interiorAt red J).cell) (hq : barycentric q (cr (!red)) ≠ 0) :
    ¬ RingFlag J t := by
  have move : ∀ {u q'}, pt (mp J) u q' = pt (mp J) t q → ¬ RingFlag J u → ¬ RingFlag J t := by
    intro u q' he hu
    have h1 := share_corner (mp J) he.symm hq
    rw [ring_iff h, h1, ← ring_iff h]; exact hu
  have dart : ∀ {a u}, inn J a = .inl u → ¬ RingFlag J u := by
    rintro a u ha ⟨y, hy⟩
    rw [← ha, darts_inn] at hy; cases hy
  rcases hz with (hc | hc) | ⟨h0, -⟩
  · obtain ⟨u, ⟨a, -, w, hw, he⟩, q', hq'⟩ := mem_iUnion₂.1 hc
    refine move hq' ?_
    have hw' := dart hw
    rcases (P70.triangleOf_eq_iff _ _ _).1 he with rfl | rfl
    · exact hw'
    · exact fun hr => hw' ((ring_seam_iff h _).1 hr)
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hc
    change DiskDart D at a
    change _ ∈ tutteSideTrace (mp J) (inn J a) at ha
    cases hx : inn J a with
    | inl u =>
      rw [hx] at ha
      obtain ⟨q', -, hq'⟩ := ha
      exact move hq' (dart hx)
    | inr y =>
      rw [hx] at ha
      have e1 := ne_cap h a
      have e2 := ne_cap h (diskFlip D a)
      rw [← inn_flip h, hx, P1285.base_end] at e2
      rw [hx, P1285.base_start] at e1
      have hi := (P1285.base_index (mp J) y).1
      have pick : ∀ q', barycentric q' (if (triangleFlag (mp J) y).1.1 ∈ (mp J).2 then 2 else 0) = 0 →
          barycentric q' (cr (!red)) ≠ 0 → cr (!red) = cr (triangleFlag (mp J) y).2 := by
        intro q' h1 h2
        have h3 : (if (triangleFlag (mp J) y).1.1 ∈ (mp J).2 then (2 : Fin 3) else 0) ≠ cr (!red) :=
          fun he => h2 (he ▸ h1)
        revert hi h3
        change (_ ≠ cr _) → _
        generalize (triangleFlag (mp J) y).2 = b
        split_ifs <;> cases b <;> cases red <;> simp [cr]
      rcases ha with ⟨q', h1, he⟩ | ⟨q', h1, he⟩
      · refine move he ?_
        rw [ring_iff h, pick q' h1 ((share_bary (mp J) he) ▸ hq)]; exact e2
      · refine move he ?_
        rw [ring_iff h, pick q' h1 ((share_bary (mp J) he) ▸ hq)]; exact e1
  · obtain ⟨i, -, -⟩ := h.2.2.2.2
    have h0 : p = 0 := h0
    have := i.isLt
    omega
end Cap
end CriticalFK.P1742
