import CriticalFK.P1286
import CriticalFK.P1253
import CriticalFK.P266Flags
import CriticalFK.P388Joins

/-! P1260: short Tutte links in the original map and their primal cost. A corner point of the
flag sphere is a vertex or the centre of a face; a dart is `At` a point if a flag of the dart
contains it. Links of `m` Tutte edges between corner points cost `(m+1)(2D+5)` primal edges,
where `D` bounds the face degrees. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1260
open ST1 S03 I01 P490 P388

variable {n : ℕ+} (M : Decorated n)

/-- A flag of the dart `d` contains the point `z`. -/
def At (d : Dart n) (z : FlagSphere M.1.val) : Prop := ∃ b p, pt M (d, b) p = z

/-- The blue and red corners. -/
def IsCorner (z : FlagSphere M.1.val) : Prop := ∃ t b, z = pt M t (triangleCorner (cr b))

theorem origin_corner (x : TutteSide M) : IsCorner M (sideOrigin M x) := by
  rcases x with t | q
  · exact ⟨t, t.2, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem at_exists (z : FlagSphere M.1.val) : ∃ d, At M d z := by
  obtain ⟨⟨⟨d, b⟩, p⟩, rfl⟩ := Quotient.exists_rep z
  exact ⟨d, b, p, rfl⟩

/-- Two darts at the same corner point are close. -/
theorem at_same {D : ℕ} (hD : ∀ a, S19.incidenceDegree (faceRotation M.1.val) a ≤ D)
    {z : FlagSphere M.1.val} (hz : IsCorner M z) {d d' : Dart n} (h : At M d z) (h' : At M d' z) :
    P388.Joined M.1.val (D + 2) ((vertexGraph M.1.val).connectedComponentMk d)
      ((vertexGraph M.1.val).connectedComponentMk d') := by
  obtain ⟨t, b, rfl⟩ := hz
  have key : ∀ e : Dart n, At M e (pt M t (triangleCorner (cr b))) →
      ∃ o, P266.label M.1.val ((e, o), cr b) = P266.label M.1.val (t, cr b) := by
    rintro e ⟨o, p, hp⟩
    have h1 := P266.label_eqv M.1.val (Quotient.exact hp)
    exact ⟨o, h1.2 _ h1.1⟩
  obtain ⟨o, h1⟩ := key d h
  obtain ⟨o', h2⟩ := key d' h'
  have h3 := h1.trans h2.symm
  cases b with
  | false =>
    have h4 : (vertexGraph M.1.val).connectedComponentMk d =
        (vertexGraph M.1.val).connectedComponentMk d' := by
      simpa [P266.label, cr, -SimpleGraph.ConnectedComponent.eq] using h3
    rw [h4]; exact ⟨.nil, Nat.zero_le _⟩
  | true =>
    have h4 : (vertexGraph (faceRotation M.1.val)).connectedComponentMk (if o then edgeFlip n d else d) =
        (vertexGraph (faceRotation M.1.val)).connectedComponentMk (if o' then edgeFlip n d' else d') := by
      simpa [P266.label, cr, -SimpleGraph.ConnectedComponent.eq] using h3
    have st : ∀ (e : Dart n) (o : Bool), P388.Joined M.1.val 1 ((vertexGraph M.1.val).connectedComponentMk e)
        ((vertexGraph M.1.val).connectedComponentMk (if o then edgeFlip n e else e)) := by
      intro e o
      cases o with
      | false => exact ⟨.nil, Nat.zero_le _⟩
      | true =>
        have h5 := joined_step M.1.val e
        have h6 : (vertexGraph M.1.val).connectedComponentMk (faceRotation M.1.val e) =
            (vertexGraph M.1.val).connectedComponentMk (edgeFlip n e) := by
          have h7 : M.1.val (faceRotation M.1.val e) = edgeFlip n e := M.1.val.apply_symm_apply _
          rw [← h7]; exact (P70.vertex_step M.1.val _).symm
        rw [h6] at h5; exact h5
    have h5 := ((st d o).trans (joined_face M.1.val D hD h4)).trans (st d' o').symm
    rwa [show 1 + D + 1 = D + 2 by ring] at h5

/-- The two ends of a Tutte edge lie at two darts which are equal or opposite. -/
theorem side_darts (x : TutteSide M) : ∃ d d', At M d (sideOrigin M x) ∧
    At M d' (sideOrigin M (tutteFlip M x)) ∧
    P388.Joined M.1.val 1 ((vertexGraph M.1.val).connectedComponentMk d)
      ((vertexGraph M.1.val).connectedComponentMk d') := by
  rcases x with t | q
  · exact ⟨t.1, t.1, ⟨t.2, _, rfl⟩, ⟨t.2, _, (flip_origin M t).symm⟩, ⟨.nil, Nat.zero_le _⟩⟩
  · refine ⟨(seam M (triangleFlag M q)).1, (triangleFlag M q).1, ⟨_, _, rfl⟩,
      ⟨(triangleFlag M q).2, triangleCorner (cr (triangleFlag M q).2), ?_⟩, ?_⟩
    · rw [← origin_end]; rfl
    · unfold seam
      split_ifs with h
      · change P388.Joined M.1.val 1 ((vertexGraph M.1.val).connectedComponentMk
          (edgeFlip n (triangleFlag M q).1)) _
        by_cases he : (vertexGraph M.1.val).connectedComponentMk (triangleFlag M q).1 =
            (vertexGraph M.1.val).connectedComponentMk (edgeFlip n (triangleFlag M q).1)
        · rw [← he]; exact ⟨.nil, Nat.zero_le _⟩
        · exact P388.Joined.symm ⟨SimpleGraph.Adj.toWalk (show (primalGraph M.1.val).Adj _ _ from
            ⟨he, Or.inl ⟨_, rfl, rfl⟩⟩), by simp⟩
      · exact ⟨.nil, Nat.zero_le _⟩

/-- At most `m` Tutte edges lead from `z` to `z'`. -/
inductive Link : ℕ → FlagSphere M.1.val → FlagSphere M.1.val → Prop
  | refl (m : ℕ) (z : FlagSphere M.1.val) : Link m z z
  | step (m : ℕ) (z : FlagSphere M.1.val) (x : TutteSide M) (h : Link m z (sideOrigin M x)) :
      Link (m+1) z (sideOrigin M (tutteFlip M x))

variable {M}

theorem Link.mono {m k : ℕ} {z z' : FlagSphere M.1.val} (h : Link M m z z') (hk : m ≤ k) :
    Link M k z z' := by
  induction h generalizing k with
  | refl => exact .refl _ _
  | step m z x h ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact .step k z x (ih (by omega))

theorem Link.trans {m k : ℕ} {x y z : FlagSphere M.1.val} (h : Link M m x y) (g : Link M k y z) :
    Link M (m+k) x z := by
  induction g with
  | refl => exact h.mono (by omega)
  | step k y a g ih => exact .step _ _ a (ih h)

theorem link_flip (x : TutteSide M) : Link M 1 (sideOrigin M x) (sideOrigin M (tutteFlip M x)) :=
  .step 0 _ x (.refl 0 _)

theorem Link.symm {m : ℕ} {z z' : FlagSphere M.1.val} (h : Link M m z z') : Link M m z' z := by
  induction h with
  | refl => exact .refl _ _
  | step m z x h ih =>
    have h1 := link_flip (tutteFlip M x)
    rw [P70.tutteFlip_involutive] at h1
    rw [Nat.add_comm]
    exact h1.trans ih

/-- The primal cost of a link, for all darts at its two ends. -/
theorem link_cost {D : ℕ} (hD : ∀ a, S19.incidenceDegree (faceRotation M.1.val) a ≤ D)
    {m : ℕ} {z z' : FlagSphere M.1.val} (h : Link M m z z') (hz : IsCorner M z) :
    ∀ {d d' : Dart n}, At M d z → At M d' z' →
      P388.Joined M.1.val ((m+1) * (2*D+5)) ((vertexGraph M.1.val).connectedComponentMk d)
        ((vertexGraph M.1.val).connectedComponentMk d') := by
  have up : ∀ {i j : ℕ} {u v : Vertex M.1.val}, P388.Joined M.1.val i u v → i ≤ j → P388.Joined M.1.val j u v :=
    fun ⟨w, hw⟩ hij => ⟨w, hw.trans hij⟩
  induction h with
  | refl m z =>
    intro d d' h h'
    refine up (at_same M hD hz h h') ?_
    nlinarith [Nat.zero_le (m * (2*D+5))]
  | step m z x h ih =>
    intro d d' hd hd'
    obtain ⟨e, e', he, he', hj⟩ := side_darts M x
    have h1 := (ih hz hd he).trans (hj.trans (at_same M hD (origin_corner M _) he' hd'))
    refine up h1 ?_
    ring_nf; omega

end CriticalFK.P1260
