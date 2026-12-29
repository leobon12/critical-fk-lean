import CriticalFK.P502Plan

/-! P899: `P502.Gap4`. Two drawn primal walks with a common point have a common vertex
occurrence. Every point of a drawn walk lies on a primal side of a flag whose end vertices
are occurrences of the walk; two such sides through one point have a common end. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P899
open I01 ST1 P502

variable {k : ℕ}

theorem liftVertex_eq (c : ST1.F (ST4.size k)) (d : DartCode) :
    liftVertex c d = P368.V (ST1.representative c).1.val (dartOf k d) :=
  P418.vertexPoint_mk _ _

theorem dartOf_flip (d : DartCode) : edgeFlip (ST4.size k) (dartOf k d) = dartOf k (flipCode d) := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [edgeFlip, dartOf, flipCode]

/-- `x` is a vertex in `A`, or lies on a primal edge with both ends in `A`. -/
def On {n : ℕ+} (σ : Rotation n) (A : Set (FlagSphere σ)) (x : FlagSphere σ) : Prop :=
  ∃ (s : Flag n) (p : Triangle), barycentric p 2 = 0 ∧ x = flagInclusion σ s p ∧
    P368.V σ s.1 ∈ A ∧ (p = triangleCorner 0 ∨ P368.V σ (edgeFlip n s.1) ∈ A)

theorem on_vertex {n : ℕ+} {σ : Rotation n} {A : Set (FlagSphere σ)} {d : Dart n}
    (h : P368.V σ d ∈ A) : On σ A (P368.V σ d) :=
  ⟨(d, false), triangleCorner 0, by simp [barycentric, triangleCorner], rfl, h, .inl rfl⟩

theorem common {n : ℕ+} {σ : Rotation n} {A B : Set (FlagSphere σ)} {x : FlagSphere σ}
    (hA : On σ A x) (hB : On σ B x) : (A ∩ B).Nonempty := by
  obtain ⟨s, p, hp, rfl, hs, hs'⟩ := hA
  obtain ⟨t, r, hr, hx, ht, ht'⟩ := hB
  obtain rfl := (P368.chain_of_eq σ hx).1
  by_cases h0 : p = triangleCorner 0
  · subst h0
    rw [P368.V_eq, P368.V_eq] at hx
    exact ⟨_, hs, hx ▸ ht⟩
  · have ht' := ht'.resolve_left h0
    rcases P368.vertex_or_same_edge σ hp hx with h | h
    · exact absurd (P368.chain_of_eq σ h).1 h0
    · obtain ⟨⟨e, b⟩, c⟩ := s
      obtain ⟨⟨e', b'⟩, c'⟩ := t
      change e = e' at h
      subst h
      by_cases hb : b = b'
      · subst hb
        exact ⟨_, hs, ht⟩
      · refine ⟨_, hs, ?_⟩
        have : edgeFlip n (e, b') = (e, b) := by
          cases b <;> cases b' <;> simp_all [edgeFlip]
        rwa [this] at ht'

/-- The vertices visited by a walk. -/
def verts (c : ST1.F (ST4.size k)) (w : WalkCode) :
    Set (FlagSphere (ST1.representative c).1.val) :=
  {z | ∃ i ≤ w.steps.length, z = liftVertex c (w.at i)}

theorem liftEdge_on {c : ST1.F (ST4.size k)} {d : DartCode}
    {A : Set (FlagSphere (ST1.representative c).1.val)}
    (h0 : liftVertex c d ∈ A) (h1 : liftVertex c (flipCode d) ∈ A) (t : ℝ) :
    On _ A (liftEdge c d t) := by
  rw [liftVertex_eq] at h0 h1
  rw [← dartOf_flip] at h1
  unfold liftEdge
  dsimp only
  split_ifs
  · exact ⟨_, _, by simp [barycentric, edgeTriangle], rfl, h0, .inr h1⟩
  · refine ⟨_, _, by simp [barycentric, edgeTriangle], rfl, ?_, .inr ?_⟩
    · simpa [across] using h1
    · simpa [across] using h0

theorem at_nil {w : WalkCode} (h : w.steps = []) (i : ℕ) : w.at i = w.start := by
  simp [WalkCode.at, h]

theorem liftWalk_on {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) (t : ℝ) :
    On _ (verts x.1.1 w) (liftWalk x.1.1 w t) := by
  have hv (i : ℕ) (hi : i ≤ w.steps.length) :
      On _ (verts x.1.1 w) (liftVertex x.1.1 (w.at i)) := by
    have h : liftVertex x.1.1 (w.at i) ∈ verts x.1.1 w := ⟨i, hi, rfl⟩
    rw [liftVertex_eq] at h ⊢
    exact on_vertex h
  by_cases he : w.steps = []
  · simpa [liftWalk, he, at_nil he] using hv 0 (Nat.zero_le _)
  have hn : (0:ℝ) < w.steps.length := by exact_mod_cast List.length_pos_iff.mpr he
  simp only [liftWalk, List.isEmpty_iff, he, ite_false]
  split_ifs with h0 h1
  · rw [liftEdge_zero]
    exact hv 0 (Nat.zero_le _)
  · exact hv _ le_rfl
  · have hi : ⌊t * w.steps.length⌋₊ < w.steps.length := by
      refine (Nat.floor_lt (mul_nonneg (not_le.1 h0).le hn.le)).2 ?_
      nlinarith [not_le.1 h1]
    exact liftEdge_on (A := verts x.1.1 w) ⟨_, hi.le, rfl⟩ ⟨_, hi,
      congrArg (ST1.vertexPoint (ST1.representative x.1.1).1.val) (hw.2.2.2 _ hi)⟩ _

theorem liftWalk_vertex (c : ST1.F (ST4.size k)) (w : WalkCode) {i : ℕ}
    (hi : i ≤ w.steps.length) :
    liftWalk c w (max 0 (min 1 ((i:ℝ) / w.steps.length))) = liftVertex c (w.at i) := by
  by_cases he : w.steps = []
  · simp [liftWalk, he, at_nil he]
  have hn : (0:ℝ) < w.steps.length := by exact_mod_cast List.length_pos_iff.mpr he
  have hle : (i:ℝ) / w.steps.length ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hi)
  rw [min_eq_right hle, max_eq_right (by positivity)]
  simp only [liftWalk, List.isEmpty_iff, he, ite_false]
  split_ifs with h0 h1
  · have : i = 0 := by
      by_contra h
      have : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero h
      exact absurd h0 (not_le.2 (by positivity))
    rw [this, liftEdge_zero]
  · have : w.steps.length ≤ i := by exact_mod_cast (one_le_div hn).1 h1
    rw [le_antisymm hi this]
  · simp only [div_mul_cancel₀ _ hn.ne', Nat.floor_natCast, sub_self, liftEdge_zero]

theorem walkDraw_lift {x : FiniteSample k} {q : WalkChart} {w : WalkCode}
    (hw : walkAvailable x w q) (t : unitInterval) :
    chartEmbedding q (walkDraw x w q t) =
      ST4.uniformization (ST1.representative x.1.1).1 x.1.2 (liftWalk x.1.1 w t) := by
  rw [walkDraw_embedded, dite_eq_left hw.2, walkPoint_eq]

theorem walkVertex_lift {x : FiniteSample k} {q : WalkChart} {w : WalkCode}
    (hw : walkAvailable x w q) {i : ℕ} (hi : i ≤ w.steps.length) :
    chartEmbedding q (walkVertex x w q i) =
      ST4.uniformization (ST1.representative x.1.1).1 x.1.2 (liftVertex x.1.1 (w.at i)) := by
  rw [walkVertex, walkDraw_lift hw]
  exact congrArg _ (liftWalk_vertex x.1.1 w hi)

theorem Gap4_of : CriticalFK.P502.Gap4 := by
  rintro k x q u v hu hv ⟨_, ⟨t, rfl⟩, ⟨s, hs⟩⟩
  obtain ⟨e, he⟩ := uniformization_homeomorph (ST1.representative x.1.1).1 x.1.2
  have h := congrArg (chartEmbedding q) hs
  rw [walkDraw_lift hv, walkDraw_lift hu, he, he] at h
  obtain ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ :=
    common (liftWalk_on hu.1 t) (e.injective h ▸ liftWalk_on hv.1 s)
  refine ⟨a, b, ha, hb, (chartEmbedding_open q).injective ?_⟩
  rw [walkVertex_lift hu ha, walkVertex_lift hv hb, hab]

#print axioms common
#print axioms liftWalk_on
#print axioms Gap4_of
end CriticalFK.P899
