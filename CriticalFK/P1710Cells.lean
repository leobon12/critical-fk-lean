import CriticalFK.P1700Defs

/-! P1710, first part of `P1700.Gap1` (`SoftPictures`): cells and skeleton points of one picture; an equation between two skeleton points
holds in every picture of the same code (`transfer`); two cells meet on circles only (`meet`); the skeleton is dense in every cell (`dense_cell`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P1710
open P1700

variable {O : List ℕ → Type} [∀ a, TopologicalSpace (O a)] {C : Code O} {P P' : Picture O}

/-- The closed unit disc. -/
abbrev D : Set ℂ := closedBall (0 : ℂ) 1

/-- The skeleton point with this address and occurrence. -/
def sk (P : Picture O) (x : Σ a, O a) : ℂ := P.view [] x.1 (P.o x.1 x.2)

/-- The cell at `a`. -/
def cell (P : Picture O) (a : List ℕ) : Set ℂ := P.view [] a '' D

omit [∀ a, TopologicalSpace (O a)] in
theorem view_append (P : Picture O) : ∀ (a b c : List ℕ), P.view c (a ++ b) = P.view c a ∘ P.view (c ++ a) b
  | [], b, c => by simp [Picture.view]
  | i :: a, b, c => by
    change P.m c i ∘ P.view (c ++ [i]) (a ++ b) = (P.m c i ∘ P.view (c ++ [i]) a) ∘ _
    rw [view_append P a b (c ++ [i]), Function.comp_assoc, List.append_assoc]; rfl

theorem view_maps (h : Follows P C) : ∀ a c, MapsTo (P.view c a) D D
  | [], _ => mapsTo_id _
  | i :: a, c => (h.maps c i).comp (view_maps h a (c ++ [i]))

theorem view_cont (h : Follows P C) : ∀ a c, ContinuousOn (P.view c a) D
  | [], _ => continuousOn_id
  | i :: a, c => (h.chart c i).comp (view_cont h a (c ++ [i])) (view_maps h a _)

theorem cell_compact (h : Follows P C) (a : List ℕ) : IsCompact (cell P a) :=
  (isCompact_closedBall _ _).image_of_continuousOn (view_cont h a [])

theorem cell_sub (h : Follows P C) (a : List ℕ) : cell P a ⊆ D := (view_maps h a []).image_subset

theorem cell_mono (h : Follows P C) {a b : List ℕ} (hab : a <+: b) : cell P b ⊆ cell P a := by
  obtain ⟨r, rfl⟩ := hab
  rintro _ ⟨y, hy, rfl⟩
  rw [view_append]
  exact ⟨_, view_maps h r _ hy, rfl⟩

theorem sk_mem (h : Follows P C) (x : Σ a, O a) : sk P x ∈ cell P x.1 := ⟨_, h.inside _ _, rfl⟩

theorem sk_cont (h : Follows P C) (a : List ℕ) : Continuous fun u : O a => sk P ⟨a, u⟩ :=
  (view_cont h a []).comp_continuous (h.cont a) (h.inside a)

/-- A rim point of a child is a point of the parent. -/
theorem sk_glue (h : Follows P C) (a : List ℕ) (i : ℕ) (t : ℝ) :
    sk P ⟨a ++ [i], C.rim (a ++ [i]) t⟩ = sk P ⟨a, C.gate a i t⟩ := by
  change P.view [] (a ++ [i]) _ = P.view [] a _
  rw [view_append, ← h.glue a i t]; rfl

theorem on_sphere (h : Follows P C) {y : ℂ} (hy : y ∈ sphere (0 : ℂ) 1) (a : List ℕ) : ∃ t, y = P.o a (C.rim a t) := by
  obtain ⟨t, ht⟩ := h.onto a y hy; exact ⟨t, ht.symm⟩

theorem sphere_D {y : ℂ} (hy : y ∈ sphere (0 : ℂ) 1) : y ∈ D := sphere_subset_closedBall hy

/-- **An equation between two skeleton points is read from the code.** -/
theorem transfer_aux (h : Follows P C) (h' : Follows P' C) : ∀ n (a b : List ℕ), a.length + b.length ≤ n → ∀ (c e f : List ℕ) (u : O e)
    (w : O f), e = c ++ a → f = c ++ b → P.view c a (P.o e u) = P.view c b (P.o f w) → P'.view c a (P'.o e u) = P'.view c b (P'.o f w) := by
  -- one point on the skeleton of `c`, the other one in a child
  have key : ∀ n, (∀ (a b : List ℕ), a.length + b.length ≤ n → ∀ (c e f : List ℕ) (u : O e) (w : O f), e = c ++ a → f = c ++ b →
      P.view c a (P.o e u) = P.view c b (P.o f w) → P'.view c a (P'.o e u) = P'.view c b (P'.o f w)) →
      ∀ (a : List ℕ), a.length ≤ n → ∀ (c e : List ℕ) (i : ℕ) (u : O e), e = c ++ i :: a → P.view (c ++ [i]) a (P.o e u) ∈ sphere (0 : ℂ) 1 →
      ∃ t, P.view c (i :: a) (P.o e u) = P.o c (C.gate c i t) ∧ P'.view c (i :: a) (P'.o e u) = P'.o c (C.gate c i t) := by
    intro n ih a ha c e i u he hs
    obtain ⟨t, ht⟩ := on_sphere h hs (c ++ [i])
    have h1 := ih a [] (by simpa using ha) (c ++ [i]) e (c ++ [i]) u (C.rim _ t) (by simp [he]) (by simp) ht
    refine ⟨t, ?_, ?_⟩
    · rw [← h.glue c i t, ← ht]; rfl
    · rw [← h'.glue c i t]; exact congrArg (P'.m c i) h1
  intro n
  induction n with
  | zero =>
    intro a b hl c e f u w he hf hh
    obtain rfl : a = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : b = [] := List.length_eq_zero_iff.1 (by omega)
    rw [List.append_nil] at he hf
    subst he hf
    exact (h'.same _ _ _).2 ((h.same _ _ _).1 hh)
  | succ n ih =>
    intro a b hl c e f u w he hf hh
    have hin : ∀ (a e : List ℕ) (u : O e) d, P.view d a (P.o e u) ∈ D := fun a e u d => view_maps h a d (h.inside e u)
    match a, b with
    | [], [] =>
      rw [List.append_nil] at he hf
      subst he hf
      exact (h'.same _ _ _).2 ((h.same _ _ _).1 hh)
    | [], j :: b =>
      rw [List.append_nil] at he
      subst he
      simp only [List.length_cons, List.length_nil] at hl
      obtain ⟨t, h1, h2⟩ := key n ih b (by omega) e f j w hf (h.skeleton e j u _ (hin _ _ _ _) hh.symm)
      rw [h2]
      exact (h'.same _ _ _).2 ((h.same _ _ _).1 (hh.trans h1))
    | i :: a, [] =>
      rw [List.append_nil] at hf
      subst hf
      simp only [List.length_cons, List.length_nil] at hl
      obtain ⟨t, h1, h2⟩ := key n ih a (by omega) f e i u he (h.skeleton f i w _ (hin _ _ _ _) hh)
      rw [h2]
      exact (h'.same _ _ _).2 ((h.same _ _ _).1 (h1.symm.trans hh))
    | i :: a, j :: b =>
      simp only [List.length_cons] at hl
      by_cases hij : i = j
      · subst hij
        exact congrArg (P'.m c i) (ih a b (by omega) (c ++ [i]) e f u w (by simp [he]) (by simp [hf])
          (h.inj c i (hin _ _ _ _) (hin _ _ _ _) hh))
      · obtain ⟨t, h1, h2⟩ := key n ih a (by omega) c e i u he (h.apart c i j hij _ (hin _ _ _ _) _ (hin _ _ _ _) hh)
        obtain ⟨s, h3, h4⟩ := key n ih b (by omega) c f j w hf (h.apart c j i (Ne.symm hij) _ (hin _ _ _ _) _ (hin _ _ _ _) hh.symm)
        rw [h2, h4]
        exact (h'.same _ _ _).2 ((h.same _ _ _).1 (h1.symm.trans (hh.trans h3)))

theorem transfer (h : Follows P C) (h' : Follows P' C) {x y : Σ a, O a} (e : sk P x = sk P y) : sk P' x = sk P' y :=
  transfer_aux h h' _ x.1 y.1 le_rfl [] x.1 y.1 x.2 y.2 rfl rfl e

/-- A point of a deeper cell which lies on the skeleton is on the circle of its cell. -/
theorem skel_sphere (h : Follows P C) : ∀ (b c : List ℕ) (j : ℕ) (u : O c) (y : ℂ), y ∈ D → P.view c (j :: b) y = P.o c u →
    y ∈ sphere (0 : ℂ) 1
  | [], c, j, u, y, hy, e => h.skeleton c j u y hy e
  | k :: b, c, j, u, y, hy, e => by
    obtain ⟨t, ht⟩ := on_sphere h (h.skeleton c j u _ (view_maps h (k :: b) _ hy) e) (c ++ [j])
    exact skel_sphere h b (c ++ [j]) k _ y hy ht

theorem sphere_back (h : Follows P C) (b c : List ℕ) {y : ℂ} (hy : y ∈ D) (e : P.view c b y ∈ sphere (0 : ℂ) 1) :
    y ∈ sphere (0 : ℂ) 1 := by
  cases b with
  | nil => exact e
  | cons j b =>
    obtain ⟨t, ht⟩ := on_sphere h e c
    exact skel_sphere h b c j _ y hy ht

/-- Two cells of different branches, or a cell and the skeleton of a cell above it, meet on the circle. -/
theorem meet_aux (h : Follows P C) : ∀ (a b c e : List ℕ) (x y : ℂ), e = c ++ a → x ∈ D → y ∈ D → ¬ b <+: a →
    (¬ a <+: b ∨ ∃ u, x = P.o e u) → P.view c a x = P.view c b y → y ∈ sphere (0 : ℂ) 1
  | a, [], c, e, x, y, _, _, _, hb, _, _ => absurd List.nil_prefix hb
  | [], j :: b, c, e, x, y, he, hx, hy, hb, ho, hh => by
    rw [List.append_nil] at he
    subst he
    obtain ⟨u, rfl⟩ := ho.resolve_left (not_not.2 List.nil_prefix)
    exact skel_sphere h b e j u y hy hh.symm
  | i :: a, j :: b, c, e, x, y, he, hx, hy, hb, ho, hh => by
    by_cases hij : i = j
    · subst hij
      refine meet_aux h a b (c ++ [i]) e x y (by simp [he]) hx hy (fun hp => hb (List.cons_prefix_cons.2 ⟨rfl, hp⟩))
        (ho.imp_left fun hn hp => hn (List.cons_prefix_cons.2 ⟨rfl, hp⟩))
        (h.inj c i (view_maps h a _ hx) (view_maps h b _ hy) hh)
    · exact sphere_back h b (c ++ [j]) hy
        (h.apart c j i (Ne.symm hij) _ (view_maps h b _ hy) _ (view_maps h a _ hx) hh.symm)

theorem meet_skel (h : Follows P C) {a b : List ℕ} {u : O a} (hb : ¬ b <+: a) (hp : sk P ⟨a, u⟩ ∈ cell P b) :
    ∃ t, sk P ⟨a, u⟩ = sk P ⟨b, C.rim b t⟩ := by
  obtain ⟨y, hy, e⟩ := hp
  obtain ⟨t, rfl⟩ := on_sphere h (meet_aux h a b [] a _ y rfl (h.inside a u) hy hb (.inr ⟨u, rfl⟩) e.symm) b
  exact ⟨t, e.symm⟩

theorem meet_cell (h : Follows P C) {a b : List ℕ} {p : ℂ} (hb : ¬ b <+: a) (ha : ¬ a <+: b) (hp : p ∈ cell P a) (hq : p ∈ cell P b) :
    ∃ t, p = sk P ⟨b, C.rim b t⟩ := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, e⟩ := hq
  obtain ⟨t, rfl⟩ := on_sphere h (meet_aux h a b [] a x y rfl hx hy hb (.inl ha) e.symm) b
  exact ⟨t, e.symm⟩

/-- Cells of every depth meet every open set. -/
theorem deep (h : Follows P C) : ∀ (n : ℕ) (c : List ℕ) (W : Set ℂ), IsOpen W → (W ∩ D).Nonempty →
    ∃ b : List ℕ, b.length = n ∧ ∃ x ∈ D, P.view c b x ∈ W
  | 0, _, _, _, ⟨x, hx, hd⟩ => ⟨[], rfl, x, hd, hx⟩
  | n + 1, c, W, hW, ⟨x, hx, hd⟩ => by
    obtain ⟨p, hp, hq⟩ := mem_closure_iff.1 (h.dense c hd) W hW hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨V, hV, e⟩ := continuousOn_iff'.1 (h.chart c i) W hW
    have h1 : y ∈ V ∩ D := e ▸ ⟨hp, ball_subset_closedBall hy⟩
    obtain ⟨b, hb, z, hz, h2⟩ := deep h n (c ++ [i]) V hV ⟨y, h1⟩
    have h3 : P.view (c ++ [i]) b z ∈ P.m c i ⁻¹' W ∩ D := e ▸ ⟨h2, view_maps h b _ hz⟩
    exact ⟨i :: b, by simp [hb], z, hz, h3.1⟩

/-- The skeleton points below `a` are dense in the cell at `a`. -/
theorem dense_cell (h : Follows P C) (a : List ℕ) : cell P a ⊆ closure (sk P '' {x | a <+: x.1}) := by
  rintro _ ⟨y, hy, rfl⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨V, hV, e⟩ := continuousOn_iff'.1 (view_cont h a []) (ball (P.view [] a y) (ε / 2)) isOpen_ball
  have h1 : y ∈ V ∩ D := e ▸ ⟨mem_ball_self (by positivity), hy⟩
  obtain ⟨N, hN⟩ := ((h.mesh (ε / 2) (by positivity)).image List.length).bddAbove
  obtain ⟨b, hb, z, hz, h2⟩ := deep h (N + 1) a V hV ⟨y, h1⟩
  have h3 : P.view a b z ∈ P.view [] a ⁻¹' ball (P.view [] a y) (ε / 2) ∩ D := e ▸ ⟨h2, view_maps h b _ hz⟩
  have h4 : P.view [] (a ++ b) z ∈ ball (P.view [] a y) (ε / 2) := by rw [view_append]; exact h3.1
  have h5 : diam (cell P (a ++ b)) < ε / 2 := by
    by_contra h6
    have := hN ⟨a ++ b, not_lt.1 h6, rfl⟩
    simp only [List.length_append] at this
    omega
  refine ⟨_, ⟨⟨a ++ b, C.rim _ 0⟩, List.prefix_append _ _, rfl⟩, ?_⟩
  have h6 := dist_le_diam_of_mem (cell_compact h (a ++ b)).isBounded ⟨z, hz, rfl⟩ (sk_mem h ⟨a ++ b, C.rim _ 0⟩)
  have h7 := dist_triangle (P.view [] a y) (P.view [] (a ++ b) z) (sk P ⟨a ++ b, C.rim _ 0⟩)
  rw [mem_ball, dist_comm] at h4
  linarith

end CriticalFK.P1710
