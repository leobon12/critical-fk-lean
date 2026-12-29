import CriticalFK.P489One

/-! P489: the continuous comparison map of one disk. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P489
open ST1 S03 S48 I01 P70

variable {D : S08.Filling} {J : JoinedDisk D.1 D.2}

theorem diam_cell {c : Cap J → ℂ} (hc : ∀ x, c x ∈ Metric.closedBall (0 : ℂ) 1) {Z : Set (Cap J)} {δ : ℝ} (hδ : 0 < δ) :
    ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, y ∈ Z → dist (c x) (c y) < δ + Metric.diam (c '' Z) := fun x hx =>
  .of_forall fun y hy => by
    have hb : Bornology.IsBounded (c '' Z) :=
      Metric.isBounded_closedBall.subset (image_subset_iff.2 fun x _ => hc x)
    have := Metric.dist_le_diam_of_mem hb (mem_image_of_mem c hx) (mem_image_of_mem c hy)
    linarith

theorem diam_near {c : Cap J → ℂ} {Z : Set (Cap J)} {R : ℝ} {w : ℂ} (h0 : 0 ≤ R) (h : ∀ x ∈ Z, dist (c x) w ≤ R) :
    Metric.diam (c '' Z) ≤ 2 * R := by
  refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have := dist_triangle_right (c x) (c y) w
  linarith [h x hx, h y hy]

theorem Kit.brush (T : Kit J) {δ e : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ e) (he : T.RingSmall e) :
    ∃ G : Cap J → ℂ, Continuous G ∧ (∀ x, G x ∈ Metric.closedBall (0 : ℂ) 1) ∧
      (∀ a, dist (G (origin J a)) (T.f a) < δ) ∧
      (∀ k t t', Same J (T.K k) (T.u k) t t' → ∀ p, dist (G (spot J t' (samePoint t t' p))) (T.Φ k (spot (T.K k) t p)) < δ) ∧
      (∀ i b t, RFlag J i b t → ∀ p, barycentric p 2 ≤ 1 / 3 → dist (G (spot J t p)) (T.f (slot D.2 T.pos i.val)) <
        δ + 3 * (e + dist (T.f (slot D.2 T.pos i.val)) (T.f (slot D.2 T.pos (i.val + 1))))) ∧
      ∀ t' d, J.darts (.inl t') = .inl (.inl d) → (∀ k a, T.u k a ≠ d) →
        ∃ d', (d' = diskNext D.2 d ∨ d' = diskNext D.2 (diskNext D.2 d)) ∧ diskCrossed D.2 d' ∧ (∀ k a, T.u k a ≠ d') ∧
          ∀ p, dist (G (spot J t' p)) (T.f d) <
            δ + 3 * (e + (dist (T.f d) (T.f (diskFlip D.2 d)) + dist (T.f d') (T.f (diskFlip D.2 d')))) := by
  have : CompactSpace (Cap J) := Quotient.compactSpace
  obtain ⟨φ⟩ := (P481.cap_facts J T.hJ T.hJ.1).1
  have : T2Space (Cap J) := φ.isClosedEmbedding.isEmbedding.t2Space
  have hdf : Finite (DiskDart D.2) := by
    refine Finite.of_injective (fun a => J.darts.symm (.inl (.inl a))) fun a b h => ?_
    exact Sum.inl.inj (Sum.inl.inj (J.darts.symm.injective h))
  let Z : ST1.Flag (ST4.size J.index) ⊕ ST1.Flag (ST4.size J.index) ⊕ DiskDart D.2 → Set (Cap J)
    | .inl t => range (spot J t)
    | .inr (.inl t) => spot J t '' {p | barycentric p 2 ≤ 1 / 3}
    | .inr (.inr a) => {origin J a}
  let r : ST1.Flag (ST4.size J.index) ⊕ ST1.Flag (ST4.size J.index) ⊕ DiskDart D.2 → ℝ
    | .inl t => if T.μ t = none then δ + Metric.diam (T.c '' range (spot J t)) else δ
    | .inr (.inl t) => δ + Metric.diam (T.c '' (spot J t '' {p | barycentric p 2 ≤ 1 / 3}))
    | .inr (.inr _) => δ
  have hcell : ∀ t : ST1.Flag (ST4.size J.index), IsClosed (spot J t '' {p | barycentric p 2 ≤ 1 / 3}) := fun t => by
    refine (IsClosed.isCompact (isClosed_le ?_ continuous_const) |>.image (spot_continuous _ t)).isClosed
    have : Continuous fun p : Triangle => p.val.2 := by fun_prop
    exact this
  obtain ⟨G, h1, h2, h3⟩ := paint T.c T.c_ball Z (by
    rintro (t | t | a)
    · exact (isCompact_range (spot_continuous _ t)).isClosed
    · exact hcell t
    · exact isClosed_singleton) r (by
    rintro (t | t | a) x hx
    · change ∀ᶠ y in 𝓝 x, y ∈ range (spot J t) → dist (T.c x) (T.c y) < if T.μ t = none then _ else δ
      split_ifs with hm
      · exact diam_cell T.c_ball hδ x hx
      · obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 hm
        obtain ⟨k, t₁, hs, rfl⟩ := of_μ hg
        refine paint_cell (spot_continuous _ t) (spot_injective _ t) ?_ hδ x hx
        exact (fn_continuous hs).congr fun p => (c_same hs p).symm
    · exact diam_cell T.c_ball hδ x hx
    · refine .of_forall fun y hy => ?_
      rw [show y = origin J a from hy, show x = origin J a from hx, dist_self]; exact hδ)
  refine ⟨G, h1, h2, fun a => ?_, fun k t t' hs p => ?_, fun i b t ht p hp => ?_, fun t' d ht hd => ?_⟩
  · have := h3 (.inr (.inr a)) _ rfl
    rwa [c_origin] at this
  · have := h3 (.inl t') _ ⟨samePoint t t' p, rfl⟩
    change _ < (if T.μ t' = none then _ else δ) at this
    rw [ite_eq_right (by rw [μ_eq hs]; simp), c_same hs] at this
    unfold fn at this
    rwa [same_same] at this
  · have hR := add_nonneg h0 (dist_nonneg (x := T.f (slot D.2 T.pos i.val)) (y := T.f (slot D.2 T.pos (i.val + 1))))
    have := h3 (.inr (.inl t)) _ ⟨p, hp, rfl⟩
    have h5 := diam_near (Z := spot J t '' {p | barycentric p 2 ≤ 1 / 3}) hR (by
      rintro _ ⟨q, hq, rfl⟩; exact c_rim h0 he ht hq)
    have h6 := c_rim h0 he ht hp
    have h7 := dist_triangle (G (spot J t p)) (T.c (spot J t p)) (T.f (slot D.2 T.pos i.val))
    change _ < δ + _ at this
    linarith
  · obtain ⟨d', e1, e2, e3, e4⟩ := c_inner h0 he ht hd
    refine ⟨d', e1, e2, e3, fun p => ?_⟩
    have hR := add_nonneg h0 (add_nonneg (dist_nonneg (x := T.f d) (y := T.f (diskFlip D.2 d)))
      (dist_nonneg (x := T.f d') (y := T.f (diskFlip D.2 d'))))
    have := h3 (.inl t') _ ⟨p, rfl⟩
    have h5 := diam_near (Z := range (spot J t')) hR (by rintro _ ⟨q, rfl⟩; exact e4 q)
    have h6 := e4 p
    have h7 := dist_triangle (G (spot J t' p)) (T.c (spot J t' p)) (T.f d)
    change _ < (if T.μ t' = none then _ else δ) at this
    rw [ite_eq_left (free_of ht hd)] at this
    linarith

end CriticalFK.P489
