import CriticalFK.P2146Away

/-! P2146, part 7 (one good sample): **the design.** For K compact in W open there are a finite union O of balls around K and a tiling of the surface, with marks at positions from given dense sets, such that the parts which meet O fit and lie in W; in every other completion of these parts to a tiling the new parts do not meet O. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2146
open P1548
open I01 (ballUnion)
open P598 (BornAt nodeAt kid below' core rest)
open P1996 (span)
open P2067 (Alive ringPath)
open P2082 (loop)
open P2148 (Fine tt kid_two prefix_kid kid_long arc_eq)
open P2149 (Next Grown tm tm_at kid_ne Sign)

variable {r : Full} {V : S12.Address → K13.Visit} {A : Set S12.Address} {M M' : Marks} {a b d : S12.Address} {i : ℕ} {P : Part}

theorem all_same (hs : ∀ a, stops A M' a = stops A M a) (hP : All r.1.1 A M' P) (hb : (bulk r.1.1 P).Nonempty) : All r.1.1 A M P := by
  cases hP with
  | sweep a e f h1 h2 => rw [hs] at h2; exact .sweep a e f h1 h2
  | rest a e h1 h2 h3 => rw [hs] at h2 h3; exact .rest a e h1 h2 h3
  | _ => exact absurd hb not_nonempty_empty

/-! ### The parts which meet a set fit -/

theorem fits_of (G : Grown r.1.1) (N : Net r.1.1 A M) {p : Part → Prop} {π ρ : List Part} (hπ : ∀ P, P ∈ π ↔ All r.1.1 A M P ∧ p P) (hρ : ∀ P, P ∈ ρ ↔ All r.1.1 A M P ∧ ¬ p P) (hA : (π ++ ρ).Pairwise (Apart r.1.1))
    (hl : ∀ P ∈ ρ, ∀ b e f, ArcOf P b e f → ∃ y ∈ arc r b e.pos f.pos, ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 Q)
    (room : ∃ O : Set ST1.Sphere, IsOpen O ∧ O.Nonempty ∧ ∀ P ∈ π, Disjoint O (bulk r.1.1 P))
    (hne : ∀ b, (b = [] ∨ P1823.SignAt r.1.1.1 b ∧ b ≠ [0]) → (arc r b 0 1).Nonempty) : Fits r π := by
  refine ⟨fun P hP => all_proper G N ((hπ P).1 hP).1, (List.pairwise_append.1 hA).1, fun P hP Q hQ k x φ k' x' φ' hu hu' => N.num _ _ _ _ _ _ (all_uses ((hπ P).1 hP).1 hu) (all_uses ((hπ Q).1 hQ).1 hu'), room,
    fun b hb φ ψ h0 hlt h1 hφ hψ hno => ?_⟩
  by_cases hr : b = [] ∨ ∃ a i, b = kid a i ∧ b ∈ A ∧ Sign r.1.1 b true
  · obtain ⟨P, h2, e, f, h3, h4, h5⟩ := all_ring N hr (φ := (φ+ψ)/2) ⟨by linarith, by linarith⟩
    have hn := all_arc h2 h3
    have hP : P ∈ ρ := (hρ P).2 ⟨h2, fun k => by rcases hno P ((hπ P).2 ⟨h2, k⟩) e f h3 with k | k <;> linarith⟩
    obtain ⟨y, y1, y2⟩ := hl P hP b e f h3
    have l1 : φ ≤ e.pos := by
      rcases hφ with rfl | ⟨P', q1, e', f', q2, rfl⟩
      · exact (P2148.cut_mem (cut_inner N hn.1)).1
      · exact (hn.2.2.2 f' (all_arc ((hπ P').1 q1).1 q2).2.1).resolve_right fun k => by linarith
    have l2 : f.pos ≤ ψ := by
      rcases hψ with rfl | ⟨P', q1, e', f', q2, rfl⟩
      · exact (P2148.cut_mem (cut_inner N hn.2.1)).2
      · exact (hn.2.2.2 e' (all_arc ((hπ P').1 q1).1 q2).1).resolve_left fun k => by linarith
    obtain ⟨V₁, v1, v2⟩ := y1
    exact ⟨y, ⟨V₁, v1, image_mono (Icc_subset_Icc l1 l2) v2⟩, y2⟩
  · -- a ring without a clock
    obtain ⟨hr1, hr2⟩ := not_or.1 hr
    obtain ⟨hs, hb0⟩ := hb.resolve_left hr1
    obtain ⟨a, i, rfl⟩ : ∃ a i, b = kid a i := by
      induction b using P964.name_induction with
      | h0 => exact absurd rfl hr1
      | h1 => exact absurd rfl hb0
      | h2 a j ih => exact ⟨a, j, (P1860.kid_child a j).symm⟩
    have hbA : kid a i ∉ A := fun k => hr2 ⟨a, i, rfl, k, by
      unfold P1823.SignAt at hs
      unfold Sign nodeAt
      cases hv : r.1.1.1 (kid a i) with
      | inl _ => rw [hv] at hs; exact hs.elim
      | inr v => rw [hv] at hs; exact ⟨v, rfl, hs⟩⟩
    have no : ∀ P ∈ π, ∀ e f, ¬ ArcOf P (kid a i) e f := fun P hP e f ho => by
      rcases arc_ring ((hπ P).1 hP).1 ho with k | ⟨a', i', -, k, -⟩
      · exact hr1 k
      · exact hbA k
    obtain rfl : φ = 0 := hφ.resolve_right fun ⟨P, h2, e, f, h3, _⟩ => no P h2 e f h3
    obtain rfl : ψ = 1 := hψ.resolve_right fun ⟨P, h2, e, f, h3, _⟩ => no P h2 e f h3
    obtain ⟨y, hy⟩ := hne (kid a i) hb
    refine ⟨y, hy, fun P hP ⟨d, h2, h3⟩ => absurd ?_ hbA⟩
    unfold Behind at h3
    rw [ite_eq_right (kid_ne a i).1] at h3
    obtain ⟨c, rfl⟩ := h3
    exact N.down a i _ (all_home N ((hπ P).1 hP).1 h2) (List.prefix_append _ _)

/-- **The design.** -/
theorem design (h : Fine (tt r) V) (G : Grown r.1.1) (H : Thin r.1.1) (hz : ∀ a, core .marks r.1.1 a ⊆ rest .marks r.1.1 a 0) {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) {D : ℕ → Set ℝ} (hD : ∀ k, Dense (D k))
    (hB : ∀ k (τ : ℝ≥0), (τ : ℝ) ∈ D k → ∀ a i l, ¬ BornAt r.1.1 a i l τ) : ∃ (π ρ : List Part) (n : ℕ), Fits r π ∧ Tiling r π ρ ∧ pt '' K ⊆ ballUnion n ∧ (∀ P ∈ π, (body r P ∩ ballUnion n).Nonempty) ∧
      (∀ ρ', Tiling r π ρ' → ∀ P ∈ ρ', Disjoint (body r P) (ballUnion n)) ∧ (∀ P ∈ π, body r P ⊆ pt '' W) ∧ ∀ P ∈ π, ∀ k x φ, P.Uses k x φ → φ ∈ D k := by
  obtain ⟨r₀, hr0, hballs⟩ := exists_balls hK hW hKW
  obtain ⟨T, hT, hT'⟩ := H.cores (r₀/2) (half_pos hr0)
  have hp0 : (V []).positive = true := h.good.tour.tour.blue.positive
  set R : Set (Set ST1.Sphere) := (fun b => loop (tt r) (V b)) '' {b | (b = [] ∨ b ∈ T) ∧ (V b).positive = true} with hR
  have fR : R.Finite := (((finite_singleton ([] : S12.Address)).union hT).subset fun b hb => hb.1).image _
  have cR : ∀ L ∈ R, IsClosed L := by
    rintro _ ⟨b, hb, rfl⟩
    show IsClosed (loop (tt r) (V b))
    rw [← P2148.loop_frontier h.good hb.2]; exact isClosed_frontier
  obtain ⟨n, b1, b2, b3, b4⟩ := hballs R fR cR
  set O := ballUnion n with hOn
  have hO : IsOpen O := P1602.ballUnion_open n
  -- the distances
  set U : Set ST1.Sphere := pt '' W ∩ (⋃ L ∈ {L ∈ R | Disjoint L O}, L)ᶜ with hU
  have oU : IsOpen U := (OnePoint.isOpenMap_coe _ hW).inter ((fR.subset fun L hL => hL.1).isClosed_biUnion fun L hL => cR L hL.1).isOpen_compl
  have hOU : closure O ⊆ U := fun z hz => ⟨b2 hz, fun k => by
    obtain ⟨L, ⟨k1, k2⟩, k3⟩ := mem_iUnion₂.1 k
    exact disjoint_left.1 (b3 L k1 k2) k3 hz⟩
  obtain ⟨e, he, heU⟩ := isClosed_closure.isCompact.exists_thickening_subset_open oU hOU
  have cth : Metric.cthickening (e/2) O ⊆ U := (Metric.cthickening_subset_thickening' he (half_lt_self he) _).trans ((Metric.thickening_subset_of_subset _ subset_closure).trans heU)
  have near : ∀ p, (∃ o ∈ O, dist p o ≤ e/2) → p ∈ Metric.cthickening (e/2) O := fun p ⟨o, h1, h2⟩ => Metric.mem_cthickening_of_dist_le p o _ _ h1 h2
  -- the marks
  obtain ⟨A, M, N, m1, m2⟩ := clocks h G H hD hB (ε := e/8) (by positivity)
  let F : S12.Address → Set ST1.Sphere := fun b => ⋃ P ∈ {P | All r.1.1 A M P ∧ (bulk r.1.1 P ∩ O).Nonempty ∧ ∃ d, P.home = some d ∧ Behind b d}, bulk r.1.1 P
  have hF : ∀ b, IsClosed (F b) := fun b => ((all_finite N).subset fun P hP => hP.1).isClosed_biUnion fun P hP => bulk_closed h N G hP.1
  have hFO : ∀ b, ∀ p ∈ F b, ∃ o ∈ O, dist p o ≤ e/8 := fun b p hp => by
    obtain ⟨P, ⟨h1, ⟨o, h2, h3⟩, -⟩, h4⟩ := mem_iUnion₂.1 hp
    exact ⟨o, h3, m2 P h1 p h4 o h2⟩
  obtain ⟨M', N', st, m3, m4, m5⟩ := rings h N hD m1 hF (ε := e/8) (δ := e/8) (by positivity) (by positivity) hFO
  obtain ⟨π, ρ, hπ, hρ, hA, htil⟩ := divide G N' fun P => (body r P ∩ O).Nonempty
  have small : ∀ P, All r.1.1 A M' P → ∀ p ∈ bulk r.1.1 P, ∀ q ∈ bulk r.1.1 P, dist p q ≤ e/8 := fun P hP p hp q hq => m2 P (all_same st hP ⟨p, hp⟩) p hp q hq
  have air : ∀ P ∈ ρ, ∀ b e f, ArcOf P b e f → ∃ y ∈ arc r b e.pos f.pos, ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 Q := by
    intro P hP b c c' ho
    obtain ⟨h1, h2⟩ := (hρ P).1 hP
    rw [arc_body ho] at h2
    obtain ⟨hbA, hpos⟩ := arc_positive h N' h1 ho
    have hn := all_arc h1 ho
    suffices k : ∃ y ∈ arc r b c.pos c'.pos, y ∉ F b by
      obtain ⟨y, k1, k2⟩ := k
      refine ⟨y, k1, fun Q hQ hd hy => k2 (mem_iUnion₂.2 ⟨Q, ⟨all_same st ((hπ Q).1 hQ).1 ⟨y, hy⟩, ?_, hd⟩, hy⟩)⟩
      rw [← bulk_body ⟨y, hy⟩]; exact ((hπ Q).1 hQ).2
    rw [arc_eq h.good] at h2 ⊢
    have hle := hn.2.2.1.le
    have mark : ∀ k φ, Cut.mark k φ ∈ cuts M' b → ringPath r.1.1 r.2 V b φ ∉ F b := by
      rintro k φ (q | q | ⟨k', φ', q, q'⟩) <;> cases q
      exact m4 _ _ _ q'
    by_contra hall
    push Not at hall
    have hc : c = .start := by
      rcases hn.1 with q | q | ⟨k, φ, q, -⟩
      · exact q
      · rw [q] at hn; have := (P2148.cut_mem (cut_inner N' hn.2.1)).2; exact absurd hn.2.2.1 this.not_gt
      · refine absurd (hall _ (mem_image_of_mem _ (left_mem_Icc.2 hle))) ?_
        have := hn.1; rw [q] at this ⊢; exact mark k φ this
    have hc' : c' = .stop := by
      rcases hn.2.1 with q | q | ⟨k, φ, q, -⟩
      · rw [q] at hn; have := (P2148.cut_mem (cut_inner N' hn.1)).1; exact absurd hn.2.2.1 this.not_gt
      · exact q
      · refine absurd (hall _ (mem_image_of_mem _ (right_mem_Icc.2 hle))) ?_
        have := hn.2.1; rw [q] at this ⊢; exact mark k φ this
    subst hc hc'
    have hring : ringPath r.1.1 r.2 V b '' Icc Cut.start.pos Cut.stop.pos = loop (tt r) (V b) := P2082.ring_all h.good hpos
    rw [hring] at h2 hall
    have hdis : Disjoint (loop (tt r) (V b)) O := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h2)
    have y0 : ringPath r.1.1 r.2 V b 0 ∈ loop (tt r) (V b) := P2082.ring_mem h.good hpos 0
    have hin : loop (tt r) (V b) ∈ R := by
      refine ⟨b, ⟨or_iff_not_imp_left.2 fun hb => ?_, hpos⟩, rfl⟩
      by_contra hbT
      obtain ⟨Q, ⟨-, ⟨z, z1, z2⟩, d, q1, q2⟩, -⟩ := mem_iUnion₂.1 (hall _ y0)
      unfold Behind at q2
      rw [ite_eq_right hb] at q2
      obtain ⟨g, rfl⟩ := q2
      have z3 : z ∈ core .marks r.1.1 b := P1761.core_mono hb (List.prefix_append _ _) (bulk_core q1 z1)
      obtain ⟨S, s1, s2, s3, p, s4, q, s5, s6⟩ := b4 z z2
      have hS : S ⊆ core .marks r.1.1 b := by
        by_contra k
        obtain ⟨w, k1, k2⟩ := not_subset.1 k
        have k3 : ∀ u ∈ S, u ∈ core .marks r.1.1 b → u ∈ interior (core .marks r.1.1 b) := fun u hu hc => by
          by_contra k
          have k5 : u ∈ loop (tt r) (V b) := by rw [← P2148.loop_frontier h.good hpos]; exact ⟨subset_closure hc, k⟩
          exact disjoint_left.1 hdis k5 (s1 hu)
        obtain ⟨u, -, u1, u2⟩ := s2 (interior (core .marks r.1.1 b)) (core .marks r.1.1 b)ᶜ isOpen_interior (P1587.core_closed _ _ _).isOpen_compl
          (fun u hu => (em (u ∈ core .marks r.1.1 b)).imp (k3 u hu) id) ⟨z, s3, k3 z s3 z3⟩ ⟨w, k1, k2⟩
        exact u2 (interior_subset u1)
      linarith [hT' b hbT p (hS s4) q (hS s5)]
    obtain ⟨o, o1, o2⟩ := hFO b _ (hall _ y0)
    exact (cth (near _ ⟨o, o1, by linarith⟩)).2 (mem_iUnion₂.2 ⟨_, ⟨hin, hdis⟩, y0⟩)
  have room : ∃ O' : Set ST1.Sphere, IsOpen O' ∧ O'.Nonempty ∧ ∀ P ∈ π, Disjoint O' (bulk r.1.1 P) := by
    refine ⟨(Metric.cthickening (e/2) O)ᶜ, Metric.isClosed_cthickening.isOpen_compl, ⟨OnePoint.infty, fun k => ?_⟩, fun P hP => disjoint_left.2 fun y hy hy' => hy ?_⟩
    · obtain ⟨w, -, hw⟩ := (cth k).1; exact OnePoint.coe_ne_infty w hw
    · obtain ⟨h1, o, h2, h3⟩ := (hπ P).1 hP
      rw [bulk_body ⟨y, hy'⟩] at h2
      exact near y ⟨o, h3, by linarith [small P h1 y hy' o h2]⟩
  refine ⟨π, ρ, n, fits_of G N' hπ hρ hA air room fun b hb => ?_, htil air, b1, fun P hP => ((hπ P).1 hP).2, fun ρ' hT' => away h G N' hz hO (fun P k1 k2 => (hπ P).2 ⟨k1, k2⟩) hT', fun P hP => ?_, fun P hP k x φ hu => m3 _ _ _ (all_uses ((hπ P).1 hP).1 hu)⟩
  · rw [arc_eq h.good]; exact (nonempty_Icc.2 zero_le_one).image _
  · obtain ⟨h1, o, h2, h3⟩ := (hπ P).1 hP
    have arcs : ∀ {b c c'}, ArcOf P b c c' → body r P ⊆ pt '' W := fun {b c c'} ho y hy => by
      obtain ⟨hbA, hpos⟩ := arc_positive h N' h1 ho
      rw [arc_body ho, arc_eq h.good] at h2 hy
      obtain ⟨p, p1, rfl⟩ := h2
      obtain ⟨q, q1, rfl⟩ := hy
      obtain ⟨o, o1, o2⟩ := m5 b hbA hpos c c' (all_arc h1 ho) ⟨p, p1, h3⟩ q q1
      exact (cth (near _ ⟨o, o1, by linarith⟩)).1
    cases P with
    | sweep a c c' => exact fun y hy => (cth (near y ⟨o, h3, by linarith [small _ h1 y hy o h2]⟩)).1
    | rest a c => exact fun y hy => (cth (near y ⟨o, h3, by linarith [small _ h1 y hy o h2]⟩)).1
    | bridge a i =>
      obtain ⟨k, τ, hb⟩ := G.born a i
      have h4 := P2148.born_alive hb
      rw [P2148.bridge_body h.tree hb, P2148.turn_point h h4.1 h4.2] at h2 ⊢
      rintro y rfl
      rw [← mem_singleton_iff.1 h2]; exact b2 (subset_closure h3)
    | slice a i c c' => exact arcs (.inl ⟨a, i, rfl, rfl⟩)
    | central c c' => exact arcs (.inr ⟨rfl, rfl⟩)

end CriticalFK.P2146
