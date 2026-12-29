import CriticalFK.P1551Disks
import CriticalFK.H24Split
import CriticalFK.K13P598

/-! P1551, part 2: **two explorations which look alike in a connected window O** (deterministic). V is a connected window inside O, and P lies in V. A loop
is `Small` if it lies in O, meets V, has diameter below δ and is not the central loop. A small loop bounds the same disk in both
(`small_disk`): its side away from the central loop does not depend on the central loop outside of O. Every other loop has in P one of finitely many
traces, read from the first exploration (`other_side`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1551
open S10 S11 K13 P231 P1832 P1853 P1864 P1855
open P598 (Inside)

/-- Sets of diameter below δ which meet V lie in a disk inside O. -/
def Room (V O : Window) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x ∈ points V, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ points O ∧ ∀ y : Sph, dist (pt x) y < δ → y ∈ pt '' Metric.ball x ρ

theorem room_exists {V O : Window} (h : Inside V O) : ∃ δ, Room V O δ := by
  obtain ⟨hc, hO⟩ := h
  obtain ⟨ρ, hρ, hs⟩ := hc.exists_thickening_subset_open O.isOpen hO
  have ho : IsOpen {p : ℂ × ℂ | dist p.2 p.1 < ρ} := isOpen_lt (by fun_prop) continuous_const
  have hm : IsOpenEmbedding (Prod.map id pt : ℂ × ℂ → ℂ × Sph) := .prodMap .id OnePoint.isOpenEmbedding_coe
  let Z : Set (ℂ × Sph) := (closure (points V) ×ˢ univ) \ (Prod.map id pt '' {p : ℂ × ℂ | dist p.2 p.1 < ρ})
  have hZ : IsCompact Z := (hc.prod isCompact_univ).diff (hm.isOpenMap _ ho)
  have pos : ∀ p ∈ Z, 0 < dist (pt p.1) p.2 := by
    rintro ⟨x, y⟩ ⟨-, hn⟩
    refine dist_pos.2 fun e => hn ⟨(x, x), ?_, ?_⟩
    · simpa using hρ
    · change (x, pt x) = (x, y); rw [e]
  have hcont : ContinuousOn (fun p : ℂ × Sph => dist (pt p.1) p.2) Z :=
    ((OnePoint.continuous_coe.comp continuous_fst).dist continuous_snd).continuousOn
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Z, δ ≤ dist (pt p.1) p.2 := by
    rcases Z.eq_empty_or_nonempty with e | hne
    · exact ⟨1, one_pos, by simp [e]⟩
    · obtain ⟨p, hp, hmin⟩ := hZ.exists_isMinOn hne hcont
      exact ⟨_, pos p hp, fun q hq => hmin hq⟩
  obtain ⟨δ, hδ, hb⟩ := hδ
  refine ⟨δ, hδ, fun x hx => ⟨ρ, hρ, fun z hz => hs (Metric.mem_thickening_iff.2 ⟨x, subset_closure hx, hz⟩), fun y hy => ?_⟩⟩
  by_contra hn
  refine absurd (hb (x, y) ⟨⟨subset_closure hx, trivial⟩, ?_⟩) (not_le.2 hy)
  rintro ⟨⟨a, b⟩, hab, e⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact hn ⟨b, hab, rfl⟩

variable {r r' : Tour} {V O P : Window} {δ : ℝ}

/-- What the comparison in O uses. -/
structure Link (V O : Window) (r r' : Tour) : Prop where
  walls : P209.SameIn (onSphere O) (walls false (signs r)) (walls false (signs r'))
  centre : centreOf r ⊆ onSphere O → centreOf r = centreOf r'
  cross : ∀ n, Met r.2.1 n → (caller r.2.1 n).kind = 0 → CrossingCaller (caller r.2.1 n) (points V) (points O) →
    ∃ m, Met r'.2.1 m ∧ (caller r'.2.1 m).kind = 0 ∧
      points (caller r.2.1 n).node.domain ∩ points V = points (caller r'.2.1 m).node.domain ∩ points V

theorem link_of (hl : SameLocal V O r.2 r'.2) (hw : P209.SameIn (onSphere O) (walls false (signs r)) (walls false (signs r'))) : Link V O r r' := by
  obtain ⟨⟨-, h2, -, h4⟩, -⟩ := hl
  refine ⟨hw, h2, fun n hn hk hc => ?_⟩
  obtain ⟨m, m1, -, m3, -⟩ := h4 n hn.1 hc
  have k : (caller r.2.1 n).kind = (caller r'.2.1 m).kind := congrArg CellPattern.kind m3
  refine ⟨m, ⟨m1, ?_⟩, k.symm.trans hk, ?_⟩
  · rw [← k]; exact hn.2
  · have e := congrArg (fun p : CellPattern => points p.domain) m3
    have w : ∀ A : Window, points (win (points A ∩ points V)) = points A ∩ points V := fun A =>
      (A.isOpen.inter V.isOpen).interior_eq
    change points (win _) = points (win _) at e
    rwa [w, w] at e

/-- A small loop: in O, near V, of diameter below δ, not the central one. -/
def Small (V O : Window) (δ : ℝ) (r : Tour) (W : Wall) : Prop :=
  W.loop.trace ⊆ onSphere O ∧ (W.loop.trace ∩ onSphere V).Nonempty ∧ W.loop.diameter < δ ∧ W.loop.trace ≠ centreOf r

theorem in_ball (hR : Room V O δ) {W : Wall} {x : ℂ} (hx : x ∈ points V) (hxW : pt x ∈ W.loop.trace) (hd : W.loop.diameter < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ points O ∧ W.loop.trace ⊆ pt '' Metric.ball x ρ := by
  obtain ⟨ρ, h1, h2, h3⟩ := hR.2 x hx
  refine ⟨ρ, h1, h2, fun y hy => h3 y ((Metric.dist_le_diam_of_mem ?_ hxW hy).trans_lt hd)⟩
  exact (P170.trace_isClosed _).isCompact.isBounded

theorem far_connected (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected (pt '' (Metric.ball x ρ)ᶜ) := by
  refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
  refine IGBlueprint.Lib.N8_2Jordan.isPreconnected_compl Metric.isOpen_ball ?_
  rw [frontier_ball _ hρ.ne']
  exact (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) x hρ.le).isPreconnected

/-- The central loop is a wall. -/
theorem centre_wall (h : Fine r) : ∃ W, Occurs (walls false (signs r)) W ∧ W.loop.trace = centreOf r := by
  obtain ⟨n, W, h1, h2⟩ := centred_trace h.seen (centred h.shown)
  exact ⟨W, ⟨n, h1⟩, h2⟩

/-- The central loop, if it is not in O, comes to the far side of every disk inside O. -/
theorem centre_far (h : Fine r) (hO : ¬centreOf r ⊆ onSphere O) {x : ℂ} {ρ : ℝ} (hs : Metric.ball x ρ ⊆ points O) :
    (centreOf r ∩ pt '' (Metric.ball x ρ)ᶜ).Nonempty := by
  obtain ⟨W, hW, e⟩ := centre_wall h
  obtain ⟨y, hy, hn⟩ := not_subset.1 hO
  have hp : y ≠ pole := fun h0 => h.seen.nice.noPole false W hW (by rw [e, ← h0]; exact hy)
  cases y using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => exact ⟨_, hy, z, fun hz => hn ⟨z, hs hz, rfl⟩, rfl⟩

/-- **A small loop bounds the same disk in both.** -/
theorem small_disk (hR : Room V O δ) (h : Fine r) (h' : Fine r') (hl : Link V O r r') (hl' : centreOf r' ⊆ onSphere O → centreOf r' = centreOf r)
    {W : Wall} (hW : Occurs (walls false (signs r)) W) (hs : Small V O δ r W) {t : Side} (hd : Disjoint (centreOf r) (W.side t)) :
    ∃ a p, a ≠ [] ∧ a ≠ [0] ∧ K13.nodeAt r'.1 a = some p ∧ K13.signOf p = (true, decide (t = .left)) ∧ K13.core r'.1 a = closure (W.side t) := by
  obtain ⟨s1, ⟨_, s2, x, hx, rfl⟩, s3, s4⟩ := hs
  have hv := P202.valid_of (h.seen.nice.valid false) hW
  obtain ⟨X, hX, hWX⟩ := hl.walls.1 W hW s1
  have hne : X.loop.trace ≠ centreOf r' := fun e => by
    rw [← hWX.1] at e
    exact s4 (e.trans (hl' (e ▸ s1)))
  obtain ⟨a, p, t', a1, a2, a3, a4, a5, a6⟩ := exists_disk h' hX hne
  rw [← P556.sameWall_sides hWX] at a5 a6
  suffices t' = t by subst this; exact ⟨a, p, a1, a2, a3, a4, a5⟩
  refine (P209.side_cases t t').resolve_right fun ht => ?_
  subst ht
  have T := P209.sides hv t
  by_cases hO : centreOf r ⊆ onSphere O
  · rw [← hl.centre hO] at a6
    obtain ⟨C, hC, e⟩ := centre_wall h
    have hsub : C.loop.trace ⊆ W.loop.trace := fun y hy => by
      by_contra hn
      rw [e] at hy
      rcases (T.union.ge hn : y ∈ W.side t ∪ W.side t.opp) with k | k
      · exact disjoint_left.1 hd hy k
      · exact disjoint_left.1 a6 hy k
    exact s4 ((P209.trace_eq_of_subset (P202.valid_of (h.seen.nice.valid false) hC).1 hv.1 hv.2 hsub).symm.trans e)
  · have hO' : ¬centreOf r' ⊆ onSphere O := fun k => hO (hl' k ▸ k)
    obtain ⟨ρ, b1, b2, b3⟩ := in_ball hR hx s2 s3
    have hdis : Disjoint (pt '' (Metric.ball x ρ)ᶜ) W.loop.trace := disjoint_left.2 fun y hy hy' => by
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨w, hw, e⟩ := b3 hy'
      exact hz (OnePoint.coe_injective e ▸ hw)
    obtain ⟨y, y1, y2⟩ := centre_far h hO b2
    obtain ⟨y', y1', y2'⟩ := centre_far h' hO' b2
    rcases T.side_of (far_connected x b1) hdis with k | k
    · exact disjoint_left.1 hd y1 (k y2)
    · exact disjoint_left.1 a6 y1' (k y2')

/-! ### The other loops -/

/-- The traces in P of the sides of the large loops and of the central loop, and the two trivial ones. -/
def traces (P : Window) (δ : ℝ) (r : Tour) : Set (Set Sph) :=
  {∅, onSphere P} ∪ {A | ∃ W t, Occurs (walls false (signs r)) W ∧ (δ ≤ W.loop.diameter ∨ W.loop.trace = centreOf r) ∧ A = closure (W.side t) ∩ onSphere P}

theorem traces_finite (h : Fine r) (hδ : 0 < δ) : (traces P δ r).Finite := by
  have hS := h.seen.nice.valid false
  refine (by simp : ({∅, onSphere P} : Set (Set Sph)).Finite).union ?_
  obtain ⟨C, ⟨c, hC⟩, e⟩ := centre_wall h
  have hN := (hS.2.2.1 δ hδ).union (finite_singleton c)
  have h2 : (univ : Set Side).Finite := by
    refine Set.Finite.subset (s := {.left, .right}) (by simp) fun s _ => by cases s <;> simp
  refine ((hN.prod h2).image fun q : ℕ × Side => closure ((selectedWall (walls false (signs r)) q.1).side q.2) ∩ onSphere P).subset ?_
  rintro A ⟨W, t, ⟨n, hn⟩, hW, rfl⟩
  have hsel : selectedWall (walls false (signs r)) n = W := by unfold selectedWall; rw [hn]; rfl
  refine ⟨(n, t), ⟨?_, trivial⟩, by dsimp only; rw [hsel]⟩
  rcases hW with hW | hW
  · exact .inl ⟨W, hn, hW⟩
  · refine .inr ?_
    have hl := P192.simple_eq_of_trace (P202.valid_of hS ⟨n, hn⟩).1 (P202.valid_of hS ⟨c, hC⟩).1 (hW.trans e.symm)
    exact hS.2.1 n c W C hn hC hl

theorem frontier_pt (A : Set Sph) : frontier (pt ⁻¹' A) = pt ⁻¹' frontier A :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe A).symm

/-- **The other loops**: r₀ shows their traces in P. -/
theorem other_side (hR : Room V O δ) (hV : IsPreconnected (V : Set ℂ)) (hP : points P ⊆ points V) (h : Fine r) (h₀ : Fine r')
    (hl : Link V O r r') {n : ℕ} (hn : Met r.2.1 n) (hk : (caller r.2.1 n).kind = 0) {W : Wall} (hW : Occurs (walls false (signs r)) W) {t : Side}
    (hr : region r n = W.side t) (hs : ¬Small V O δ r W) : closure (W.side t) ∩ onSphere P ∈ traces P δ r' := by
  have hv := P202.valid_of (h.seen.nice.valid false) hW
  have T := P209.sides hv t
  have hPV : onSphere P ⊆ onSphere V := image_mono hP
  by_cases hm : (W.loop.trace ∩ onSphere V).Nonempty
  swap
  · have hd : Disjoint (onSphere V) W.loop.trace := (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hm)).symm
    left
    rcases T.side_of (hV.image _ OnePoint.continuous_coe.continuousOn) hd with k | k
    · exact .inr (inter_eq_right.2 ((hPV.trans k).trans subset_closure))
    · refine .inl (eq_empty_of_forall_notMem fun y hy => ?_)
      have hy2 := k (hPV hy.2)
      rcases (T.closureA ▸ hy.1 : y ∈ W.side t ∪ W.loop.trace) with q | q
      · exact disjoint_left.1 T.disj q hy2
      · exact disjoint_left.1 T.symm.disjA hy2 q
  right
  by_cases hO : W.loop.trace ⊆ onSphere O
  · obtain ⟨X, hX, hWX⟩ := hl.walls.1 W hW hO
    refine ⟨X, t, hX, ?_, by rw [P556.sameWall_sides hWX]⟩
    rw [← hWX.1]
    by_contra hc
    rw [not_or, not_le] at hc
    exact hs ⟨hO, hm, hc.1, fun e => hc.2 (e.trans (hl.centre (e ▸ hO)))⟩
  -- a crossing loop
  obtain ⟨_, hxW, x, hxV, rfl⟩ := hm
  have hdom : ∀ {r : Tour}, Fine r → ∀ {n}, Met r.2.1 n → points (caller r.2.1 n).node.domain = pt ⁻¹' region r n := fun h n hn => by
    ext z; exact (h.seen.tame n hn).fits.mem_iff.symm
  have hfr : ∀ {r : Tour} (h : Fine r) {n} (hn : Met r.2.1 n) {W : Wall} {t : Side}, Occurs (walls false (signs r)) W → region r n = W.side t →
      frontier (points (caller r.2.1 n).node.domain) = pt ⁻¹' W.loop.trace := fun h n hn W t hW hr => by
    rw [hdom h hn, hr, frontier_pt, (P209.sides (P202.valid_of (h.seen.nice.valid false) hW) t).frontierA]
  have hcr : CrossingCaller (caller r.2.1 n) (points V) (points O) := by
    refine ⟨⟨x, .inl (.inl ?_), hxV⟩, ?_, fun hc => ?_⟩
    · rw [hfr h hn hW hr]; exact hxW
    · obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := mem_closure_iff.1 (T.clA hxW) _ (P209.isOpen_onSphere V) ⟨x, hxV, rfl⟩
      exact ⟨z, by rw [hdom h hn, hr]; exact h2, hz⟩
    · obtain ⟨y, hy, hn'⟩ := not_subset.1 hO
      cases y using OnePoint.rec with
      | infty => exact h.seen.nice.noPole false W hW hy
      | coe z =>
        refine hn' ⟨z, hc (frontier_subset_closure ?_), rfl⟩
        rw [hfr h hn hW hr]; exact hy
  obtain ⟨m, m1, m2, m3⟩ := hl.cross n hn hk hcr
  obtain ⟨-, X, s, -, -, hX, -, x2, -⟩ := region_side h₀.seen m1 m2
  have hside : ∀ z ∈ points V, pt z ∈ W.side t ↔ pt z ∈ X.side s := fun z hz => by
    have := Set.ext_iff.1 m3 z
    rw [hdom h hn, hdom h₀ m1, hr, x2] at this
    simpa [hz] using this
  have key : ∀ {A B : Set Sph}, (∀ z ∈ points V, pt z ∈ A ↔ pt z ∈ B) → ∀ z ∈ points V, pt z ∈ closure A → pt z ∈ closure B :=
    fun hAB z hz hA => mem_closure_iff.2 fun o ho hzo => by
      obtain ⟨_, ⟨h1, w, hw, rfl⟩, h2⟩ := mem_closure_iff.1 hA _ (ho.inter (P209.isOpen_onSphere V)) ⟨hzo, z, hz, rfl⟩
      exact ⟨_, h1, (hAB w hw).1 h2⟩
  have T' := P209.sides (P202.valid_of (h₀.seen.nice.valid false) hX) s
  refine ⟨X, s, hX, ?_, ?_⟩
  · by_contra hc
    rw [not_or, not_le] at hc
    have hxX : pt x ∈ X.loop.trace := by
      have h1 := key hside x hxV (T.clA hxW)
      rw [T'.closureA] at h1
      exact h1.resolve_left fun h2 => disjoint_left.1 T.disjA ((hside x hxV).2 h2) hxW
    obtain ⟨ρ, b1, b2, b3⟩ := in_ball hR hxV hxX hc.1
    obtain ⟨Y, hY, hYX⟩ := hl.walls.2 X hX (b3.trans (image_mono b2))
    have e : W.loop = Y.loop := by
      by_contra hne
      exact disjoint_left.1 ((h.seen.nice.valid false).2.2.2 W Y hW hY hne) hxW (hYX.1 ▸ hxX)
    exact hO (by rw [e, hYX.1]; exact b3.trans (image_mono b2))
  · ext y
    constructor
    · rintro ⟨h1, z, hz, rfl⟩
      exact ⟨key hside z (hP hz) h1, z, hz, rfl⟩
    · rintro ⟨h1, z, hz, rfl⟩
      exact ⟨key (fun w hw => (hside w hw).symm) z (hP hz) h1, z, hz, rfl⟩

end CriticalFK.P1551
#print axioms CriticalFK.P1551.small_disk
#print axioms CriticalFK.P1551.other_side
#print axioms CriticalFK.P1551.traces_finite
