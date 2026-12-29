import CriticalFK.P227Looks
import CriticalFK.P227Means
import CriticalFK.P227Patterns

/-! P227: finitely many small balls cover the comparison window. The callers which are inside none of them have
finitely many pictures, and two callers with the same picture have the same domain, layer and field there. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P214

structure Balls (K₂ : Set ℂ) (U : Window) (δ : ℝ) (m : ℕ) where
  B : Fin m → Window
  B' : Fin m → Window
  conn : ∀ i, IsPreconnected (points (B i))
  comp : ∀ i, IsCompact (closure (points (B i)))
  sub : ∀ i, closure (points (B i)) ⊆ points (B' i)
  le : ∀ i, B' i ≤ U
  small : ∀ i, ∀ x ∈ points (B' i), ∀ y ∈ points (B' i), dist x y < δ
  cover : K₂ ⊆ ⋃ i, points (B i)

theorem points_ball (x : ℂ) (r : ℝ) : points (win (ball x r)) = ball x r := isOpen_ball.interior_eq

theorem exists_balls {K₂ : Set ℂ} {U : Window} (hK : IsCompact K₂) (hU : K₂ ⊆ points U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, Nonempty (Balls K₂ U δ m) := by
  have h : ∀ x ∈ K₂, ∃ r > 0, r < δ / 4 ∧ ball x (2 * r) ⊆ points U := fun x hx => by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 U.isOpen x (hU hx)
    refine ⟨min (r / 2) (δ / 8), by positivity, (min_le_right _ _).trans_lt (by linarith), (ball_subset_ball ?_).trans h⟩
    linarith [min_le_left (r / 2) (δ / 8)]
  choose! r h0 h1 h2 using h
  obtain ⟨t, ht, hc⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (h0 x hx)
  let e := t.equivFin.symm
  have hr : ∀ i, 0 < r (e i) := fun i => h0 _ (ht _ (e i).2)
  refine ⟨t.card, ⟨⟨fun i => win (ball (e i : ℂ) (r (e i))), fun i => win (ball (e i : ℂ) (2 * r (e i))), fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i x hx y hy => ?_, fun z hz => ?_⟩⟩⟩
  · rw [points_ball]; exact (convex_ball _ _).isPreconnected
  · rw [points_ball]; exact isBounded_ball.isCompact_closure
  · rw [points_ball, points_ball]; exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith [hr i]))
  · intro z hz
    have hz : z ∈ points (win (ball (e i : ℂ) (2 * r (e i)))) := hz
    rw [points_ball] at hz; exact h2 _ (ht _ (e i).2) hz
  · rw [points_ball] at hx hy
    have := h1 _ (ht _ (e i).2)
    have := dist_triangle_right x y (e i : ℂ)
    rw [mem_ball] at hx hy; linarith
  · obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hc hz)
    refine mem_iUnion.2 ⟨e.symm ⟨x, hx⟩, ?_⟩
    rw [points_ball, e.apply_symm_apply]; exact hz

variable {K₂ : Set ℂ} {U : Window} {δ : ℝ} {m : ℕ}

/-- The caller is inside none of the balls. -/
def Balls.Big (A : Balls K₂ U δ m) (C : UnroutedCaller) : Prop := ∀ i, ¬ closure (points C.node.domain) ⊆ points (A.B' i)

abbrev Pic (m : ℕ) : Type := (Fin m → Option (Option CellPattern)) × ℝ × Fin 3 × Bool × ℝ

def Balls.pic (A : Balls K₂ U δ m) (O : Fin m → Window) (C : UnroutedCaller) : Pic m :=
  (fun i => look C (A.B i) (O i) (A.B' i), C.node.mean, C.kind, C.interiorSide, C.root.mean)

/-- What is used of the base sample at the callers. -/
structure Base (d : DepthReader) (b : ComparisonBase) (U : Window) (A : Balls K₂ U δ m) (O : Fin m → Window) : Prop where
  lift : ∀ s C, CanonicalCaller d (b.scalar s) (b.roots s) C → ∃ h : PlaneField, IsRealLift (b.scalar s) h ∧ C.node.field = restrictField C.node.domain h
  common : ∀ s r, localField U (b.scalar s) = localField U (b.scalar r)
  fine : ∀ i s C, CanonicalCaller d (b.scalar s) (b.roots s) C → Fine (A.B i) C.node.domain C.node.mean C.node.field
  shrink : ∀ i, A.B i ≤ O i
  finite : {r | ∃ s C, CanonicalCaller d (b.scalar s) (b.roots s) C ∧ r = A.pic O C}.Finite

theorem base_ae (h1 : S11.P6_11) (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (hf : U6_1f_measurability) {d : DepthReader} (hd : IsGraphDepth d)
    {K : Set ℂ} {p q : Sph} {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) (A : Balls K₂ U δ m) :
    ∀ᵐ b ∂P, ∃ O, Base d b U A O := by
  obtain ⟨F, hF, hm⟩ := means_ae ha hb hh hP
  have hpat := fun i => patterns_ae h1 ha hb hh hf hd hP (K := closure (points (A.B i))) (U := A.B' i) (A.le i)
    ⟨A.comp i, A.sub i, hP.2.1.2.2.1, fun h => hP.2.1.2.2.2.1 ((image_mono (A.le i)) h), fun h => hP.2.1.2.2.2.2 ((image_mono (A.le i)) h)⟩
  filter_upwards [hm, ae_all_iff.2 hpat, ae_all_iff.2 fun i => fine_ae ha hb hh hP (A.B i), P231.ae_common hP,
    P231.ae_scalar hP (P208.selected_liftAtWall_of hb hh true), P231.ae_scalar hP (P208.selected_liftAtWall_of hb hh false)] with b g1 g2 g3 g4 g5 g6
  choose O hO1 hO2 hO3 using fun i => look_finite (g2 i) subset_closure
  refine ⟨O, ⟨fun s C hC => ?_, g4, fun i s C hC => g3 i s _ C hC, hO1, ?_⟩⟩
  · obtain ⟨n', σ, a, W, hW, -, -, hC, -⟩ := hC
    rw [hC]
    have e : selectedWall (comparisonWalls (b.scalar s)) n' = W := by
      unfold selectedWall; rw [hW]; rfl
    have ho : LiftAtWall (b.scalar s) W (liftAtWall (b.scalar s) W) := by
      unfold comparisonWalls at hW
      split_ifs at hW
      · exact g5 s W ⟨_, hW⟩
      · exact g6 s W ⟨_, hW⟩
    refine ⟨liftAtWall (b.scalar s) W, ho.1, ?_⟩
    subst e
    exact (P214.sweepNode_field_eq_restrict _ _ _ a).trans (MoT.S03S2.rest_rest (P214.sweepNode_domain_subset_root _ _ _ a) le_top _)
  · refine ((Finite.pi fun i => hO3 i).prod (hF.prod (finite_univ.prod (finite_univ.prod hF)))).subset ?_
    rintro _ ⟨s, C, hC, rfl⟩
    exact ⟨fun i _ => ⟨s, C, hC, rfl⟩, (g1 s _ C hC).1, mem_univ _, mem_univ _, (g1 s _ C hC).2⟩

variable {A : Balls K₂ U δ m} {O : Fin m → Window} {d : DepthReader} {b : ComparisonBase} {C C' : UnroutedCaller} {s s' : ℕ}

theorem pic_agree (H : Base d b U A O) (hC : CanonicalCaller d (b.scalar s) (b.roots s) C) (hC' : CanonicalCaller d (b.scalar s') (b.roots s') C')
    (hbig : A.Big C) (hbig' : A.Big C') (h : A.pic O C = A.pic O C') (i : Fin m) : Agrees C C' (A.B i) :=
  look_agree (H.shrink i) (A.conn i) (H.fine i s C hC) (H.fine i s' C' hC') (hbig i) (hbig' i) (congrFun (congrArg Prod.fst h) i)

theorem pic_dom (H : Base d b U A O) (hC : CanonicalCaller d (b.scalar s) (b.roots s) C) (hC' : CanonicalCaller d (b.scalar s') (b.roots s') C')
    (hbig : A.Big C) (hbig' : A.Big C') (h : A.pic O C = A.pic O C') : points C.node.domain ∩ K₂ = points C'.node.domain ∩ K₂ ∧
      (hl C).trace ∩ K₂ = (hl C').trace ∩ K₂ := by
  have key : ∀ {S S' : Set ℂ}, (∀ i, S ∩ points (A.B i) = S' ∩ points (A.B i)) → S ∩ K₂ = S' ∩ K₂ := fun {S S'} hS => by
    ext z
    refine and_congr_left fun hz => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (A.cover hz)
    exact ⟨fun h => ((hS i).subset ⟨h, hi⟩).1, fun h => ((hS i).superset ⟨h, hi⟩).1⟩
  exact ⟨key fun i => (pic_agree H hC hC' hbig hbig' h i).dom, key fun i => (pic_agree H hC hC' hbig hbig' h i).lay⟩

theorem ev_shift' {D : Window} {φ : PlaneTest} (h : tsupport (φ : ℂ → ℝ) ⊆ points D) (k : Fld D) (s : ℝ) :
    P211.ev D φ (shift k s) = P211.ev D φ k + s * mass φ := by
  unfold P211.ev
  rw [dite_eq_left h, dite_eq_left h, Lib.N21_2.shift_apply_window]
  rfl

/-- The fields agree on the common part of the domains. -/
theorem pic_field (H : Base d b U A O) (hC : CanonicalCaller d (b.scalar s) (b.roots s) C) (hC' : CanonicalCaller d (b.scalar s') (b.roots s') C')
    (hbig : A.Big C) (hbig' : A.Big C') (h : A.pic O C = A.pic O C') (hne : ((hl C).trace ∩ K₂).Nonempty) {G : Window}
    (hG : G ≤ U) (g1 : G ≤ C.node.domain) (g2 : G ≤ C'.node.domain) : restrictField G C.node.field = restrictField G C'.node.field := by
  obtain ⟨T, hT, e⟩ := H.lift s C hC
  obtain ⟨T', hT', e'⟩ := H.lift s' C' hC'
  obtain ⟨k, hk⟩ := P231.lifts_on (le_refl U) (H.common s s') hT hT'
  obtain ⟨z, hz, hz'⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (A.cover hz')
  have a := pic_agree H hC hC' hbig hbig' h i
  have hn : ((hl C).trace ∩ points (A.B i)).Nonempty := ⟨z, hz, hi⟩
  have hBU : A.B i ≤ U := fun z hz => A.le i (A.sub i (subset_closure hz))
  have hκ := offset_eq (κ := -(k * commonPeriod)) (H.fine i s C hC) (H.fine i s' C' hC') (a.pat hn) hn fun φ hφ => by
    have t1 : tsupport (φ : ℂ → ℝ) ⊆ points C.node.domain := hφ.trans inter_subset_left
    have t2 : tsupport (φ : ℂ → ℝ) ⊆ points C'.node.domain := hφ.trans (a.dom.subset.trans inter_subset_left)
    have t3 : tsupport (φ : ℂ → ℝ) ⊆ points U := hφ.trans (inter_subset_right.trans hBU)
    rw [e, e', P211.ev_restrict le_top t1, P211.ev_restrict le_top t2, ← P211.ev_restrict le_top t3 T, ← P211.ev_restrict le_top t3 T', hk, ev_shift' t3]
    ring
  have hm : C.node.mean = C'.node.mean := congrArg (fun x : Pic m => x.2.1) h
  rw [hm, sub_self, zero_mul, neg_eq_zero] at hκ
  rw [hκ] at hk
  have hk0 : restrictField U T' = restrictField U T := by
    rw [hk]; ext φ; rw [Lib.N21_2.shift_apply_window]; simp
  rw [e, e', MoT.S03S2.rest_rest g1 le_top, MoT.S03S2.rest_rest g2 le_top, ← MoT.S03S2.rest_rest hG le_top T, ← MoT.S03S2.rest_rest hG le_top T', hk0]

end CriticalFK.P227
#print axioms CriticalFK.P227.exists_balls
#print axioms CriticalFK.P227.base_ae
#print axioms CriticalFK.P227.pic_dom
#print axioms CriticalFK.P227.pic_field
