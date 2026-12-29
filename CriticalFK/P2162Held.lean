import CriticalFK.P2162Tour
import CriticalFK.P2067Rim
import CriticalFK.P2056Det

/-! P2162, part 2: **what the moved exploration inherits, address by address** (`held_of`). `Pair` collects what is used of r (visits B) and of w (visits A), which is r seen through w ↦ z + a w in
the unit t. Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2162
open CriticalFK.I01
open K13 (Data Visit)
open P1552 P1553
open P701 (affineSphere)
open P1993 (Moved)
open P1991 (Fine)

/-- All that is used of both. -/
structure Pair (t : ℝ) (z a : ℂ) (r : Full) (B : Visits) (w : Full) (A : Visits) : Prop where
  unit : 0 < t
  ratio : a ≠ 0
  moved : Moved t z a r w
  fine : Fine r B
  cont : ∀ n, Visited B n → ∀ j, ContinuousOn (track r.2 n j) {u | (u : ℝ≥0∞) < life r.2 n j}
  marks : Function.Injective r.1.1.2.1.1.1.2
  labels : P560.LabelFine r.1.1.1
  good : Good w A
  finish : Finish w A
  fair : P231.Fair r.2.1.1.1
  fair' : P231.Fair w.2.1.1.1
  rooted : P1896.Rooted r.2.1.1.1 r.2.1.1.2.2.1
  rooted' : P1896.Rooted w.2.1.1.1 w.2.1.1.2.2.1

variable {t : ℝ} {z a : ℂ} {r w : Full} {A B : Visits} (P : Pair t z a r B w A)
include P

/-! ### Links -/

theorem Pair.node (b : S12.Address) : P598.nodeAt w.1.1 b = (P598.nodeAt r.1.1 b).map (convertNode t) := by
  rw [P.moved.input, P1996.node_unit]; rfl

/-- The node of r at b, and the visits of both there. -/
theorem Pair.shows (b : S12.Address) : ∃ p, P598.nodeAt r.1.1 b = some p ∧ (B b).Shows r.2.1 b p ∧ P598.nodeAt w.1.1 b = some (convertNode t p) ∧ (A b).Shows w.2.1 b (convertNode t p) := by
  obtain ⟨p,hp,hs⟩ := node_shows P.fine.tour b
  obtain ⟨p',hp',hs'⟩ := node_shows P.good.tour b
  have e := P.node b
  rw [hp] at e
  obtain rfl := Option.some.inj (hp'.symm.trans e)
  exact ⟨p,hp,hs,hp',hs'⟩

theorem Pair.start (b : S12.Address) : (A b).start = 0 ↔ (B b).start = 0 := by
  obtain ⟨p,hp,-,hp',-⟩ := P.shows b
  exact not_iff_not.1 ((P.good.births.source b _ hp').symm.trans (P.fine.births.source b p hp))

theorem Pair.fresh (b : S12.Address) : (A b).fresh = (B b).fresh := by
  have := (fresh_start P.good.tour.1 b).trans ((P.start b).trans (fresh_start P.fine.tour.1 b).symm)
  exact Bool.eq_iff_iff.2 this

theorem Pair.goal (b : S12.Address) : (A b).goal = (B b).goal :=
  (P2056.goal_moved P.unit P.moved P.good P.finish P.labels b).symm.trans (P1991.goal_read P.fine b)

theorem Pair.positive (b : S12.Address) : (A b).positive = (B b).positive := by
  obtain ⟨p,-,hs,-,hs'⟩ := P.shows b
  exact congrArg Prod.fst (hs'.sign.symm.trans hs.sign)

theorem Pair.alive (b : S12.Address) (s : ℝ≥0) : (((A b).start + s : ℝ≥0) : ℝ≥0∞) < life w.2 (A b).caller (A b).goal ↔
    (((B b).start + t.toNNReal * s : ℝ≥0) : ℝ≥0∞) < life r.2 (B b).caller (B b).goal := by
  obtain ⟨p,-,hs,-,hs'⟩ := P.shows b
  rw [← shows_life hs, ← shows_life hs', P1996.life_unit P.unit]

theorem Pair.core (b : S12.Address) : P598.core .marks w.1.1 b = affineSphere z a ⁻¹' P598.core .marks r.1.1 b := by
  rw [P.moved.input]; exact P1996.core_seen P.ratio P.marks b

theorem Pair.cell (b : S12.Address) : P1993.cell w.2 A b = affineSphere z a ⁻¹' P1993.cell r.2 B b := by
  rw [show P1993.cell w.2 A b = P598.core .marks w.1.1 b from (P.good.tour.2 b).2.1.symm, show P1993.cell r.2 B b = P598.core .marks r.1.1 b from (P.fine.tour.2 b).2.1.symm]
  exact P.core b

omit P in
theorem side_ix (σ : S07.Side) : ∃ k, sideIx k = σ := by cases σ; exacts [⟨0,rfl⟩,⟨1,rfl⟩]

/-- **Cuts correspond.** -/
theorem Pair.cut {b : S12.Address} {i : ℕ} {s : ℝ≥0} {σ : S07.Side} : (A b).Cut w.2.1 i ((A b).start + s,σ) ↔ (B b).Cut r.2.1 i ((B b).start + t.toNNReal * s,σ) := by
  obtain ⟨k,rfl⟩ := side_ix σ
  rw [← P.good.births.born, ← P.fine.births.born, P.moved.input]
  exact P1996.born_seen P.unit b i k s

/-- **Signs of the jumps.** -/
theorem Pair.sign {b : S12.Address} {i : ℕ} {u u' : ℝ≥0} {σ : S07.Side} (h : (A b).Cut w.2.1 i (u,σ)) (h' : (B b).Cut r.2.1 i (u',σ)) :
    0 < jump w.2 (A b).caller (A b).goal σ u ↔ 0 < jump r.2 (B b).caller (B b).goal σ u' := by
  have h1 := P.good.births.sign _ _ _ _ h
  have h2 := P.fine.births.sign _ _ _ _ h'
  rw [P.node, Option.map_map] at h1
  have e : (if 0 < jump w.2 (A b).caller (A b).goal σ u then (true,S07.toBool σ) else (false,false)) =
      if 0 < jump r.2 (B b).caller (B b).goal σ u' then (true,S07.toBool σ) else (false,false) := Option.some.inj (h1.symm.trans h2)
  clear h1 h2
  by_cases c : 0 < jump w.2 (A b).caller (A b).goal σ u <;> by_cases c' : 0 < jump r.2 (B b).caller (B b).goal σ u' <;> simp [c,c'] at e ⊢

/-! ### Callers -/

theorem Pair.met (b : S12.Address) : K13.Met r.2.1 (B b).caller := P1991.tour_met P.fine.tour.1 b
theorem Pair.met' (b : S12.Address) : K13.Met w.2.1 (A b).caller := P1991.tour_met P.good.tour.1 b
theorem Pair.fits (b : S12.Address) : P223.Fits (K13.quantum r.2.1 (B b).caller) (K13.caller r.2.1 (B b).caller).node.domain := P1864.fits_of (P.fine.shown.charts _ (P.met b))
theorem Pair.fits' (b : S12.Address) : P223.Fits (K13.quantum w.2.1 (A b).caller) (K13.caller w.2.1 (A b).caller).node.domain := P1864.fits_of (P.moved.sharp.charts _ (P.met' b))

/-- **Regions and kinds correspond.** -/
theorem Pair.region : ∀ b, S11.callerRegion (K13.alone w.2.1) 0 (A b).caller = affineSphere z a ⁻¹' S11.callerRegion (K13.alone r.2.1) 0 (B b).caller ∧
    ((K13.caller w.2.1 (A b).caller).kind = 0 ↔ (K13.caller r.2.1 (B b).caller).kind = 0) := by
  have first : ∀ b, (B b).fresh = true → S11.callerRegion (K13.alone w.2.1) 0 (A b).caller = affineSphere z a ⁻¹' S11.callerRegion (K13.alone r.2.1) 0 (B b).caller ∧
      ((K13.caller w.2.1 (A b).caller).kind = 0 ↔ (K13.caller r.2.1 (B b).caller).kind = 0) := fun b hf => by
    obtain ⟨p1,p2⟩ := fresh_part P.fine.tour.1 b hf
    obtain ⟨q1,q2⟩ := fresh_part P.good.tour.1 b ((P.fresh b).trans hf)
    refine ⟨?_,by rw [q2, p2, P.positive]⟩
    have e := P.cell b
    unfold P1993.cell at e
    rw [p1, q1] at e
    have e1 := P2067.fits_regular (P.fits b)
    have e2 := P2067.fits_regular (P.fits' b)
    refine e2.symm.trans ?_
    refine (congrArg interior e).trans ?_
    rw [← P1991.move_coe P.ratio, ← Homeomorph.preimage_interior]
    exact congrArg _ e1
  refine K13.address_cases _ (first _ P.fine.tour.1.blue.fresh) (first _ P.fine.tour.1.red.fresh) fun b i ih => ?_
  by_cases hf : (B (K13.kid b i)).fresh = true
  · exact first _ hf
  · rcases child_two P.fine.tour.1 b i with ⟨h,-⟩ | ⟨h,h1,-⟩
    · exact absurd h hf
    · rcases child_two P.good.tour.1 b i with ⟨h',-⟩ | ⟨-,h1',-⟩
      · exact absurd ((P.fresh _).symm.trans h') hf
      · rw [h1, h1']; exact ih

omit P in
theorem kind_eq {D E : Data} {n m : ℕ} (hn : K13.Met D.1 n) (hm : K13.Met E.1 m) (h : (K13.caller D.1 n).kind = 0 ↔ (K13.caller E.1 m).kind = 0) :
    (K13.caller D.1 n).kind = (K13.caller E.1 m).kind := by
  have k1 := hn.2; have k2 := hm.2
  revert k1 k2 h
  generalize (K13.caller D.1 n).kind = k
  generalize (K13.caller E.1 m).kind = l
  revert k l; decide

/-- **Numbers correspond.** -/
theorem Pair.partner (b : S12.Address) : P1998.Partner z a r.2 w.2 (B b).caller (A b).caller := by
  obtain ⟨hR,hk⟩ := P.region b
  have hc := P.fine.shown.charts
  unfold P1998.Partner
  by_cases hi : z = 0 ∧ a = 1
  · rw [ite_eq_left hi]
    have h2 := P.moved.root
    rw [ite_eq_left hi] at h2
    have h1 := P.moved.signed
    obtain ⟨rfl,rfl⟩ := hi
    have o : P1853.Over (w.1.1,w.2) (r.1.1,r.2) := ⟨h1.trans (by rw [P701.zoom_id]),h2⟩
    have m1 : K13.Met r.2.1 (A b).caller := (P1853.met_over o _).1 (P.met' b)
    have e1 : K13.caller w.2.1 (A b).caller = K13.caller r.2.1 (A b).caller := P1853.caller_over o _
    rw [P701.affine_id, preimage_id] at hR
    have d := P1864.domain_eq (P.moved.sharp.charts _ (P.met' b)) (hc _ (P.met b)) hR
    rw [e1] at d hk
    exact P1896.slot_unique (d := K13.depth) (b := (K13.alone r.2.1).1) (s := 0) P.fair P.rooted m1.1 (P.met b).1 d (kind_eq m1 (P.met b) hk)
  · rw [ite_eq_right hi]
    have n1 := P2056.names_of P.fair P.rooted hc (P.met b)
    have n2 := P2056.names_of P.fair' P.rooted' P.moved.sharp.charts (P.met' b)
    rw [hR, show decide ((K13.caller w.2.1 (A b).caller).kind = 0) = decide ((K13.caller r.2.1 (B b).caller).kind = 0) from decide_eq_decide.2 hk] at n2
    exact ⟨_,n1,n2⟩

theorem Pair.aim (b : S12.Address) (i : ℕ) : affineSphere z a (aim w.2 (A b).caller i) = aim r.2 (B b).caller i := (P.moved.ends _ _ (P.met b) (P.partner b)).2 i

/-- **Rims correspond**: the rim is the closed region without the open one. -/
theorem Pair.rim (b : S12.Address) : P1991.rimSet w.2 (A b).caller = affineSphere z a ⁻¹' P1991.rimSet r.2 (B b).caller := by
  have key : ∀ {q : S11.QuantumChart} {U : Window}, P223.Fits q U → q.embed '' S04.boundaryCircle = closure (q.embed '' IGBlueprint.D) \ q.embed '' IGBlueprint.D := fun {q U} f => by
    have hcl : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
    have e : closure (q.embed '' IGBlueprint.D) = q.embed '' Metric.closedBall 0 1 := by
      refine Subset.antisymm (closure_minimal (image_mono Metric.ball_subset_closedBall) ((isCompact_closedBall _ _).image q.continuous_embed).isClosed) ?_
      rw [← hcl]; exact image_closure_subset_closure_image q.continuous_embed
    rw [e]
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨⟨v,P1863.circle_closed hv,rfl⟩,?_⟩
      rintro ⟨u,hu,h⟩
      obtain rfl := f.2 (hcl.superset (Metric.ball_subset_closedBall hu)) (hcl.superset (P1863.circle_closed hv)) h
      exact (ne_of_lt (mem_ball_zero_iff.1 hu)) hv
    · rintro ⟨⟨v,hv,rfl⟩,h⟩
      refine ⟨v,?_,rfl⟩
      have h1 : ¬‖v‖ < 1 := fun h2 => h ⟨v,mem_ball_zero_iff.2 h2,rfl⟩
      exact le_antisymm (mem_closedBall_zero_iff.1 hv) (not_lt.1 h1)
  have hR := (P.region b).1
  have e1 := key (P.fits b)
  have e2 := key (P.fits' b)
  change P1991.rimSet r.2 _ = closure (S11.callerRegion (K13.alone r.2.1) 0 _) \ S11.callerRegion (K13.alone r.2.1) 0 _ at e1
  change P1991.rimSet w.2 _ = closure (S11.callerRegion (K13.alone w.2.1) 0 _) \ S11.callerRegion (K13.alone w.2.1) 0 _ at e2
  rw [e1, e2, hR, P1991.closure_move P.ratio]; rfl

/-! ### Points -/

/-- **The point of w at the time s after the start of b is the moved point of r at the time ts.** -/
theorem Pair.point (b : S12.Address) {s : ℝ≥0} (hs : (((A b).start + s : ℝ≥0) : ℝ≥0∞) < life w.2 (A b).caller (A b).goal) :
    affineSphere z a (track w.2 (A b).caller (A b).goal ((A b).start + s)) = track r.2 (B b).caller (B b).goal ((B b).start + t.toNNReal * s) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 P.unit
  set x := affineSphere z a (track w.2 (A b).caller (A b).goal ((A b).start + s)) with hx
  set f := track r.2 (B b).caller (B b).goal with hf
  set u := (B b).start + t.toNNReal * s with hu
  have hul : (u : ℝ≥0∞) < life r.2 (B b).caller (B b).goal := (P.alive b s).1 hs
  by_contra hne
  have ho : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < life r.2 (B b).caller (B b).goal} := isOpen_lt ENNReal.continuous_coe continuous_const
  have h1 : ∀ᶠ y : ℝ≥0 in 𝓝 u, (y : ℝ≥0∞) < life r.2 (B b).caller (B b).goal ∧ f y ≠ x :=
    Filter.Eventually.and (ho.mem_nhds hul) (((P.cont _ ⟨b,rfl⟩ _).continuousAt (ho.mem_nhds hul)).eventually_ne (Ne.symm hne))
  obtain ⟨v,hv,hv'⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := u)).1 (mem_nhdsWithin_of_mem_nhds h1)
  -- the time of w which belongs to v
  obtain ⟨s',hs',e⟩ : ∃ s' > s, v = (B b).start + t.toNNReal * s' := by
    obtain ⟨d,rfl⟩ := exists_add_of_le (le_of_lt (mem_Ioi.1 hv))
    have hd : 0 < d := by simpa using hv
    refine ⟨s + t.toNNReal⁻¹ * d,lt_add_of_pos_right _ (mul_pos (inv_pos.2 hT) hd),?_⟩
    rw [mul_add, mul_inv_cancel_left₀ hT.ne', ← add_assoc]
  have hvl := (hv' ⟨hv,le_rfl⟩).1
  rw [e] at hvl
  have hsl := (P.alive b s').2 hvl
  have t1 := P.good.births.trunk b s s' hs' hsl
  have t2 := P.fine.births.trunk b _ _ (mul_lt_mul_of_pos_left hs' hT) hvl
  rw [P.moved.input, trunk_unit P.unit, P1991.trunk_reframe P.ratio P.marks, t2] at t1
  have hm : track w.2 (A b).caller (A b).goal ((A b).start + s) ∈ track w.2 (A b).caller (A b).goal '' Icc ((A b).start + s) ((A b).start + s') := ⟨_,⟨le_rfl,by gcongr⟩,rfl⟩
  rw [← t1] at hm
  obtain ⟨y,⟨hy1,hy2⟩,hy⟩ := hm
  rcases hy1.eq_or_lt with h | h
  · exact hne (by rw [hx, ← hy, ← h])
  · exact (hv' ⟨h,by rw [e]; exact hy2⟩).2 hy

/-! ### The four clauses -/

/-- A cut of w and the cut of r which belongs to it. -/
theorem Pair.cut_back {b : S12.Address} {i : ℕ} {u : ℝ≥0} {σ : S07.Side} (h : (A b).Cut w.2.1 i (u,σ)) : ∃ s, u = (A b).start + s ∧ (B b).Cut r.2.1 i ((B b).start + t.toNNReal * s,σ) := by
  obtain ⟨s,rfl⟩ := exists_add_of_le (show (A b).start ≤ u from le_of_lt h.1.2)
  exact ⟨s,rfl,P.cut.1 h⟩

/-- **`Held`**. -/
theorem held_of : P2058.Held w A := by
  have hinj : Function.Injective (affineSphere z a) := P1990.aff_injective P.ratio
  have T := P.good.tour.1
  have R := P.fine.tour.1
  -- the cell of a child is the closed piece
  have pc : ∀ {b i u σ}, (B b).Cut r.2.1 i (u,σ) → closure (piece r.2 (B b).caller (B b).goal σ u) = P1993.cell r.2 B (K13.kid b i) := fun h =>
    (P.fine.births.core _ _ _ _ h).symm.trans (P.fine.tour.2 _).2.1
  refine ⟨fun b u h1 h2 => ?_,fun b => closure_minimal (by rintro _ ⟨v,-,rfl⟩; exact P2056.embed_closed _ v) isClosed_closure,fun b i u σ hc hf => ?_,fun b i u σ hc hf => ?_,fun b i u σ hc hn => ?_⟩
  · refine closure_minimal ?_ isClosed_closure (P.finish.around _ ⟨b,rfl⟩ _ _ _ h1 h2)
    refine iUnion₂_subset ?_
    rintro ⟨x,σ⟩ ⟨g1,g2,g3⟩
    obtain ⟨i,hi⟩ := P.good.births.all b x σ ⟨⟨zero_le.trans_lt g1,g2,g3⟩,g1⟩
    refine subset_closure.trans ?_
    rw [← P.good.births.core _ _ _ _ hi]
    refine subset_trans (b := K13.core w.1.1 b) ?_ (P.good.tour.2 b).2.1.subset
    exact P1855.core_kid _ _ _
  · obtain ⟨k1,k2,-,-,-⟩ := kept T hc hf
    have l1 := P.finish.starts (K13.kid b i)
    rw [k1, k2] at l1
    refine ⟨l1,hinj ?_⟩
    obtain ⟨s,rfl,hc'⟩ := P.cut_back hc
    obtain ⟨m1,m2,m3,m4,-⟩ := kept R hc' ((P.fresh _).symm.trans hf)
    have e1 := P.point (K13.kid b i) (s := 0) (by rw [add_zero]; exact P.finish.starts _)
    rw [mul_zero, add_zero, add_zero, k1, k2, m1, m2] at e1
    rw [e1, P.point b hc.1.1.2.1]
    exact (P.fine.contacts.keep _ ⟨b,rfl⟩ _ _ _ m3 _ ((P1991.passes_iff _ _ _ _).1 m4)).2
  · obtain ⟨s,rfl,hc'⟩ := P.cut_back hc
    obtain ⟨m1,-,m3,m4,m5⟩ := kept R hc' ((P.fresh _).symm.trans hf)
    have key : ∀ l, aim w.2 (A b).caller l ∈ P1993.cell w.2 A (K13.kid b i) ↔ (B b).Stays r.2.1 ((B b).start + t.toNNReal * s,σ) l := fun l => by
      rw [P1991.passes_iff, P.fine.contacts.stays _ ⟨b,rfl⟩ _ _ _ m3, pc hc', P.cell, mem_preimage, P.aim]
    rw [P.goal]
    exact ⟨(key _).2 m4,fun l hl => m5 l ((key l).1 hl)⟩
  · obtain ⟨s,rfl,hc'⟩ := P.cut_back hc
    have hn' : jump r.2 (B b).caller (B b).goal σ ((B b).start + t.toNNReal * s) < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h => hn.not_gt ((P.sign hc hc').2 h)) hc'.1.1.2.2
    rw [P.fresh, kept_iff R hc' hn', P.rim, P.cell, P1991.arc_moved P.ratio, ← pc hc']
    simp only [P1991.passes_iff]
    exact P.fine.contacts.some _ ⟨b,rfl⟩ _ _ _ ⟨hc'.1.1.1,hc'.1.1.2.1,hn'⟩

end CriticalFK.P2162
#print axioms CriticalFK.P2162.held_of
