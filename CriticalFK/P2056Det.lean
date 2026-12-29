import CriticalFK.P2056Over
import CriticalFK.P1990Rim

/-! P2056, part 3: **the comparison** (`alike_of`). r is seen as w (`Moved`), r' has the ends of r up to the number m (`MovedEnds m`); if m is above every caller of r which meets W and leaves V, and above
the goals of the cells of w which do so, then w and r' are `Alike`. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2056
open S10 S11
open K13 (Met caller quantum Data)
open P1832 (Tour)
open P1864 (signs)
open P1897 (bk)
open P1991 (Known MovedBase)
open P1998 (MovedEnds MovedFields Partner seen)
open P1993 (Moved Alike)
open P1552 (Full Visits Visited Good)
open P1553 (Finish aim)
open P598 (Inside localTarget)
open P701 (affineSphere)

variable {z a : ℂ} {V O W U : Window} {m : ℕ} {t : ℝ} {r r' w : Full} {A A' : Visits}

theorem bk_one (D : Window) : bk 0 1 D = D := by
  refine TopologicalSpace.Opens.ext (Set.ext fun v => ?_)
  show (0 : ℂ) + 1 * v ∈ points D ↔ v ∈ points D
  rw [zero_add, one_mul]

/-- **The mate in r of a caller of w and r'.** -/
theorem mate (ha : a ≠ 0) (h : Known (r.1.1,r.2)) (h' : Second z a (r'.1.1,r'.2)) (o : Own r'.2.1.1.1) (E : MovedEnds z a V O m r.2 r'.2) (M : Moved t z a r w)
    (T : P1552.Tour w A) {n : ℕ} (hn : Met w.2.1 n) :
    Met r'.2.1 n ∧ caller r'.2.1 n = caller w.2.1 n ∧ ∃ k, Met r.2.1 k ∧ Partner z a r.2 w.2 k n ∧ Partner z a r.2 r'.2 k n ∧
      (caller r'.2.1 n).node.domain = bk z a (caller r.2.1 k).node.domain ∧ callerRegion (K13.alone w.2.1) 0 n = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 k := by
  have ov := base_over h'.known o E M T
  have hn' : Met r'.2.1 n := (P1853.met_over ov n).2 hn
  have ec : caller r'.2.1 n = caller w.2.1 n := P1853.caller_over ov n
  have fw := P1864.fits_of (M.sharp.charts n hn)
  refine ⟨hn',ec,?_⟩
  by_cases hi : z = 0 ∧ a = 1
  · obtain ⟨rfl,rfl⟩ := hi
    have E1 := P1998.ends_one.1 E
    have ov1 : P1853.Over (r'.1.1,r'.2) (r.1.1,r.2) := ⟨E1.field,E1.root⟩
    have hk := (P1853.met_over ov1 n).1 hn'
    have e1 : (caller r'.2.1 n).node.domain = bk 0 1 (caller r.2.1 n).node.domain := by
      rw [bk_one]; exact congrArg (fun C : UnroutedCaller => C.node.domain) (P1853.caller_over ov1 n)
    refine ⟨n,hk,?_,?_,e1,?_⟩
    · unfold Partner; rw [ite_eq_left ⟨rfl,rfl⟩]
    · unfold Partner; rw [ite_eq_left ⟨rfl,rfl⟩]
    · rw [ec] at e1
      exact region_moved ha (P1864.fits_of (h.shown.charts n hk)) (e1 ▸ fw)
  · obtain ⟨k,h1,h2,h3⟩ := caller_back ha h h' (base_of E) hn'
    have f := P1864.fits_of (h.shown.charts k h1)
    have ew := h3
    rw [show (caller (r'.1.1,r'.2).2.1 n) = caller w.2.1 n from ec] at ew
    have e2 : callerRegion (K13.alone w.2.1) 0 n = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 k := region_moved ha f (ew ▸ fw)
    have e3 : callerRegion (K13.alone r'.2.1) 0 n = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 k :=
      region_moved ha f (h3 ▸ P1864.fits_of (h'.known.shown.charts n hn'))
    have n1 := names_of (D := r.2) h.facts.fair (P1991.centred_of h) h.shown.charts h1
    have n2 := names_of (D := r'.2) h'.known.facts.fair (P1991.centred_of h'.known) h'.known.shown.charts hn'
    have hs : r'.2.1.1.1 = w.2.1.1.1 := ov.1
    have hR : P1896.Rooted w.2.1.1.1 w.2.1.1.2.2.1 := by
      have := P1991.centred_of h'.known
      have e : r'.2.1.1.2.2.1 = w.2.1.1.2.2.1 := ov.2
      rw [← hs, ← e]; exact this
    have n3 := names_of (D := w.2) (hs ▸ h'.known.facts.fair) hR M.sharp.charts hn
    have k1 : (caller r'.2.1 n).kind = (caller r.2.1 k).kind := h2.symm
    have k2 : (caller w.2.1 n).kind = (caller r.2.1 k).kind := ec ▸ k1
    rw [k2, e2] at n3
    rw [k1, e3] at n2
    exact ⟨k,h1,by unfold Partner; rw [ite_eq_right hi]; exact ⟨_,n1,n3⟩,by unfold Partner; rw [ite_eq_right hi]; exact ⟨_,n1,n2⟩,h3,e2⟩

theorem closure_aff (ha : a ≠ 0) (R : Set Sph) : closure (affineSphere z a ⁻¹' R) = affineSphere z a ⁻¹' closure R := by
  rw [P1990.aff_eq ha]; exact ((P38.affineSphere a z ha).preimage_closure R).symm

theorem embed_closed (q : QuantumChart) (v : ℂ) : q.embed v ∈ closure (q.embed '' IGBlueprint.D) := by
  have e : q.embed v = q.embed (closedRetraction v : ℂ) := by unfold QuantumChart.embed; rw [closedRetraction_of_mem]
  have hc : ((closedRetraction v : ℂ)) ∈ closure IGBlueprint.D := by
    show _ ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero]; exact (closedRetraction v).2
  rw [e]
  exact image_closure_subset_closure_image q.continuous_embed ⟨_,hc,rfl⟩

/-- A closed region inside a window: the caller is internal. -/
theorem internal_of {D : Data} {k : ℕ} (hc : ValidQuantumChart K13.depth (K13.alone D.1).1 0 k) {Y : Window} (h : closure (callerRegion (K13.alone D.1) 0 k) ⊆ onSphere Y) :
    InternalCaller (caller D.1 k) (points Y) := by
  intro v hv
  have h1 : pt v ∈ closure (callerRegion (K13.alone D.1) 0 k) := by
    have hm : MapsTo (fun v : ℂ => pt v) (points (caller D.1 k).node.domain) (callerRegion (K13.alone D.1) 0 k) := fun u hu => (P1864.mem_region hc).2 hu
    exact hm.closure OnePoint.continuous_coe hv
  obtain ⟨u,hu,e⟩ := h h1
  rwa [← OnePoint.coe_injective e]

theorem local_none {σ : K13.Slice} {n : ℕ} (h : ∀ i, targetPoint (K13.alone σ) 0 n i ∉ onSphere V) (i : ℕ) : localTarget σ n V i = none := by
  unfold P598.localTarget
  exact dite_eq_right fun ⟨j,hj,_⟩ => h j hj

theorem local_same {σ σ' : K13.Slice} {n n' : ℕ} (h : ∀ i, targetPoint (K13.alone σ) 0 n i = targetPoint (K13.alone σ') 0 n' i) (i : ℕ) :
    localTarget σ n V i = localTarget σ' n' V i := by
  unfold P598.localTarget
  rw [show targetPoint (P598.alone σ) 0 n = targetPoint (P598.alone σ') 0 n' from funext h]

theorem local_moved (ha : a ≠ 0) {σ σ' : K13.Slice} {n k : ℕ} (h : ∀ i, affineSphere z a (targetPoint (K13.alone σ') 0 n i) = targetPoint (K13.alone σ) 0 k i) (i : ℕ) :
    (localTarget σ' n V i).map (affineSphere z a) = localTarget σ k (seen z a V) i := by
  have h' : ∀ i, targetPoint (P598.alone σ) 0 k i = affineSphere z a (targetPoint (P598.alone σ') 0 n i) := fun i => (h i).symm
  unfold P598.localTarget
  simp only [h', P1990.aff_mem ha]
  split_ifs <;> rfl

theorem frontier_back (ha : a ≠ 0) {D : Window} {v : ℂ} (h : v ∈ frontier (points (bk z a D))) : P1897.af z a v ∈ frontier (points D) := by
  let φ : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft z)
  have e : points (bk z a D) = φ ⁻¹' points D := rfl
  rw [e, ← φ.preimage_frontier] at h
  exact h

/-- The points of w and r' which are to agree: both are seen in r. -/
theorem same_of (ha : a ≠ 0) {x y v : Sph} (h : affineSphere z a x = v) (h' : affineSphere z a y = v) : x = y := P1990.aff_injective ha (h.trans h'.symm)

theorem alike_of (ha : a ≠ 0) (hV : Inside V O) (hW : Inside W V) {S : Finset ℂ} {ρ : ℝ} (h : Known (r.1.1,r.2)) (h' : Second z a (r'.1.1,r'.2))
    (hr : ∀ n, Met r.2.1 n → ∀ k, K13.target r.2.1 n k ∈ S04.boundaryCircle) (o : Own r'.2.1.1.1)
    (hS : ∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) (F : MovedFields t z a U S ρ (P1622.fieldsAt r,P1622.fieldsAt r')) (E : MovedEnds z a V O m r.2 r'.2)
    (M : Moved t z a r w) (T : P1552.Tour w A)
    (hb : ∀ k, Met r.2.1 k → (closure (callerRegion (K13.alone r.2.1) 0 k) ∩ onSphere (seen z a W)).Nonempty →
      ¬closure (callerRegion (K13.alone r.2.1) 0 k) ⊆ onSphere (seen z a V) → k < m)
    (hg : ∀ x, (P1993.cell w.2 A x ∩ onSphere W).Nonempty → ¬P1993.cell w.2 A x ⊆ onSphere V → (A x).goal < m) : Alike U V W w A r' := by
  have ov := base_over h'.known o E M T
  have hVO : onSphere (seen z a V) ⊆ onSphere (seen z a O) := image_mono (subset_closure.trans (P1990.inside_seen ha hV).2)
  have hWV : onSphere (seen z a W) ⊆ onSphere (seen z a V) := image_mono (subset_closure.trans (P1990.inside_seen ha hW).2)
  have met : ∀ {n}, Visited A n → Met w.2.1 n := by rintro n ⟨x,rfl⟩; exact P1991.tour_met T.1 x
  -- regions
  have cl : ∀ {n k}, callerRegion (K13.alone w.2.1) 0 n = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 k →
      P1993.region w.2 n = affineSphere z a ⁻¹' closure (callerRegion (K13.alone r.2.1) 0 k) := fun e => by unfold P1993.region; rw [e, closure_aff ha]
  have sub : ∀ {R : Set Sph} {Y : Window}, affineSphere z a ⁻¹' R ⊆ onSphere Y → R ⊆ onSphere (seen z a Y) := fun {R Y} hh v hv => by
    obtain ⟨u,rfl⟩ := P1990.aff_surjective (z := z) ha v
    exact (P1990.aff_mem ha Y u).2 (hh hv)
  have near : ∀ {n k}, callerRegion (K13.alone w.2.1) 0 n = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 k → (P1993.region w.2 n ∩ onSphere W).Nonempty →
      (closure (callerRegion (K13.alone r.2.1) 0 k) ∩ onSphere (seen z a W)).Nonempty := fun {n k} e ⟨u,h1,h2⟩ => by
    rw [cl e] at h1; exact ⟨_,h1,(P1990.aff_mem ha W u).2 h2⟩
  have low : ∀ {n k}, Met r.2.1 k → callerRegion (K13.alone w.2.1) 0 n = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 k →
      (P1993.region w.2 n ∩ onSphere W).Nonempty → ¬P1993.region w.2 n ⊆ onSphere V → k < m := fun {n k} hk e h1 h2 => hb k hk (near e h1) fun h3 => h2 fun u hu => by
    rw [cl e] at hu; exact (P1990.aff_mem ha V u).1 (h3 hu)
  have int : ∀ {n k}, Met r.2.1 k → callerRegion (K13.alone w.2.1) 0 n = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 k →
      P1993.region w.2 n ⊆ onSphere V → InternalCaller (caller r.2.1 k) (points (seen z a O)) := fun {n k} hk e h1 => by
    rw [cl e] at h1; exact internal_of (h.shown.charts k hk) ((sub h1).trans hVO)
  refine ⟨ov.1,ov.2,same_of ha E.spot M.spot,real_eq h h'.known hS F M,fun n hv h1 => ?_,fun n hv h1 i => ?_,fun n hv h1 i => ?_,fun x h1 h2 i hi => ?_⟩
  · obtain ⟨hn',-,k,hk,p1,p2,-,e⟩ := mate ha h h' o E M T (met hv)
    refine same_of ha ?_ (M.ends k n hk p1).1
    by_cases hin : P1993.region w.2 n ⊆ onSphere V
    · exact (E.inner k n hk p2 (int hk e hin)).1
    · exact (E.first k (low hk e h1 hin) n hk p2).1
  · obtain ⟨hn',ec,k,hk,p1,p2,e4,e⟩ := mate ha h h' o E M T (met hv)
    have mw := local_moved (V := V) ha (M.ends k n hk p1).2
    by_cases hin : InternalCaller (caller r.2.1 k) (points (seen z a O))
    · exact local_same (fun i => same_of ha ((E.inner k n hk p2 hin).2 i) ((M.ends k n hk p1).2 i)) i
    · by_cases hf : ((frontier (points (caller r.2.1 k).node.domain) ∪ stageTrace (caller r.2.1 k) 0 ∪ stageTrace (caller r.2.1 k) 1) ∩ points (seen z a V)).Nonempty
      · have hc : CrossingCaller (caller r.2.1 k) (points (seen z a V)) (points (seen z a O)) := by
          refine ⟨hf,?_,hin⟩
          obtain ⟨u,h3,h4⟩ := near e h1
          obtain ⟨u',h5,h6⟩ := mem_closure_iff.1 h3 _ (P1990.open_onSphere _) h4
          obtain ⟨v,h7,rfl⟩ := hWV h5
          exact ⟨v,(P1864.mem_region (h.shown.charts k hk)).1 h6,h7⟩
        exact Option.map_injective (P1990.aff_injective ha) (((E.crossing k n hk p2 hc).2 i).trans (mw i).symm)
      · have h0 : ∀ v ∈ frontier (points (caller r.2.1 k).node.domain), v ∉ points (seen z a V) := fun v h3 h4 => hf ⟨v,.inl (.inl h3),h4⟩
        rw [local_none (σ := r'.2.1) (fun j hj => ?_), local_none (σ := w.2.1) (fun j hj => ?_)]
        · obtain ⟨v,hv,ev⟩ := (P1990.aff_mem ha V _).2 hj
          rw [show affineSphere z a (targetPoint (K13.alone w.2.1) 0 n j) = _ from (M.ends k n hk p1).2 j] at ev
          exact h0 v (P223.rim_point (P1864.fits_of (h.shown.charts k hk)) (hr k hk j) ev.symm) hv
        · obtain ⟨v,hv,ev⟩ := hj
          have f := P223.rim_point (P1864.fits_of (h'.known.shown.charts n hn')) (h'.ends n hn' j) ev.symm
          rw [e4] at f
          refine h0 _ (frontier_back ha f) ?_
          obtain ⟨u,hu,eu⟩ := (P1990.aff_mem (z := z) ha V (pt v)).2 ⟨v,hv,rfl⟩
          have : u = P1897.af z a v := OnePoint.coe_injective eu
          exact this ▸ hu
  · obtain ⟨hn',-,k,hk,p1,p2,-,e⟩ := mate ha h h' o E M T (met hv)
    exact same_of ha ((E.inner k n hk p2 (int hk e h1)).2 i) ((M.ends k n hk p1).2 i)
  · obtain ⟨hn',-,k,hk,p1,p2,-,e⟩ := mate ha h h' o E M T (met ⟨x,rfl⟩)
    have hs : P1993.cell w.2 A x ⊆ P1993.region w.2 (A x).caller := closure_minimal (by rintro _ ⟨v,-,rfl⟩; exact embed_closed _ v) isClosed_closure
    have hk' : k < m := low hk e (h1.mono (inter_subset_inter_left _ hs)) fun h3 => h2 (hs.trans h3)
    exact same_of ha ((E.first k hk' _ hk p2).2 i (hi.trans_lt (hg x h1 h2))) ((M.ends k _ hk p1).2 i)

end CriticalFK.P2056
#print axioms CriticalFK.P2056.alike_of
