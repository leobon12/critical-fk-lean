import CriticalFK.P2058Order
import CriticalFK.P1991Contacts
import CriticalFK.P2056Mate
import CriticalFK.P1855Geo

/-! P2163, part 1: **`Partners`** from `Ways`, `Held`, `Alike` (`partners`): induction over the addresses, two explorations in ONE frame. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2163
open CriticalFK.I01
open K13 (Data Visit)
open P1552 P1553 P1993
open P1991 (HasArc rimSet Contacts Down Passes passes_iff)
open P2058 (Held Route Corr Partners caller_eq)

/-- Everything which is used. -/
structure Uses (U V W P : Window) (w : Full) (A : Visits) (w' : Full) (A' : Visits) : Prop where
  good : Good w A
  good' : Good w' A'
  alike : Alike U V W w A w'
  ways : Ways P w A w' A'
  held : Held w A
  contacts : Contacts w' A'
  charts : ∀ n, K13.Met w.2.1 n → S11.ValidQuantumChart K13.depth (K13.alone w.2.1).1 0 n
  charts' : ∀ n, K13.Met w'.2.1 n → S11.ValidQuantumChart K13.depth (K13.alone w'.2.1).1 0 n
  hPW : onSphere P ⊆ onSphere W

/-- The rim is what the closed region has more than the region. -/
theorem rim_eq {D : Data} {n : ℕ} (h : S11.ValidQuantumChart K13.depth (K13.alone D.1).1 0 n) :
    rimSet D n = closure (S11.callerRegion (K13.alone D.1) 0 n) \ S11.callerRegion (K13.alone D.1) 0 n := by
  have hi : InjOn (K13.quantum D.1 n).embed (Metric.closedBall 0 1) := by
    have := h.2.1
    rwa [P112.closureD] at this
  have hc : Continuous (K13.quantum D.1 n).embed := (K13.quantum D.1 n).continuous_embed
  have e : S11.callerRegion (K13.alone D.1) 0 n = (K13.quantum D.1 n).embed '' Metric.ball 0 1 := rfl
  have e2 : closure ((K13.quantum D.1 n).embed '' Metric.ball 0 1) = (K13.quantum D.1 n).embed '' Metric.closedBall 0 1 := by
    refine (closure_minimal (image_mono Metric.ball_subset_closedBall) ((isCompact_closedBall _ _).image hc).isClosed).antisymm ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image hc
  rw [e, e2]
  unfold rimSet
  ext p
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨v,P1863.circle_closed hv,rfl⟩,?_⟩
    rintro ⟨y,hy,h'⟩
    obtain rfl := hi (Metric.ball_subset_closedBall hy) (P1863.circle_closed hv) h'
    have h1 : ‖y‖ = 1 := hv
    have h2 := mem_ball_zero_iff.1 hy
    linarith
  · rintro ⟨⟨v,hv,rfl⟩,hn⟩
    refine ⟨v,?_,rfl⟩
    have h1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
    exact h1.antisymm (not_lt.1 fun h2 => hn ⟨v,mem_ball_zero_iff.2 h2,rfl⟩)

/-- Two lists with one ordered list in V: least targets in a set C inside V are the same point. -/
theorem least_same {x y : ℕ → Sph} {B C : Set Sph} (hC : C ⊆ B) (h : ∀ k v, P2006.Entry y B k v ↔ P2006.Entry x B k v) {g g' : ℕ}
    (h1 : x g ∈ C) (h2 : ∀ l, x l ∈ C → g ≤ l) (h1' : y g' ∈ C) (h2' : ∀ l, y l ∈ C → g' ≤ l) : y g' = x g := by
  obtain ⟨m',a1,a2,a3⟩ := (h _ _).2 ⟨g,hC h1,rfl,rfl⟩
  obtain ⟨m,b1,b2,b3⟩ := (h _ _).1 ⟨g',hC h1',rfl,rfl⟩
  have k1 : g' ≤ m' := h2' m' (a3 ▸ h1)
  have k2 : g ≤ m := h2 m (b3 ▸ h1')
  have c1 := Nat.count_monotone (fun l => y l ∈ B) k1
  have c2 := Nat.count_monotone (fun l => x l ∈ B) k2
  rw [a2] at c1
  rw [b2] at c2
  have e := P2006.entry_one (hC h1') a1 rfl (a2.trans (le_antisymm c2 c1))
  rw [e]; exact a3

/-- The two bits of a child. -/
theorem bits {w : Full} {V : Visits} (hT : Tour w V) (hB : Births w V) {a : S12.Address} {i : ℕ} {t : ℝ≥0} {σ : S07.Side} (h : (V a).Cut w.2.1 i (t,σ)) :
    ((V (K13.kid a i)).positive,(V (K13.kid a i)).up) = if 0 < jump w.2 (V a).caller (V a).goal σ t then (true,S07.toBool σ) else (false,false) := by
  obtain ⟨p,hp,hs⟩ := (hT.2 (K13.kid a i)).1
  have := hB.sign a i t σ h
  have hp' : P598.nodeAt w.1.1 (P598.kid a i) = some p := hp
  rw [hp'] at this
  exact hs.sign.symm.trans (Option.some.inj this)

section Main
variable {U V W P : Window} {w w' : Full} {A A' : Visits} (H : Uses U V W P w A w' A')
include H

theorem Uses.met (n : ℕ) : K13.Met w'.2.1 n ↔ K13.Met w.2.1 n :=
  P1853.met_over (r := (w'.1.1,w'.2)) (r' := (w.1.1,w.2)) ⟨H.alike.signed,H.alike.root⟩ n

theorem Uses.regions {n : ℕ} (h : K13.Met w.2.1 n) : S11.callerRegion (K13.alone w'.2.1) 0 n = S11.callerRegion (K13.alone w.2.1) 0 n := by
  have f := P1864.fits_of (H.charts n h)
  have f' := P1864.fits_of (H.charts' n ((H.met n).2 h))
  rw [caller_eq H.alike] at f'
  exact P2056.region_fits f' f

theorem Uses.rims {n : ℕ} (h : K13.Met w.2.1 n) : rimSet w'.2 n = rimSet w.2 n := by
  rw [rim_eq (H.charts n h), rim_eq (H.charts' n ((H.met n).2 h)), H.regions h]

theorem Uses.names {R : Set Sph} {p : Bool} {n m : ℕ} (h : K13.Names w.2.1 R p n) (h' : K13.Names w'.2.1 R p m) : m = n := by
  have key : ∀ l, (K13.Met w'.2.1 l ∧ ((K13.caller w'.2.1 l).kind = 0 ↔ p = true) ∧ S11.callerRegion (K13.alone w'.2.1) 0 l = R) ↔
      (K13.Met w.2.1 l ∧ ((K13.caller w.2.1 l).kind = 0 ↔ p = true) ∧ S11.callerRegion (K13.alone w.2.1) 0 l = R) := by
    intro l
    rw [H.met l, caller_eq H.alike l]
    refine and_congr_right fun hl => ?_
    rw [H.regions hl]
  rcases lt_trichotomy m n with hl | hl | hl
  · exact absurd ((key m).1 h'.1) (h.2 m hl)
  · exact hl
  · exact absurd ((key n).2 h.1) (h'.2 n hl)

/-- **Two fresh visits of one caller are partners.** -/
theorem Uses.fresh {b b' : S12.Address} (hP : (cell w.2 A b ∩ onSphere P).Nonempty) {n : ℕ} {p u u' : Bool} {x x' : Sph} (e : (A b).Enters w.2.1 n p u x)
    (e' : (A' b').Enters w'.2.1 n p u' x') (hu : (A' b').up = (A b).up) : Corr w A b w' A' b' := by
  have c := e.caller
  have c' : (A' b').caller = (A b).caller := e'.caller.trans c.symm
  have hv : Visited A (A b).caller := ⟨b,rfl⟩
  have hcell : cell w.2 A b = region w.2 (A b).caller := by
    unfold cell; rw [e.part]; rfl
  have ha : aim w'.2 (A b).caller 0 = aim w.2 (A b).caller 0 := by
    by_cases hV : cell w.2 A b ⊆ onSphere V
    · exact H.alike.all _ hv (hcell ▸ hV) 0
    · exact H.alike.goals b (hP.mono (inter_subset_inter_right _ H.hPW)) hV 0 zero_le
  obtain ⟨θ,hθ⟩ := H.ways _ hv ⟨b',c'⟩ (hcell ▸ hP) 0 0 ha.symm
  refine ⟨c',?_,e'.positive.trans e.positive.symm,hu,θ,?_,?_⟩
  · rw [e.goal, e'.goal]; exact ha
  · rw [e.goal, e'.goal]; exact hθ
  · rw [e.start, e'.start, P1991.iso_zero]

/-- **The partner of a child.** -/
theorem Uses.kid {b b' : S12.Address} (C : Corr w A b w' A' b') (i : ℕ) (hP : (cell w.2 A (K13.kid b i) ∩ onSphere P).Nonempty) :
    ∃ i', Corr w A (K13.kid b i) w' A' (K13.kid b' i') := by
  obtain ⟨⟨u,σ⟩,hcut,hch⟩ := H.good.tour.1.children b i
  obtain ⟨θ,hθ,hst⟩ := C.route
  have hc := C.caller
  have ht0 : 0 < u := hcut.1.1.1
  have htl : (u : ℝ≥0∞) < life w.2 (A b).caller (A b).goal := hcut.1.1.2.1
  have htj : jump w.2 (A b).caller (A b).goal σ u ≠ 0 := hcut.1.1.2.2
  obtain ⟨tr,js⟩ := (hθ u).2 htl
  obtain ⟨jp,jn,hpc⟩ := js σ
  have ht0' : 0 < θ u := by rw [← P1991.iso_zero θ]; exact θ.strictMono ht0
  have htl' := (hθ u).1.1 htl
  have htj' : jump w'.2 (A b).caller (A' b').goal σ (θ u) ≠ 0 := by
    rcases lt_or_gt_of_ne htj with h | h
    · exact (jn.1 h).ne
    · exact (jp.1 h).ne'
  have htl2 : ((θ u : ℝ≥0) : ℝ≥0∞) < life w'.2 (A' b').caller (A' b').goal := by rw [hc]; exact htl'
  have htj2 : jump w'.2 (A' b').caller (A' b').goal σ (θ u) ≠ 0 := by rw [hc]; exact htj'
  obtain ⟨i',hcut'⟩ := H.good'.births.all b' (θ u) σ ⟨⟨ht0',htl2,htj2⟩,by rw [hst]; exact θ.strictMono hcut.1.2⟩
  obtain ⟨j',hj',hch'⟩ := H.good'.tour.1.children b' i'
  obtain rfl := K13.cut_unique hcut' hj'
  have hs := bits H.good.tour H.good.births hcut
  have hs' := bits H.good'.tour H.good'.births hcut'
  have hbits : ((A' (K13.kid b' i')).positive,(A' (K13.kid b' i')).up) = ((A (K13.kid b i)).positive,(A (K13.kid b i)).up) := by
    rw [hs, hs', hc]; simp only [jp]
  have hup := congrArg Prod.snd hbits
  have hpo := congrArg Prod.fst hbits
  dsimp only at hup hpo
  have hv : Visited A (A b).caller := ⟨b,rfl⟩
  have hv' : Visited A' (A b).caller := ⟨b',hc⟩
  have hm := P1991.tour_met H.good.tour.1 b
  -- the cell of the child is the closed piece
  have hcell : cell w.2 A (K13.kid b i) = closure (piece w.2 (A b).caller (A b).goal σ u) :=
    (H.good.tour.2 (K13.kid b i)).2.1.symm.trans (H.good.births.core b i u σ hcut)
  have hsub : cell w.2 A (K13.kid b i) ⊆ cell w.2 A b := by
    have := P1855.core_kid w.1.1 b i
    rwa [(H.good.tour.2 (K13.kid b i)).2.1, (H.good.tour.2 b).2.1] at this
  have hRP : (region w.2 (A b).caller ∩ onSphere P).Nonempty := hP.mono (inter_subset_inter_left _ (hsub.trans (H.held.inside b)))
  obtain ⟨c,hcc,hch⟩ := hch
  obtain ⟨c',hcc',hch'⟩ := hch'
  have e := P1991.piece_eq hcc
  have e' := P1991.piece_eq hcc'
  dsimp only at hch hch'
  rw [← e] at hch
  rw [← e', hc, ← hpc] at hch'
  change if 0 < jump w.2 (A b).caller (A b).goal σ u then _ else _ at hch
  change if 0 < jump w'.2 (A' b').caller (A' b').goal σ (θ u) then _ else _ at hch'
  rw [hc] at hch'
  simp only [← jp] at hch'
  refine ⟨i',?_⟩
  by_cases hpos : 0 < jump w.2 (A b).caller (A b).goal σ u
  · rw [ite_eq_left hpos] at hch hch'
    obtain ⟨m,h1,h2⟩ := hch
    obtain ⟨m',h1',h2'⟩ := hch'
    obtain rfl := H.names h1 h1'
    exact H.fresh hP h2 h2' hup
  · rw [ite_eq_right hpos] at hch hch'
    have hneg : jump w.2 (A b).caller (A b).goal σ u < 0 := lt_of_le_of_ne (not_lt.1 hpos) htj
    have D' : Down w'.2 (A b).caller (A' b').goal σ (θ u) := ⟨ht0',htl',jn.1 hneg⟩
    have hstay : ∀ l, (A' b').Stays w'.2.1 (θ u,σ) l ↔ aim w'.2 (A b).caller l ∈ cell w.2 A (K13.kid b i) := fun l => by
      rw [passes_iff, hc, H.contacts.stays _ hv' _ _ _ D', ← hpc, hcell]
    have hsome : (∃ l, (A' b').Stays w'.2.1 (θ u,σ) l) ↔ (A (K13.kid b i)).fresh = false := by
      rw [H.held.arc b i u σ hcut hneg, ← H.rims hm, hcell, hpc, ← H.contacts.some _ hv' _ _ _ D']
      simp only [passes_iff, hc]
    rw [hsome] at hch'
    by_cases hf : (A (K13.kid b i)).fresh = false
    · rw [ite_eq_left hf] at hch'
      have hst : ∃ l, (A b).Stays w.2.1 (u,σ) l := by
        by_contra hn
        rw [ite_eq_right hn] at hch
        obtain ⟨m,-,h2⟩ := hch
        rw [h2.fresh] at hf; cases hf
      rw [ite_eq_left hst] at hch
      have ec : (A (K13.kid b i)).caller = (A b).caller := by rw [hch]
      have es : (A (K13.kid b i)).start = u := by rw [hch]
      obtain ⟨l1,l2⟩ := H.held.least b i u σ hcut hf
      obtain ⟨k1,k2⟩ := H.held.keep b i u σ hcut hf
      set g := (A (K13.kid b i)).goal with hg
      set g' := sInf {l | (A' b').Stays w'.2.1 (θ u,σ) l} with hg'
      have ec' : (A' (K13.kid b' i')).caller = (A b).caller := by rw [hch']
      have es' : (A' (K13.kid b' i')).start = θ u := by rw [hch']
      have eg' : (A' (K13.kid b' i')).goal = g' := by rw [hch']
      have hmem : (A' b').Stays w'.2.1 (θ u,σ) g' := Nat.sInf_mem (hsome.2 hf)
      have m1 := (hstay g').1 hmem
      have m2 : ∀ l, aim w'.2 (A b).caller l ∈ cell w.2 A (K13.kid b i) → g' ≤ l := fun l hl => Nat.sInf_le ((hstay l).2 hl)
      -- the two goals are one point
      have ha : aim w'.2 (A b).caller g' = aim w.2 (A b).caller g := by
        by_cases hV : cell w.2 A (K13.kid b i) ⊆ onSphere V
        · have hlist := H.alike.list _ hv (hRP.mono (inter_subset_inter_right _ H.hPW))
          refine least_same (x := aim w.2 (A b).caller) (y := aim w'.2 (A b).caller) hV (fun k v => ?_) l1 l2 m1 m2
          have q1 := P2006.localTarget_iff w'.2 (A b).caller V k v
          rw [hlist k] at q1
          exact q1.symm.trans (P2006.localTarget_iff w.2 _ V k v)
        · have hgo := H.alike.goals (K13.kid b i) (hP.mono (inter_subset_inter_right _ H.hPW)) hV
          rw [ec, ← hg] at hgo
          have h1 : g' ≤ g := m2 g (by rw [hgo g le_rfl]; exact l1)
          have h2 : g ≤ g' := l2 g' (by rw [← hgo g' h1]; exact m1)
          rw [le_antisymm h1 h2]; exact hgo g le_rfl
      obtain ⟨θ',hθ'⟩ := H.ways _ hv hv' hRP g g' ha.symm
      obtain ⟨n1,n2⟩ := H.contacts.keep _ hv' _ _ _ D' g' (by have := (passes_iff _ _ _ _).1 hmem; rwa [hc] at this)
      have htime : θ' u = θ u := by
        refine H.contacts.simple _ hv' g' ((hθ' u).1.1 k1) n1 ?_
        rw [← ((hθ' u).2 k1).1, k2, n2, tr]
      refine ⟨ec'.trans ec.symm,?_,hpo,hup,θ',?_,?_⟩
      · rw [ec, eg']; exact ha
      · rw [ec, eg']; exact hθ'
      · rw [es, es']; exact htime.symm
    · rw [ite_eq_right hf] at hch'
      have hst : ¬∃ l, (A b).Stays w.2.1 (u,σ) l := fun hst => by
        rw [ite_eq_left hst] at hch
        exact hf (by rw [hch])
      rw [ite_eq_right hst] at hch
      obtain ⟨m,h1,h2⟩ := hch
      obtain ⟨m',h1',h2'⟩ := hch'
      obtain rfl := H.names h1 h1'
      exact H.fresh hP h2 h2' hup

/-- **Every address of w near P has a partner.** -/
theorem partners : Partners P w A w' A' := by
  have hr : ∀ b, K13.rootCaller w'.2.1 b = K13.rootCaller w.2.1 b :=
    P1853.root_over (r := (w'.1.1,w'.2)) (r' := (w.1.1,w.2)) ⟨H.alike.signed,H.alike.root⟩
  refine K13.address_cases _ (fun hP => ⟨[],?_⟩) (fun hP => ⟨[0],?_⟩) fun b i ih hP => ?_
  · have e := H.good.tour.1.blue
    have e' := H.good'.tour.1.blue
    rw [hr, caller_eq H.alike] at e'
    exact H.fresh hP e e' (e'.up.trans e.up.symm)
  · have e := H.good.tour.1.red
    have e' := H.good'.tour.1.red
    rw [hr, hr, caller_eq H.alike] at e'
    exact H.fresh hP e e' (e'.up.trans e.up.symm)
  · have hsub : cell w.2 A (K13.kid b i) ⊆ cell w.2 A b := by
      have := P1855.core_kid w.1.1 b i
      rwa [(H.good.tour.2 (K13.kid b i)).2.1, (H.good.tour.2 b).2.1] at this
    obtain ⟨b',C⟩ := ih (hP.mono (inter_subset_inter_left _ hsub))
    obtain ⟨i',C'⟩ := H.kid C i hP
    exact ⟨_,C'⟩

end Main
end CriticalFK.P2163
#print axioms CriticalFK.P2163.partners
