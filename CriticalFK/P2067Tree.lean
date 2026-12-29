import CriticalFK.P2067Rim
import CriticalFK.P2067Transfer
import CriticalFK.P2036Trunk

/-! P2067: what the tree and the exploration give for the transfer: births of a caller are apart (`tree_fine`); the ring of a positive child begins where the trunk of its parent is at the birth (`enters_kid`), and this point is read from
the trunks (`track_only`). So partners have matching rings (`rings_match`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996
open P1552 (track life sideIx)

variable {v v' : SurfaceInput} {D D' : K13.Data} {V V' : S12.Address → K13.Visit}

theorem Toured.ready (T : Toured v D V) (F : P2036.TreeFacts v) : P2036.Ready v D V := by
  refine ⟨F,T.tour,T.nice,fun a => ?_⟩
  obtain ⟨p,h1,h2⟩ := (T.nodes a).1
  exact ⟨p,P2036.nodeAt_inr h1,h2⟩

theorem sideIx_inj {k k' : Fin 2} (h : sideIx k = sideIx k') : k = k' := by
  revert h; fin_cases k <;> fin_cases k' <;> simp [sideIx]

/-- **Births are apart.** -/
theorem tree_fine (F : P2036.TreeFacts v) (T : Toured v D V) (hl : ∀ a, ∃ p, nodeAt v a = some p ∧ 0 < lifeOf p ∧ 0 < perimOf p) : TreeFine v := by
  have R := T.ready F
  refine ⟨fun a i i' k k' τ h h' => ?_,fun a i k k' τ τ' h h' => ?_,fun a ε hε => ?_,hl⟩
  · have c := (R.born a i k τ).1 h
    have c' := (R.born a i' k' τ).1 h'
    have e : sideIx k = sideIx k' := by
      have j1 := c.1.1.2.2
      have j2 := c'.1.1.2.2
      dsimp only at j1 j2
      rcases (R.run a).single ((V a).start + τ) with h0 | h0
      · have q1 : sideIx k = .right := by cases hk : sideIx k <;> [exact absurd h0 (hk ▸ j1); rfl]
        have q2 : sideIx k' = .right := by cases hk : sideIx k' <;> [exact absurd h0 (hk ▸ j2); rfl]
        rw [q1,q2]
      · have q1 : sideIx k = .left := by cases hk : sideIx k <;> [rfl; exact absurd h0 (hk ▸ j1)]
        have q2 : sideIx k' = .left := by cases hk : sideIx k' <;> [rfl; exact absurd h0 (hk ▸ j2)]
        rw [q1,q2]
    rw [← e] at c'
    have := c.2.1.symm.trans c'.2.1
    exact_mod_cast this
  · have := K13.cut_unique ((R.born a i k τ).1 h) ((R.born a i k' τ').1 h')
    exact add_left_cancel (congrArg Prod.fst this)
  · -- a child larger than ε is a large jump
    have hfin := P1153.finite_big (P1153.path (P2036.nd v a)) (P1153.life (P2036.nd v a)).toNNReal hε
    have ek : ∀ i, kid a i = P873.child a i := P1860.kid_child a
    choose τ h1 h2 using F.kid a
    have inj : Function.Injective τ := fun i j e => by
      have : P594.perimOf (v.1 (P873.child a i)) = P594.perimOf (v.1 (P873.child a j)) := by rw [h2, h2, e]
      exact (strictAnti_nat_of_succ_lt (f := fun k => P594.perimOf (v.1 (P873.child a k))) (F.anti a)).injective this
    refine (hfin.preimage inj.injOn).subset ?_
    rintro i ⟨c,hc,hlt⟩
    have e2 : nodeAt v (kid a i) = some (P2036.nd v (P873.child a i)) := by rw [ek]; exact R.at_nd _
    cases Option.some.inj (e2.symm.trans hc)
    rw [R.perim_kid, h2] at hlt
    refine ⟨?_,hlt.le⟩
    have := F.last a _ (h1 i)
    rw [← ENNReal.coe_toNNReal (F.top a)] at this
    exact_mod_cast this.le

/-- A fresh visit of the whole disk. -/
structure Whole (D : K13.Data) (W : K13.Visit) (z : Sph) : Prop where
  part : W.part = Metric.ball 0 1
  circle : W.touch ∈ S04.boundaryCircle
  touch : (K13.quantum D.1 W.caller).embed W.touch = z

theorem whole_of {W : K13.Visit} {n : ℕ} {b c : Bool} {z : Sph} (h : W.Enters D.1 n b c z) : Whole D W z := ⟨h.part,h.circle,by rw [h.caller]; exact h.touch⟩

/-- **The ring of a positive child begins at the trunk of its parent.** -/
theorem enters_kid (F : P2036.TreeFacts v) (T : Toured v D V) {b : S12.Address} {n : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt v b n k τ) {c : S12.PrimaryNode}
    (hc : nodeAt v (kid b n) = some c) (hp : c.2.1 = true) : Whole D (V (kid b n)) (track D (V b).caller (V b).goal ((V b).start + τ)) := by
  have R := T.ready F
  have hj := (R.born b n k τ).1 h
  obtain ⟨j,h1,x,-,h2⟩ := T.tour.children b n
  obtain rfl := K13.cut_unique hj h1
  obtain ⟨p,g1,g2⟩ := (T.nodes (kid b n)).1
  cases Option.some.inj (hc.symm.trans g1)
  have hpos : (V (kid b n)).positive = true := (congrArg Prod.fst g2.sign).symm.trans hp
  dsimp only at h2
  split_ifs at h2 with c1 c2
  · obtain ⟨m,-,hE⟩ := h2; exact whole_of hE
  · rw [show V (kid b n) = _ from h2] at hpos; cases hpos
  · obtain ⟨m,-,hE⟩ := h2; rw [show (V (kid b n)).positive = _ from hE.positive] at hpos; cases hpos

/-- The trunk at one time, read from the trunks. -/
theorem track_only (F : P2036.TreeFacts v) (T : Toured v D V) {b : S12.Address} {τ : ℝ≥0} (h0 : 0 < τ) (hτ : Alive v b τ) (p : Sph) :
    (∀ s t, s < τ → τ < t → Alive v b t → p ∈ trunk .marks v b s t) ↔ p = track D (V b).caller (V b).goal ((V b).start + τ) := by
  have R := T.ready F
  have al : ∀ t, Alive v b t → (((V b).start + t : ℝ≥0) : ℝ≥0∞) < life D (V b).caller (V b).goal := fun t ⟨q,h1,h2⟩ => by
    cases Option.some.inj ((R.at_nd b).symm.trans h1)
    exact (R.alive b t).1 h2
  have tr : ∀ s t, s < t → Alive v b t → trunk .marks v b s t = track D (V b).caller (V b).goal '' Icc ((V b).start + s) ((V b).start + t) := fun s t hst ht =>
    R.trunk (fun a => (T.nodes a).2.1) (fun a => (T.nodes a).2.2) b hst (al t ht)
  constructor
  swap
  · rintro rfl s t h1 h2 h3
    rw [tr s t (h1.trans h2) h3]
    exact mem_image_of_mem _ ⟨by gcongr,by gcongr⟩
  intro h
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hopen : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < life D (V b).caller (V b).goal} := isOpen_Iio.preimage ENNReal.continuous_coe
  have hc : ContinuousAt (fun u : ℝ≥0 => track D (V b).caller (V b).goal ((V b).start + u)) τ :=
    ContinuousAt.comp (f := fun u : ℝ≥0 => (V b).start + u) ((P2036.track_cont (R.run b)).continuousAt (hopen.mem_nhds (al τ hτ))) (by fun_prop)
  obtain ⟨q,q1,q2⟩ := hτ
  have hlife : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < lifeOf q} := isOpen_Iio.preimage ENNReal.continuous_coe
  have hN := (Metric.tendsto_nhds.1 hc ε hε).and (hlife.mem_nhds q2)
  obtain ⟨l,r,⟨l1,l2⟩,hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0,h0⟩ ⟨τ + 1,lt_add_one τ⟩).1 hN
  obtain ⟨s,s1,s2⟩ := exists_between l1
  obtain ⟨t,t1,t2⟩ := exists_between l2
  have ht : Alive v b t := ⟨q,q1,(hsub ⟨l1.trans t1,t2⟩).2⟩
  have hp := h s t s2 t1 ht
  rw [tr s t (s2.trans t1) ht] at hp
  obtain ⟨u,⟨u1,u2⟩,rfl⟩ := hp
  obtain ⟨u,rfl⟩ := exists_add_of_le (le_self_add.trans u1)
  exact (hsub ⟨s1.trans_le (le_of_add_le_add_left u1),(le_of_add_le_add_left u2).trans_lt t2⟩).1.le

/-- Two whole visits of one closed disk which begin at the same point. -/
theorem ring_tours (T : Toured v D V) (T' : Toured v' D' V') {z a : ℂ} (ha : a ≠ 0) {d d' : S12.Address} {p p' : Sph} (h : Whole D (V d) p) (h' : Whole D' (V' d') p')
    (hm : ∀ a, K13.Met D.1 (V a).caller) (hm' : ∀ a, K13.Met D'.1 (V' a).caller) (hp : affineSphere z a p' = p) (hC : core .marks v' d' = affineSphere z a ⁻¹' core .marks v d) (hd : turned v' d' = turned v d) :
    ∃ g, RingMatch (fun c => (P1991.move z a ha).symm (ringPath v D V d c)) (ringPath v' D' V' d') g := by
  obtain ⟨s,hs,H⟩ := (T.nice _ (hm d)).disk
  obtain ⟨s',hs',H'⟩ := (T'.nice _ (hm' d')).disk
  have e := (T.nodes d).2.1
  have e' := (T'.nodes d').2.1
  rw [h.part] at e
  rw [h'.part] at e'
  have hR : closure ((K13.quantum D'.1 (V' d').caller).embed '' IGBlueprint.D) = affineSphere z a ⁻¹' closure ((K13.quantum D.1 (V d).caller).embed '' IGBlueprint.D) :=
    e'.symm.trans (hC.trans (congrArg (affineSphere z a ⁻¹' ·) e))
  unfold ringPath
  rw [hd]
  exact rim_match (P231.fits_slot (T.shown.charts _ (hm d))) (P231.fits_slot (T'.shown.charts _ (hm' d'))) ha hR hs hs' H H' h.circle h'.circle ((congrArg (affineSphere z a) h'.touch).trans (hp.trans h.touch.symm)) _

/-- **Partners have matching rings.** -/
theorem rings_match (F : P2036.TreeFacts v) (F' : P2036.TreeFacts v') (T : Toured v D V) (T' : Toured v' D' V') {z a : ℂ} (ha : a ≠ 0) (hi : Function.Injective v.2.1.1.1.2)
    (hroot : affineSphere z a D'.2 = D.2) {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} (P : Partners m (reframe z a v) v' φ θ) (d : S12.Address) (hdm : Encodable.encode d < m)
    (hd : d = [] ∨ ∃ b n k τ c, d = kid b n ∧ Encodable.encode b < m ∧ BornAt (reframe z a v) b n k τ ∧ nodeAt (reframe z a v) d = some c ∧ c.2.1 = true) :
    ∃ g, RingMatch (fun c => (P1991.move z a ha).symm (ringPath v D V d c)) (ringPath v' D' V' (φ d)) g := by
  have R := T.ready F
  have R' := T'.ready F'
  have hC : core .marks v' (φ d) = affineSphere z a ⁻¹' core .marks v d := (P.route d hdm).cell.trans (P1991.core_reframe ha hi d)
  rcases hd with rfl | ⟨b,n,k,τ,c,rfl,hb,h1,h2,h3⟩
  · have e := P.blue
    refine ring_tours T T' ha (whole_of T.tour.blue) (by rw [e]; exact whole_of T'.tour.blue) R.tour.met R'.tour.met hroot hC (by rw [e]; rfl)
  obtain ⟨n',e,hk⟩ := P.kids b n hb hdm
  have h1' := hk k τ h1
  obtain ⟨q,q',g1,g2,g3,-⟩ := (P.route _ hdm).nodes
  cases Option.some.inj (h2.symm.trans g1)
  have ne : ∀ a i, kid a i ≠ [] := fun a i h => by
    have : kid a i = P873.child a i := P1860.kid_child a i
    unfold kid below' at h; split_ifs at h; simp at h
  have ht : turned v' (φ (kid b n)) = turned v (kid b n) := by
    unfold turned
    rw [ite_eq_right (ne b n), ite_eq_right (by rw [e]; exact ne _ _)]
    have lb : ∀ {w : SurfaceInput} {x r}, nodeAt w x = some r → P1867.leftBit w.1 x = !(signOf r).2 := fun {w x r} hr => by
      unfold P1867.leftBit; rw [P2036.nodeAt_inr hr]; rfl
    rw [lb g2, lb (show nodeAt v (kid b n) = some c from h2), g3]
  rw [e] at g2
  have w1 := enters_kid F T (show BornAt v b n k τ from h1) h2 h3
  have w2 := enters_kid F' T' h1' g2 ((congrArg Prod.fst g3).trans h3)
  rw [← e] at w2
  refine ring_tours T T' ha w1 w2 R.tour.met R'.tour.met ?_ hC ht
  have route := P.route b hb
  have h0 : 0 < τ := by obtain ⟨_,_,-,-,-,h,-⟩ := h1; exact h
  have hal : Alive (reframe z a v) b τ := by obtain ⟨p,_,h,-,-,-,h4,-⟩ := h1; exact ⟨p,h,h4⟩
  refine (track_only F T h0 hal _).1 fun s t hs ht' hat => ?_
  have h0' : 0 < θ b τ := by have := (θ b).lt_iff_lt.2 h0; rwa [show θ b 0 = 0 from map_bot (θ b)] at this
  have := (track_only F' T' h0' (alive_same route hal) _).2 rfl (θ b s) (θ b t) ((θ b).lt_iff_lt.2 hs) ((θ b).lt_iff_lt.2 ht') (alive_same route hat)
  rw [route.trunk s t (hs.trans ht') (fun p hp => by obtain ⟨p',q1,q2⟩ := hat; cases Option.some.inj (q1.symm.trans hp); exact q2), P1991.trunk_reframe ha hi] at this
  exact this

end CriticalFK.P2067
