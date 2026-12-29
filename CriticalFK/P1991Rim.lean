import CriticalFK.P1991Mate

/-! P1991: **the labels of two partners** (`spots_same`, `offsets_same`, `labels_same`): the same ones are on the rim, and they have the same order. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open K13 (Data Visit)
open P1552 (Full Visits Tour Visited life track side jump piece Births sideIx)
open P1553 (aim height rimSpot)
open P1998 (Partner MovedEnds)
open S04 (lengthTurn boundaryCircle autMap CircleLength)

variable {z a : ℂ} {VV O : Window} {n : ℕ} {w w' : Full} {V V' : Visits} {b b' : S12.Address} {Θ : ℝ≥0 ≃o ℝ≥0}

/-- A partner whose source and first n targets are the same points. -/
structure Shared (z a : ℂ) (n : ℕ) (w : Full) (V : Visits) (w' : Full) (V' : Visits) (b b' : S12.Address) (Θ : ℝ≥0 ≃o ℝ≥0) : Prop where
  mate : Mate z a w V w' V' b b' Θ
  goal : (V b).goal < n
  source : P701.affineSphere z a (S11.sourcePoint (K13.alone w'.2.1) 0 (V' b').caller) = S11.sourcePoint (K13.alone w.2.1) 0 (V b).caller
  aims : ∀ i < n, P701.affineSphere z a (aim w'.2 (V' b').caller i) = aim w.2 (V b).caller i
  chart : ∃ A : S04.DiskAut, ∀ v ∈ Metric.closedBall (0 : ℂ) 1,
    P701.affineSphere z a ((K13.quantum w'.2.1 (V' b').caller).embed v) = (K13.quantum w.2.1 (V b).caller).embed (autMap A v)

theorem shared_of (F : Fine w V) (E : MovedEnds z a VV O n w.2 w'.2) (T : TwinCallers z a w V w' V') (M : Mate z a w V w' V' b b' Θ)
    (hm : (V b).caller < n) (hg : (V b).goal < n) : Shared z a n w V w' V' b b' Θ := by
  obtain ⟨s1,s2⟩ := E.first _ hm (V' b').caller (F.met ⟨b,rfl⟩) M.partner
  exact ⟨M,hg,s1,s2,(T _ _ ⟨b,rfl⟩ ⟨b',rfl⟩ M.kind M.region).1⟩

theorem Fine.inj (F : Fine w V) {n : ℕ} (hn : K13.Met w.2.1 n) : InjOn (K13.quantum w.2.1 n).embed (Metric.closedBall 0 1) := by
  have := (F.shown.charts n hn).2.1
  have e : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  rwa [e] at this

/-- Corresponding points of the rim correspond under the automorphism. -/
theorem point_of (F : Fine w V) {m m' : ℕ} (hm : K13.Met w.2.1 m) {A : S04.DiskAut}
    (hA : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, P701.affineSphere z a ((K13.quantum w'.2.1 m').embed v) = (K13.quantum w.2.1 m).embed (autMap A v))
    {x x' : ℂ} (hx : x ∈ boundaryCircle) (hx' : x' ∈ boundaryCircle)
    (h : P701.affineSphere z a ((K13.quantum w'.2.1 m').embed x') = (K13.quantum w.2.1 m).embed x) : autMap A x' = x := by
  rw [hA x' (P1863.circle_closed hx')] at h
  exact F.inj hm (P1863.circle_closed (P88.autMap_circle A hx')) (P1863.circle_closed hx) h

/-- **The same targets are on the rim.** -/
theorem spots_same (ha : a ≠ 0) (F : Fine w V) (F' : Fine w' V') (S : Shared z a n w V w' V' b b' Θ) {u : ℝ≥0}
    (hu : (u : ℝ≥0∞) < life w.2 (V b).caller (V b).goal) {i : ℕ} (hi : i < n) :
    rimSpot w'.2 (V' b').caller (V' b').goal (Θ u) i = none ↔ rimSpot w.2 (V b).caller (V b).goal u i = none := by
  have M := S.mate
  have hv : Visited V (V b).caller := ⟨b,rfl⟩
  have hv' : Visited V' (V' b').caller := ⟨b',rfl⟩
  rw [F.contacts.gone _ hv _ u hu, F'.contacts.gone _ hv' _ _ ((M.route.life u).2 hu)]
  -- one time
  have key : ∀ t ≤ u, ∀ σ, (Down w'.2 (V' b').caller (V' b').goal σ (Θ t) ∧ Passes w'.2 (V' b').caller (V' b').goal σ (Θ t) i) ↔
      (Down w.2 (V b).caller (V b).goal σ t ∧ Passes w.2 (V b).caller (V b).goal σ t i) := by
    intro t ht σ
    have hl : (t : ℝ≥0∞) < life w.2 (V b).caller (V b).goal := lt_of_le_of_lt (by exact_mod_cast ht) hu
    have h0 : 0 < Θ t ↔ 0 < t := by conv_lhs => rw [← iso_zero Θ, Θ.lt_iff_lt]
    have hd : Down w'.2 (V' b').caller (V' b').goal σ (Θ t) ↔ Down w.2 (V b).caller (V b).goal σ t := by
      unfold Down
      rw [h0]
      refine and_congr_right fun h => ?_
      rw [M.route.life t, (M.route.jump t σ h hl).2]
    rw [hd]
    refine and_congr_right fun D => ?_
    rw [F.contacts.stays _ hv _ _ _ D, F'.contacts.stays _ hv' _ _ _ (hd.2 D), M.route.piece t σ D.1 hl D.2.2.ne, closure_move ha, mem_preimage, S.aims i hi]
  constructor
  · rintro ⟨t,ht,σ,h⟩
    have e : Θ (Θ.symm t) = t := Θ.apply_symm_apply t
    have ht' : Θ.symm t ≤ u := by rw [← Θ.le_iff_le, e]; exact ht
    exact ⟨Θ.symm t,ht',σ,(key _ ht' σ).1 (by rw [e]; exact h)⟩
  · rintro ⟨t,ht,σ,h⟩
    exact ⟨Θ t,Θ.monotone ht,σ,(key t ht σ).2 h⟩

/-- Positive sides: the running minimum is positive. -/
theorem inf_pos (F : Fine w V) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life w.2 (V b).caller (V b).goal) :
    0 < sInf (side w.2 (V b).caller (V b).goal .right '' Iic u) := by
  have hv : Visited V (V b).caller := ⟨b,rfl⟩
  have h := F.finish.below _ hv (V b).goal .right (V b).goal u hu fun x hx => ?_
  · exact lt_of_le_of_lt (P1553.height_nonneg _ _ _ _ _) h
  · obtain ⟨s,hs,H⟩ := (F.nice _ (F.met hv)).disk
    have e : height w.2 (V b).caller (V b).goal .right (V b).goal = s * lengthTurn (K13.rim w.2.1 (V b).caller) (K13.target w.2.1 (V b).caller (V b).goal)
      (K13.target w.2.1 (V b).caller (V b).goal) := P1860.arc_turn hs H _ _
    rw [e, P1860.turn_self hs H ((F.nice _ (F.met hv)).ends.2.2 _).1, mul_zero]
    exact F.finish.positive _ hv _ _ _ (lt_of_le_of_lt (by exact_mod_cast hx) hu)

/-- **The places have the same order.** -/
theorem offsets_same (F : Fine w V) (F' : Fine w' V') (S : Shared z a n w V w' V' b b' Θ) {u : ℝ≥0}
    (hu : (u : ℝ≥0∞) < life w.2 (V b).caller (V b).goal) {i k : ℕ} (hi : i < n) (hk : k < n) {x y x' y' : ℝ}
    (h1 : rimSpot w.2 (V b).caller (V b).goal u i = some x) (h2 : rimSpot w.2 (V b).caller (V b).goal u k = some y)
    (h1' : rimSpot w'.2 (V' b').caller (V' b').goal (Θ u) i = some x') (h2' : rimSpot w'.2 (V' b').caller (V' b').goal (Θ u) k = some y') :
    (0 < x' ↔ 0 < x) ∧ (x' < y' ↔ x < y) := by
  have M := S.mate
  have N := F.nice _ (F.met ⟨b,rfl⟩)
  have N' := F'.nice _ (F'.met ⟨b',rfl⟩)
  obtain ⟨s,hs,H⟩ := N.disk
  obtain ⟨s',hs',H'⟩ := N'.disk
  obtain ⟨A,hA⟩ := S.chart
  have pt : ∀ l < n, autMap A (K13.target w'.2.1 (V' b').caller l) = K13.target w.2.1 (V b).caller l := fun l hl =>
    point_of F (F.met ⟨b,rfl⟩) hA (N.ends.2.2 l).1 (N'.ends.2.2 l).1 (S.aims l hl)
  have ps : autMap A (K13.source w'.2.1 (V' b').caller) = K13.source w.2.1 (V b).caller := point_of F (F.met ⟨b,rfl⟩) hA N.ends.1 N'.ends.1 S.source
  rw [M.goal] at h1' h2'
  have hg := S.goal
  have cg : K13.target w'.2.1 (V' b').caller (V b).goal ∈ boundaryCircle := (N'.ends.2.2 _).1
  have ord : ∀ {p q : ℂ}, p ∈ boundaryCircle → q ∈ boundaryCircle →
      (place w'.2 (V' b').caller (V b).goal p < place w'.2 (V' b').caller (V b).goal q ↔
        place w.2 (V b).caller (V b).goal (autMap A p) < place w.2 (V b).caller (V b).goal (autMap A q)) := fun hp hq => by
    have := turn_order hs H hs' H' A cg hp hq
    unfold place
    rw [pt _ hg] at this
    exact this
  have ci : K13.target w'.2.1 (V' b').caller i ∈ boundaryCircle := (N'.ends.2.2 i).1
  have ck : K13.target w'.2.1 (V' b').caller k ∈ boundaryCircle := (N'.ends.2.2 k).1
  have cs : K13.source w'.2.1 (V' b').caller ∈ boundaryCircle := N'.ends.1
  have o1 := ord ci ck
  have o2 := ord ci cs
  have o3 := ord ck cs
  have o4 := ord cg ci
  have o5 := ord cs ci
  have o6 := ord cs ck
  rw [pt i hi, pt k hk] at o1
  rw [pt i hi, ps] at o2
  rw [pt k hk, ps] at o3
  rw [pt _ hg, pt i hi] at o4
  rw [pt i hi, ps] at o5
  rw [pt k hk, ps] at o6
  have z0 : place w.2 (V b).caller (V b).goal (K13.target w.2.1 (V b).caller (V b).goal) = 0 := P1860.turn_self hs H (N.ends.2.2 _).1
  have z0' : place w'.2 (V' b').caller (V b).goal (K13.target w'.2.1 (V' b').caller (V b).goal) = 0 := P1860.turn_self hs' H' (N'.ends.2.2 _).1
  rw [z0, z0'] at o4
  have l1 : ∀ l, place w.2 (V b).caller (V b).goal (K13.target w.2.1 (V b).caller l) ∈ Ico (0 : ℝ) 1 := fun l => P468.coord_mem hs H (N.ends.2.2 _).1 _
  have l1' : ∀ l, place w'.2 (V' b').caller (V b).goal (K13.target w'.2.1 (V' b').caller l) ∈ Ico (0 : ℝ) 1 := fun l => P468.coord_mem hs' H' cg _
  have hu' := (M.route.life u).2 hu
  have v1 := spot_val N hs H (inf_pos F hu) h1
  have v2 := spot_val N hs H (inf_pos F hu) h2
  have ip := inf_pos F' hu'
  rw [M.goal] at ip
  have v1' := spot_val N' hs' H' ip h1'
  have v2' := spot_val N' hs' H' ip h2'
  have b1 := l1 i; have b2 := l1 k; have b1' := l1' i; have b2' := l1' k
  set p := place w.2 (V b).caller (V b).goal (K13.target w.2.1 (V b).caller i)
  set q := place w.2 (V b).caller (V b).goal (K13.target w.2.1 (V b).caller k)
  set r := place w.2 (V b).caller (V b).goal (K13.source w.2.1 (V b).caller)
  set p' := place w'.2 (V' b').caller (V b).goal (K13.target w'.2.1 (V' b').caller i)
  set q' := place w'.2 (V' b').caller (V b).goal (K13.target w'.2.1 (V' b').caller k)
  set r' := place w'.2 (V' b').caller (V b).goal (K13.source w'.2.1 (V' b').caller)
  -- arithmetic
  have up : ∀ {c e : ℝ}, 0 < c → (0 < c * e ↔ 0 < e) := fun h => mul_pos_iff_of_pos_left h
  have dn : ∀ {c e f : ℝ}, 0 < c → (c * e < c * f ↔ e < f) := fun h => mul_lt_mul_iff_right₀ h
  rcases v1 with ⟨g1,rfl⟩ | ⟨g1,rfl⟩ <;> rcases v1' with ⟨g1',rfl⟩ | ⟨g1',rfl⟩ <;>
    first
    | exact absurd (o2.1 g1') (not_lt.2 g1.le)
    | exact absurd (o5.1 g1') (not_lt.2 g1.le)
    | skip
  all_goals
    rcases v2 with ⟨g2,rfl⟩ | ⟨g2,rfl⟩ <;> rcases v2' with ⟨g2',rfl⟩ | ⟨g2',rfl⟩ <;>
      first
      | exact absurd (o3.1 g2') (not_lt.2 g2.le)
      | exact absurd (o6.1 g2') (not_lt.2 g2.le)
      | skip
  all_goals
    rw [up hs, up hs', dn hs, dn hs']
  · exact ⟨o4,o1⟩
  · exact ⟨o4,⟨fun h => absurd h (not_lt.2 (by linarith [b1'.1,b2'.2])),fun h => absurd h (not_lt.2 (by linarith [b1.1,b2.2]))⟩⟩
  · exact ⟨⟨fun h => absurd h (not_lt.2 (by linarith [b1'.2])),fun h => absurd h (not_lt.2 (by linarith [b1.2]))⟩,⟨fun _ => by linarith [b1.2,b2.1],fun _ => by linarith [b1'.2,b2'.1]⟩⟩
  · exact ⟨⟨fun h => absurd h (not_lt.2 (by linarith [b1'.2])),fun h => absurd h (not_lt.2 (by linarith [b1.2]))⟩,by
      rw [sub_lt_sub_iff_right, sub_lt_sub_iff_right]; exact o1⟩

end CriticalFK.P1991
