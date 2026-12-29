import CriticalFK.P2190Line
import CriticalFK.P2190Ring
import CriticalFK.P1991Skel

/-! P2190, part 6: two surfaces. `Duo`: births, rings and points of the trunk of the callers of x with numbers below m are those of their partners in y. Then the same points lie on every side (`side_same`) and on every rim (`rim_same`), in the same order. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2190
open I01 P2114 P2069 P1995 P598 P2067 P1645
open P1153 (path)

/-- Two sets of points with heights hold the same points in the same order. -/
structure SameAt (A A' : ℝ → ST1.Sphere → Prop) : Prop where
  fwd : ∀ H q, A H q → ∃ H', A' H' q
  back : ∀ H q, A' H q → ∃ H', A H' q
  order : ∀ H₁ q₁ H₂ q₂ H₁' H₂', A H₁ q₁ → A H₂ q₂ → A' H₁' q₁ → A' H₂' q₂ → (H₁ < H₂ ↔ H₁' < H₂')

variable {v v' : SurfaceInput} {D D' : K13.Data} {V V' : S12.Address → K13.Visit} {P P' : S12.Address → ℝ → ST1.Sphere} {Q Q' : S12.Address → ℝ≥0 → ST1.Sphere → Prop}
  {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {g : S12.Address → ℝ → ℝ}

/-- What x and y have in common. -/
structure Duo (v v' : SurfaceInput) (P P' : S12.Address → ℝ → ST1.Sphere) (Q Q' : S12.Address → ℝ≥0 → ST1.Sphere → Prop) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0)
    (g : S12.Address → ℝ → ℝ) : Prop where
  sep : Sep v P
  sep' : Sep v' P'
  lands : Lands v P Q
  lands' : Lands v' P' Q'
  blue : φ [] = []
  red : φ [0] = [0]
  ring : ∀ d d', RingPair v v' m φ θ d d' → RingMatch (P d) (P' d') (g d)
  life : ∀ b p p', Encodable.encode b < m → nodeAt v b = some p → nodeAt v' (φ b) = some p' → ∀ s : ℝ≥0, ((θ b s : ℝ≥0) : ℝ≥0∞) < lifeOf p' ↔ (s : ℝ≥0∞) < lifeOf p
  birth : ∀ b n s τ f L, Encodable.encode b < m → Kid v b n s τ f L → ∃ n' L', Kid v' (φ b) n' s (θ b τ) f L'
  birth' : ∀ b n' s τ f L', Encodable.encode b < m → Kid v' (φ b) n' s (θ b τ) f L' → ∃ n L, Kid v b n s τ f L
  kid : ∀ b n s τ f L, Encodable.encode b < m → Encodable.encode (kid b n) < m → Kid v b n s τ f L → ∃ n' L', φ (kid b n) = P598.kid (φ b) n' ∧ Kid v' (φ b) n' s (θ b τ) f L'
  seen : ∀ b τ q, Encodable.encode b < m → 0 < τ → Alive v b τ → (Q b τ q ↔ Q' (φ b) (θ b τ) q)
  uniq : ∀ b τ q q', Q b τ q → Q b τ q' → q = q'
  source : ∀ b p p', Encodable.encode b < m → nodeAt v b = some p → nodeAt v' (φ b) = some p' → (srcOf p = 0 ∧ srcOf p' = 0) ∨ ∃ q, Place v P b none (srcOf p) q ∧ Place v' P' (φ b) none (srcOf p') q
  aim : ∀ b p p', Encodable.encode b < m → nodeAt v b = some p → nodeAt v' (φ b) = some p' → ∃ q, Place v P b none (aimOf p) q ∧ Place v' P' (φ b) none (aimOf p') q

theorem pair_rings {d d' : S12.Address} (h : RingPair v v' m φ θ d d') : IsRing v d ∧ IsRing v' d' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨b,n,n',s,τ,L,L',-,rfl,rfl,h1,h2⟩
  · exact ⟨.inl rfl,.inl rfl⟩
  · exact ⟨.inr ⟨_,_,_,_,_,rfl,h1⟩,.inr ⟨_,_,_,_,_,rfl,h2⟩⟩

theorem Sep.inj (S : Sep v P) {d : S12.Address} (hd : IsRing v d) : InjOn (P d) (Ioo 0 1) := fun _ hc _ hc' e => (S _ _ _ _ hd hd hc hc' e).2

/-- The points of one ring. F and F' are the heights of the fractions, both increasing (o) or both decreasing. -/
def OnRing (P : S12.Address → ℝ → ST1.Sphere) (d : S12.Address) (F : ℝ → ℝ) (H : ℝ) (q : ST1.Sphere) : Prop := ∃ c ∈ Ioo (0:ℝ) 1, H = F c ∧ P d c = q

section
variable (U : Duo v v' P P' Q Q' m φ θ g)
include U

theorem ring_same {d d' : S12.Address} (h : RingPair v v' m φ θ d d') {F F' : ℝ → ℝ} (o : Bool) (hF : ∀ c₁ c₂, F c₁ < F c₂ ↔ if o then c₁ < c₂ else c₂ < c₁) (hF' : ∀ c₁ c₂, F' c₁ < F' c₂ ↔ if o then c₁ < c₂ else c₂ < c₁) :
    SameAt (OnRing P d F) (OnRing P' d' F') := by
  have M := U.ring d d' h
  obtain ⟨i,i'⟩ := pair_rings h
  have I := U.sep.inj i
  have I' := U.sep'.inj i'
  have pt : ∀ {c}, c ∈ Ioo (0:ℝ) 1 → P' d' (g d c) = P d c := fun hc => ring_point M I ⟨hc.1.le,hc.2.le⟩
  refine ⟨?_,?_,?_⟩
  · rintro H q ⟨c,hc,rfl,rfl⟩
    exact ⟨_,g d c,ring_maps' M hc,rfl,pt hc⟩
  · rintro H q ⟨c',hc',rfl,rfl⟩
    obtain ⟨c,hc,rfl⟩ := ring_onto' M I I' hc'
    exact ⟨_,c,hc,rfl,(pt hc).symm⟩
  · rintro _ _ _ _ _ _ ⟨c₁,h1,rfl,rfl⟩ ⟨c₂,h2,rfl,rfl⟩ ⟨e₁,k1,rfl,j1⟩ ⟨e₂,k2,rfl,j2⟩
    obtain rfl := I' k1 (ring_maps' M h1) (j1.trans (pt h1).symm)
    obtain rfl := I' k2 (ring_maps' M h2) (j2.trans (pt h2).symm)
    have a := M.mono.lt_iff_lt ⟨h1.1.le,h1.2.le⟩ ⟨h2.1.le,h2.2.le⟩
    have b := M.mono.lt_iff_lt ⟨h2.1.le,h2.2.le⟩ ⟨h1.1.le,h1.2.le⟩
    rw [hF, hF']
    cases o
    · exact b.symm
    · exact a.symm

variable (R : Ready v D V) (R' : Ready v' D' V') {b : S12.Address} (hb : Encodable.encode b < m) {p p' : S12.PrimaryNode} (hp : nodeAt v b = some p) (hp' : nodeAt v' (φ b) = some p')
  (E : SameAt (Place v P b none) (Place v' P' (φ b) none))
include R R' hb hp hp' E

/-- Positions of a common point against the target and the source. -/
theorem rim_marks {r r' : ℝ} {q : ST1.Sphere} (h : Place v P b none r q) (h' : Place v' P' (φ b) none r' q) :
    ((r < aimOf p ↔ r' < aimOf p') ∧ (r = aimOf p ↔ r' = aimOf p')) ∧ (r < srcOf p ↔ r' < srcOf p') ∧ (srcOf p < r ↔ srcOf p' < r') := by
  obtain ⟨q₀,a1,a2⟩ := U.aim b p p' hb hp hp'
  have o1 := E.order _ _ _ _ _ _ h a1 h' a2
  have o2 := E.order _ _ _ _ _ _ a1 h a2 h'
  refine ⟨⟨o1,?_⟩,?_⟩
  · simp only [eq_iff_le_not_lt, ← not_lt, o1, o2]
  rcases U.source b p p' hb hp hp' with ⟨e,e'⟩ | ⟨q₁,b1,b2⟩
  · obtain ⟨_,_,k,-⟩ := h
    obtain ⟨_,_,k',-⟩ := h'
    have l1 := ((here_rim R k).2 rfl p hp).1
    have l2 := ((here_rim R' k').2 rfl p' hp').1
    rw [e, e']
    exact ⟨iff_of_false l1.le.not_gt l2.le.not_gt,iff_of_true l1 l2⟩
  · exact ⟨E.order _ _ _ _ _ _ h b1 h' b2,E.order _ _ _ _ _ _ b1 h b2 h'⟩

/-- The source against the target. -/
theorem src_aim : srcOf p < aimOf p ↔ srcOf p' < aimOf p' := by
  obtain ⟨q₀,a1,a2⟩ := U.aim b p p' hb hp hp'
  exact (rim_marks U R R' hb hp hp' E a1 a2).2.2

/-- **The sides at the start.** -/
theorem old_same (s : F14.Side) : SameAt (Old v P b p s) (Old v' P' (φ b) p' s) := by
  have mem : ∀ {r q}, Place v P b none r q → 0 ≤ r ∧ r < perimOf p := fun ⟨_,_,k,_⟩ => by have := (here_rim R k).2 rfl p hp; exact ⟨this.1.le,this.2⟩
  have mem' : ∀ {r q}, Place v' P' (φ b) none r q → 0 ≤ r ∧ r < perimOf p' := fun ⟨_,_,k,_⟩ => by have := (here_rim R' k).2 rfl p' hp'; exact ⟨this.1.le,this.2⟩
  refine ⟨?_,?_,?_⟩
  · rintro H q ⟨r,h,h1,rfl⟩
    obtain ⟨r',h'⟩ := E.fwd _ _ h
    exact ⟨_,r',h',fun e => h1 ((rim_marks U R R' hb hp hp' E h h').1.2.2 e),rfl⟩
  · rintro H q ⟨r',h',h1,rfl⟩
    obtain ⟨r,h⟩ := E.back _ _ h'
    exact ⟨_,r,h,fun e => h1 ((rim_marks U R R' hb hp hp' E h h').1.2.1 e),rfl⟩
  · rintro _ _ _ _ _ _ ⟨r₁,h1,n1,rfl⟩ ⟨r₂,h2,n2,rfl⟩ ⟨r₁',h1',n1',rfl⟩ ⟨r₂',h2',n2',rfl⟩
    exact fall_order s (mem h1).1 (mem h1).2 (mem h2).1 (mem h2).2 (mem' h1').1 (mem' h1').2 (mem' h2').1 (mem' h2').2 n1 n2 n1' n2'
      (rim_marks U R R' hb hp hp' E h1 h1').1.1 (rim_marks U R R' hb hp hp' E h2 h2').1.1 (E.order _ _ _ _ _ _ h1 h2 h1' h2') (E.order _ _ _ _ _ _ h2 h1 h2' h1')

/-- Below the tip in x and in y. -/
theorem old_tip {s : F14.Side} {H H' : ℝ} {q : ST1.Sphere} (h : Old v P b p s H q) (h' : Old v' P' (φ b) p' s H' q) (one' : ∀ H H' q, Place v' P' (φ b) none H q → Place v' P' (φ b) none H' q → H = H') :
    H < sideVal (path p) s 0 ↔ H' < sideVal (path p') s 0 := by
  obtain ⟨r,h,n,rfl⟩ := h
  obtain ⟨r',h',n',rfl⟩ := h'
  obtain ⟨-,B,C,F⟩ := start_facts R hp
  obtain ⟨-,B',C',F'⟩ := start_facts R' hp'
  have mk := rim_marks U R R' hb hp hp' E h h'
  obtain ⟨_,_,k,-⟩ := h
  obtain ⟨_,_,k',-⟩ := h'
  have l1 := (here_rim R k).2 rfl p hp
  have l2 := (here_rim R' k').2 rfl p' hp'
  rw [F, F']
  exact fall_order s l1.1.le l1.2 B.1 B.2 l2.1.le l2.2 B'.1 B'.2 n C n' C' mk.1.1 (src_aim U R R' hb hp hp' E) mk.2.1 mk.2.2

variable (G : RimGood v P b) (G' : RimGood v' P' (φ b))
include G G'

/-- **Births and landings of partners.** -/
theorem side_match (s : F14.Side) : Match (fun t : ℝ≥0 => (t : ℝ≥0∞) < lifeOf p) (Born v P b p s) (fun t => Born v' P' (φ b) p' s (θ b t)) (Landed v P Q b p s) (fun t => Landed v' P' Q' (φ b) p' s (θ b t)) := by
  have O := old_same U R R' hb hp hp' E s
  have t0 : ∀ t, θ b t = 0 ↔ t = 0 := fun t => by
    constructor
    · intro h; exact (θ b).injective (h.trans (map_bot (θ b)).symm)
    · rintro rfl; exact map_bot (θ b)
  -- the ring born at the time t
  have ring : ∀ {n n' t L L'}, Kid v b n s t true L → Kid v' (φ b) n' s (θ b t) true L' →
      SameAt (OnRing P (kid b n) fun c => sideVal (path p) s t - c * L) (OnRing P' (P598.kid (φ b) n') fun c => sideVal (path p') s (θ b t) - c * L') := fun {n n' t L L'} h h' => by
    have hL := (kid_facts hp h).2.2.1
    have hL' := (kid_facts hp' h').2.2.1
    refine ring_same U (.inr ⟨b,n,n',s,t,L,L',hb,rfl,rfl,h,h'⟩) false (fun c₁ c₂ => ?_) fun c₁ c₂ => ?_
    · simp only [sub_lt_sub_iff_left, Bool.false_eq_true, ite_false]; exact mul_lt_mul_iff_left₀ hL
    · simp only [sub_lt_sub_iff_left, Bool.false_eq_true, ite_false]; exact mul_lt_mul_iff_left₀ hL'
  refine ⟨?_,?_,?_,?_⟩
  · rintro t H q (⟨rfl,h1,h2⟩ | ⟨n,L,c,h1,h2,h3,h4⟩)
    · obtain ⟨H',h'⟩ := O.fwd _ _ h2
      exact ⟨H',.inl ⟨(t0 0).2 rfl,(old_tip U R R' hb hp hp' E h2 h' G'.one).1 h1,h'⟩⟩
    · obtain ⟨n',L',k⟩ := U.birth b n s t true L hb h1
      obtain ⟨H',c',k1,k2,k3⟩ := (ring h1 k).fwd _ _ ⟨c,h2,h3,h4⟩
      exact ⟨H',.inr ⟨n',L',c',k,k1,k2,k3⟩⟩
  · rintro t H q (⟨e,h1,h2⟩ | ⟨n',L',c,k,h2,h3,h4⟩)
    · obtain rfl := (t0 t).1 e
      obtain ⟨H',h'⟩ := O.back _ _ h2
      exact ⟨H',.inl ⟨rfl,(old_tip U R R' hb hp hp' E h' h2 G'.one).2 h1,h'⟩⟩
    · obtain ⟨n,L,h1⟩ := U.birth' b n' s t true L' hb k
      obtain ⟨H',c',k1,k2,k3⟩ := (ring h1 k).back _ _ ⟨c,h2,h3,h4⟩
      exact ⟨H',.inr ⟨n,L,c',h1,k1,k2,k3⟩⟩
  · intro t H₁ q₁ H₂ q₂ H₁' H₂' h1 h2 h1' h2'
    rcases h1 with ⟨rfl,-,h1⟩ | ⟨n,L,c,h1,e1⟩
    · have no : ∀ {n L}, ¬Kid v b n s 0 true L := fun h => lt_irrefl _ (kid_facts hp h).1
      have no' : ∀ {n L}, ¬Kid v' (φ b) n s (θ b 0) true L := fun h => by have := (kid_facts hp' h).1; rw [(t0 0).2 rfl] at this; exact lt_irrefl _ this
      rcases h2 with ⟨-,-,h2⟩ | ⟨n,L,c,h2,-⟩
      swap; · exact absurd h2 no
      rcases h1' with ⟨-,-,h1'⟩ | ⟨n,L,c,h,-⟩
      swap; · exact absurd h no'
      rcases h2' with ⟨-,-,h2'⟩ | ⟨n,L,c,h,-⟩
      swap; · exact absurd h no'
      exact O.order _ _ _ _ _ _ h1 h2 h1' h2'
    · have ht := (kid_facts hp h1).1.ne'
      have ht' : θ b t ≠ 0 := fun h => ht ((t0 t).1 h)
      rcases h2 with ⟨e,-⟩ | ⟨n₂,L₂,c₂,h2,e2⟩
      · exact absurd e ht
      rcases h1' with ⟨e,-⟩ | ⟨n',L',c',h1',e1'⟩
      · exact absurd e ht'
      rcases h2' with ⟨e,-⟩ | ⟨n₂',L₂',c₂',h2',e2'⟩
      · exact absurd e ht'
      obtain ⟨rfl,-,-,-,rfl⟩ := kid_uniq R h1 h2 (.inr rfl)
      obtain ⟨rfl,-,-,-,rfl⟩ := kid_uniq R' h1' h2' (.inr rfl)
      exact (ring h1 h1').order _ _ _ _ _ _ ⟨c,e1⟩ ⟨c₂,e2⟩ ⟨c',e1'⟩ ⟨c₂',e2'⟩
  · intro ρ q hρ
    have al : Alive v b ρ := ⟨p,hp,hρ⟩
    constructor
    · rintro ⟨⟨n,L,h1⟩,h2,h3⟩
      obtain ⟨n',L',k⟩ := U.birth b n s ρ false L hb h1
      obtain ⟨q',j1,j2⟩ := U.lands' _ _ _ _ _ _ hp' k
      have h0 := (kid_facts hp h1).1
      obtain rfl := U.uniq _ _ _ _ h3 ((U.seen b ρ q' hb h0 al).2 j2)
      exact ⟨⟨n',L',k⟩,j1,j2⟩
    · rintro ⟨⟨n',L',k⟩,h2,h3⟩
      obtain ⟨n,L,h1⟩ := U.birth' b n' s ρ false L' hb k
      obtain ⟨q',j1,j2⟩ := U.lands _ _ _ _ _ _ hp h1
      have h0 := (kid_facts hp h1).1
      obtain rfl := U.uniq _ _ _ _ j2 ((U.seen b ρ q hb h0 al).2 h3)
      exact ⟨⟨n,L,h1⟩,j1,j2⟩

/-- **The same points on a side of partners, in the same order.** -/
theorem side_same (s : F14.Side) (t : Cut) : SameAt (Place v P b (some (s,t))) (Place v' P' (φ b) (some (s,(θ b t.1,t.2)))) := by
  have t0 : θ b 0 = 0 := map_bot (θ b)
  have M := side_match U R R' hb hp hp' E G G' s
  have X := side_line R U.sep U.lands G hp s
  have Y := (side_line R' U.sep' U.lands' G' hp' s).clock (θ b) (fun t => U.life b p p' hb hp hp' t)
  have O := old_same U R R' hb hp hp' E s
  have eO : ((θ b t.1,t.2) : Cut) = origin ↔ t = origin := by
    obtain ⟨t,e⟩ := t
    simp only [origin, Prod.mk.injEq]
    exact and_congr_left fun _ => ⟨fun h => (θ b).injective (h.trans t0.symm),fun h => by rw [h, t0]⟩
  -- at the start both descriptions agree
  have col : ∀ {w : SurfaceInput} {W : S12.Address → ℝ → ST1.Sphere} {d r H q}, nodeAt w d = some r → Left (Low r s) (Born w W d r s) origin H q → Old w W d r s H q := by
    rintro w W d r H q hd ⟨t₀,h | ⟨n,L,c,h,-⟩,h2,-⟩
    · exact h.2.2
    · exact absurd ((kid_facts hd h).1.trans_le (le_fst h2)) (lt_irrefl _)
  have dn : ∀ {s t : ℝ≥0}, s ≤ t → (t : ℝ≥0∞) < lifeOf p → (s : ℝ≥0∞) < lifeOf p := fun h h' => (ENNReal.coe_le_coe.2 h).trans_lt h'
  by_cases ht : t = origin
  · have e1 : ∀ H q, Place v P b (some (s,t)) H q ↔ Old v P b p s H q := fun H q =>
      (side_iff R hp).trans ⟨fun h => h.elim (·.2) fun h => col hp (ht ▸ h.2),fun h => .inl ⟨ht,h⟩⟩
    have e2 : ∀ H q, Place v' P' (φ b) (some (s,(θ b t.1,t.2))) H q ↔ Old v' P' (φ b) p' s H q := fun H q =>
      (side_iff R' hp').trans ⟨fun h => h.elim (·.2) fun h => col hp' (eO.2 ht ▸ h.2),fun h => .inl ⟨eO.2 ht,h⟩⟩
    simp only [e1, e2, show Place v P b (some (s,t)) = Old v P b p s from funext₂ fun H q => propext (e1 H q),
      show Place v' P' (φ b) (some (s,(θ b t.1,t.2))) = Old v' P' (φ b) p' s from funext₂ fun H q => propext (e2 H q)]
    exact O
  · have e1 : ∀ {H q}, Place v P b (some (s,t)) H q ↔ (t.1 : ℝ≥0∞) < lifeOf p ∧ Left (Low p s) (Born v P b p s) t H q := fun {H q} =>
      (side_iff R hp).trans ⟨fun h => h.resolve_left fun h => ht h.1,.inr⟩
    have e2 : ∀ {H q}, Place v' P' (φ b) (some (s,(θ b t.1,t.2))) H q ↔ (t.1 : ℝ≥0∞) < lifeOf p ∧
        Left (fun t₀ t => Low p' s (θ b t₀) (θ b t.1,t.2)) (fun t => Born v' P' (φ b) p' s (θ b t)) t H q := fun {H q} =>
      (side_iff R' hp').trans ⟨fun h => (h.resolve_left fun h => ht (eO.1 h.1)).imp (U.life b p p' hb hp hp' _).1 (Left.clock (θ b)).1,
        fun h => .inr ⟨(U.life b p p' hb hp hp' _).2 h.1,(Left.clock (θ b)).2 h.2⟩⟩
    refine ⟨fun H q h => ?_,fun H q h => ?_,fun H₁ q₁ H₂ q₂ H₁' H₂' h1 h2 h1' h2' => ?_⟩
    · obtain ⟨a1,a2⟩ := e1.1 h
      obtain ⟨H',h'⟩ := Left.match X Y M dn a1 a2
      exact ⟨H',e2.2 ⟨a1,h'⟩⟩
    · obtain ⟨a1,a2⟩ := e2.1 h
      obtain ⟨H',h'⟩ := Left.match Y X M.symm dn a1 a2
      exact ⟨H',e1.2 ⟨a1,h'⟩⟩
    · exact Left.order X Y M (e1.1 h1).1 (e1.1 h1).2 (e1.1 h2).2 (e2.1 h1').2 (e2.1 h2').2
end

/-- A place before a jump lies below the tip. -/
theorem side_top (R : Ready v D V) {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) {s : F14.Side} {τ : ℝ≥0} {K : ℝ} {q : ST1.Sphere} (h : Place v P b (some (s,(τ,false))) K q) :
    K < valAt (path p) s (τ,false) := by
  rcases (side_iff R hp).1 h with ⟨e,-⟩ | ⟨h1,t₀,-,h2,h3⟩
  · simp [origin] at e
  · exact h3.trans_le (low_val (side_pos R hp h1 s) h2)

/-- **The same points on the rims of partners, in the same order.** -/
theorem rim_same (U : Duo v v' P P' Q Q' m φ θ g) (R : Ready v D V) (R' : Ready v' D' V') (b : S12.Address) (hb : Encodable.encode b < m) : SameAt (Place v P b none) (Place v' P' (φ b) none) := by
  have up : ∀ {L : ℝ}, 0 < L → ∀ c₁ c₂ : ℝ, c₁ * L < c₂ * L ↔ if true then c₁ < c₂ else c₂ < c₁ := fun hL c₁ c₂ => by rw [ite_eq_left rfl]; exact mul_lt_mul_iff_left₀ hL
  have down : ∀ {L : ℝ}, 0 < L → ∀ c₁ c₂ : ℝ, (1 - c₁) * L < (1 - c₂) * L ↔ if false then c₁ < c₂ else c₂ < c₁ := fun hL c₁ c₂ => by
    rw [ite_eq_right (by decide), mul_lt_mul_iff_left₀ hL]; exact sub_lt_sub_iff_left _
  have conv : ∀ {A A' B B' : ℝ → ST1.Sphere → Prop}, (∀ {H q}, A H q ↔ B H q) → (∀ {H q}, A' H q ↔ B' H q) → SameAt B B' → SameAt A A' := fun {A A' B B'} h h' k => by
    rwa [show A = B from funext₂ fun _ _ => propext h, show A' = B' from funext₂ fun _ _ => propext h']
  induction hn : b.length using Nat.strong_induction_on generalizing b with
  | _ N ih =>
  rcases addr_cases b with rfl | rfl | ⟨b,n,rfl⟩
  · obtain ⟨p,hp,-,hL⟩ := R.fine.live []
    obtain ⟨p',hp',-,hL'⟩ := R'.fine.live []
    rw [U.blue]
    exact conv (rim_blue hp) (rim_blue hp') (ring_same U (.inl ⟨rfl,rfl⟩) true (up hL) (up hL'))
  · obtain ⟨p,hp,-,hL⟩ := R.fine.live [0]
    obtain ⟨p',hp',-,hL'⟩ := R'.fine.live [0]
    rw [U.red]
    exact conv (rim_red hp) (rim_red hp') (ring_same U (.inl ⟨rfl,rfl⟩) false (down hL) (down hL'))
  · have hb' : Encodable.encode b < m := (P1991.encode_kid b n).trans_lt hb
    obtain ⟨s,τ,f,c₀,hc₀,hk⟩ := kid_all R b n
    obtain ⟨n',L',e,hk'⟩ := U.kid b n s τ f _ hb' hb hk
    obtain ⟨p,hp,-⟩ := R.fine.live b
    obtain ⟨p',hp',-⟩ := R'.fine.live (φ b)
    obtain ⟨f1,f2,hL,f4⟩ := kid_facts hp hk
    obtain ⟨-,-,hL',-⟩ := kid_facts hp' hk'
    rw [e]
    cases f with
    | true =>
      refine conv (rim_whole R hk) (rim_whole R' hk') ?_
      have pr : RingPair v v' m φ θ (kid b n) (kid (φ b) n') := .inr ⟨b,n,n',s,τ,_,_,hb',rfl,rfl,hk,hk'⟩
      cases s
      · exact ring_same U pr false (down hL) (down hL')
      · exact ring_same U pr true (up hL) (up hL')
    | false =>
      have E := side_same U R R' hb' hp hp' (ih b.length (by rw [← hn, kid_len]; exact Nat.lt_succ_self _) b hb' rfl) (rim_good R U.sep U.lands b) (rim_good R' U.sep' U.lands' (φ b)) s (τ,false)
      obtain ⟨q₀,j1,j2⟩ := U.lands _ _ _ _ _ _ hp hk
      obtain ⟨q₁,i1,i2⟩ := U.lands' _ _ _ _ _ _ hp' hk'
      obtain rfl := U.uniq _ _ _ _ j2 ((U.seen b τ q₁ hb' f1 ⟨p,hp,f2⟩).2 i2)
      refine conv (rim_born R hp hk) (rim_born R' hp' hk') ⟨?_,?_,?_⟩
      · rintro H q ⟨K,h1,h2,h3,rfl⟩
        obtain ⟨K',h1'⟩ := E.fwd _ _ h1
        exact ⟨_,K',h1',(E.order _ _ _ _ _ _ j1 h1 i1 h1').1 h2,side_top R' hp' h1',rfl⟩
      · rintro H q ⟨K',h1',h2,h3,rfl⟩
        obtain ⟨K,h1⟩ := E.back _ _ h1'
        exact ⟨_,K,h1,(E.order _ _ _ _ _ _ j1 h1 i1 h1').2 h2,side_top R hp h1,rfl⟩
      · rintro _ _ _ _ _ _ ⟨K₁,h1,-,-,rfl⟩ ⟨K₂,h2,-,-,rfl⟩ ⟨K₁',h1',-,-,rfl⟩ ⟨K₂',h2',-,-,rfl⟩
        have o := E.order _ _ _ _ _ _ h1 h2 h1' h2'
        have o' := E.order _ _ _ _ _ _ h2 h1 h2' h1'
        cases s <;> simp only [onKid, sub_lt_sub_iff_left, sub_lt_sub_iff_right]
        · exact o'
        · exact o

/-- **All places of partners.** -/
theorem place_same (U : Duo v v' P P' Q Q' m φ θ g) (R : Ready v D V) (R' : Ready v' D' V') (b : S12.Address) (hb : Encodable.encode b < m) (l : At) :
    SameAt (Place v P b l) (Place v' P' (φ b) (shift (θ b) l)) := by
  have E := rim_same U R R' b hb
  rcases l with - | ⟨s,t⟩
  · exact E
  obtain ⟨p,hp,-⟩ := R.fine.live b
  obtain ⟨p',hp',-⟩ := R'.fine.live (φ b)
  exact side_same U R R' hb hp hp' E (rim_good R U.sep U.lands b) (rim_good R' U.sep' U.lands' (φ b)) s t

end CriticalFK.P2190
