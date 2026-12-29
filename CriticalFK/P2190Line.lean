import CriticalFK.P2190Side

/-! P2190, part 5: the sides of a caller of one surface are lines (`P2190.Line`), whose births are the places on the rim at the start and the rings.
By induction over the address: on the rim of every caller a point has one position and the places are dense (`rim_good`). -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2190
open I01 P2114 P2069 P1995 P598 P2067 P1645
open P1153 (path)

variable {v : SurfaceInput} {D : K13.Data} {V : S12.Address → K13.Visit} {P : S12.Address → ℝ → ST1.Sphere} {Q : S12.Address → ℝ≥0 → ST1.Sphere → Prop}

/-- On the rim of b a point has one position, and the places are dense. -/
structure RimGood (v : SurfaceInput) (P : S12.Address → ℝ → ST1.Sphere) (b : S12.Address) : Prop where
  one : ∀ H H' q, Place v P b none H q → Place v P b none H' q → H = H'
  dense : ∀ p, nodeAt v b = some p → ∀ x y, 0 ≤ x → x < y → y ≤ perimOf p → ∃ r q, Place v P b none r q ∧ x < r ∧ r < y

theorem fall_dense (s : F14.Side) {L T h k : ℝ} (hT : 0 < T) (hT' : T < L) (h0 : 0 ≤ h) (hk : h < k) (hL : k ≤ L) : ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ L ∧ ∀ r, x < r → r < y → r ≠ T ∧ h < fall s L T r ∧ fall s L T r < k := by
  cases s <;> simp only [fall, fallLeft, fallRight]
  · rcases lt_or_ge h T with e | e
    · have m1 := min_le_left k T
      have m2 := min_le_right k T
      have m3 := lt_min hk e
      refine ⟨T - min k T,T - h,by linarith,by linarith,by linarith,fun r h1 h2 => ?_⟩
      have : r < T := by linarith
      rw [ite_eq_left this]; exact ⟨this.ne,by linarith,by linarith⟩
    · refine ⟨T - k + L,T - h + L,by linarith,by linarith,by linarith,fun r h1 h2 => ?_⟩
      have : T < r := by linarith
      rw [ite_eq_right this.le.not_gt]; exact ⟨this.ne',by linarith,by linarith⟩
  · rcases lt_or_ge h (L - T) with e | e
    · have m1 := min_le_left k (L - T)
      have m2 := min_le_right k (L - T)
      have m3 := lt_min hk e
      refine ⟨T + h,T + min k (L - T),by linarith,by linarith,by linarith,fun r h1 h2 => ?_⟩
      have : T < r := by linarith
      rw [ite_eq_left this]; exact ⟨this.ne',by linarith,by linarith⟩
    · refine ⟨T + h - L,T + k - L,by linarith,by linarith,by linarith,fun r h1 h2 => ?_⟩
      have : r < T := by linarith
      rw [ite_eq_right this.le.not_gt]; exact ⟨this.ne,by linarith,by linarith⟩

section Side
variable (R : Ready v D V) (S : Sep v P) (J : Lands v P Q) {b : S12.Address} (G : RimGood v P b) {p : S12.PrimaryNode} (hp : nodeAt v b = some p) (s : F14.Side)

include R G hp in
/-- The places on a side are dense. -/
theorem side_dense {t : Cut} (ht : (t.1 : ℝ≥0∞) < lifeOf p) (h0 : t.2 = false → 0 < t.1) {h h' : ℝ} (a0 : 0 ≤ h) (a1 : h < h') (a2 : h' ≤ valAt (path p) s t) :
    ∃ H t₁ q, h < H ∧ H < h' ∧ Born v P b p s t₁ H q ∧ Le (t₁,true) t ∧ H < Low p s t₁ t := by
  have W := side_pos R hp ht s
  obtain ⟨H₀,⟨c1,c2⟩,c3 | ⟨n,τ,L,k1,k2,k3,k4,k5⟩⟩ := R.sides.arcs b p s t hp ht h0 h h' a0 a1 a2
  · have hO : Le origin t := by
      rcases (zero_le (a := t.1)).eq_or_lt with e | e
      · exact .inr ⟨e,fun _ => by by_contra hn; exact absurd (h0 (by simpa using hn)) (by rw [← e]; exact lt_irrefl _)⟩
      · exact .inl e
    have hv : lowLim (path p) s origin t ≤ sideVal (path p) s 0 := low_start W hO
    obtain ⟨A,B,hne,hS⟩ := start_facts R hp
    have hH : H₀ ≤ perimOf p := by
      have := (fall_mem s A.1 A.2 B.1 B.2 hne).2
      rw [← hS s] at this; linarith
    obtain ⟨x,y,x0,xy,y1,hxy⟩ := fall_dense s A.1 A.2 a0 c1 hH
    obtain ⟨r,q,hr,r1,r2⟩ := G.dense p hp x y x0 xy y1
    obtain ⟨e1,e2,e3⟩ := hxy r r1 r2
    exact ⟨_,0,q,e2,e3.trans c2,.inl ⟨rfl,(e3.trans c3).trans_le hv,r,hr,e1,rfl⟩,hO,e3.trans c3⟩
  · have hL := (kid_facts hp k1).2.2.1
    refine ⟨H₀,τ,P (kid b n) ((sideVal (path p) s τ - H₀) / L),c1,c2,.inr ⟨n,L,_,k1,⟨div_pos (by linarith) hL,(div_lt_one hL).2 (by linarith)⟩,?_,rfl⟩,k2,k5⟩
    rw [div_mul_cancel₀ _ hL.ne']; ring

include R S J G hp in
/-- **The side s of the caller b is a line.** -/
theorem side_line : Line (sideVal (path p) s) (Low p s) (fun t => (t : ℝ≥0∞) < lifeOf p) (Born v P b p s) (Landed v P Q b p s) where
  up {t₀ t₁ t H q} h h0 h1 ht := by
    rcases h with ⟨rfl,-⟩ | ⟨n,L,c,k1,k2,rfl,-⟩
    · exact absurd h0 not_lt_zero
    · obtain ⟨-,-,f3,f4⟩ := kid_facts hp k1
      have := low_le_left (c := (t₀,true)) (side_pos R hp ht s) h0 (le_fst h1)
      rw [f4, ite_eq_left rfl] at this
      have := mul_lt_mul_of_pos_right k2.2 f3
      unfold Low; linarith
  top {t H q} h := by
    rcases h with ⟨rfl,h,-⟩ | ⟨n,L,c,k1,k2,rfl,-⟩
    · exact h
    · linarith [mul_pos k2.1 (kid_facts hp k1).2.2.1]
  pos {t H q} h := by
    obtain ⟨A,-⟩ := start_facts R hp
    rcases h with ⟨rfl,-,r,⟨d,c,h,-⟩,h1,rfl⟩ | ⟨n,L,c,k1,k2,rfl,-⟩
    · have := (here_rim R h).2 rfl p hp
      exact (fall_mem s A.1 A.2 this.1.le this.2 h1).1.le
    · obtain ⟨f1,f2,f3,f4⟩ := kid_facts hp k1
      have := left_ge (w := path p) (s := s) (a := 0) f1 fun r _ hr => side_pos R hp f2 s r hr.le
      rw [f4, ite_eq_left rfl] at this
      have := mul_lt_mul_of_pos_right k2.2 f3
      linarith
  less {t₀ ρ t} h h1 ht := low_le (side_pos R hp ht s) h (le_fst h1) fun e => by
    rcases h1 with h1 | ⟨-,h1⟩
    · exact absurd h1 (by rw [← e]; exact lt_irrefl _)
    · exact h1 rfl
  one {t t' H H' q} h h' := by
    have old : ∀ {n L c H}, Old v P b p s H q → Kid v b n s t true L ∨ Kid v b n s t' true L → c ∈ Ioo (0:ℝ) 1 → P (kid b n) c = q → False := by
      rintro n L c H ⟨r,⟨d,c',h1,h2⟩,-⟩ hk hc e
      have a := here_rim R h1
      obtain ⟨rfl,-⟩ := S _ _ _ _ a.1.1 (hk.elim (fun k => .inr ⟨_,_,_,_,_,rfl,k⟩) fun k => .inr ⟨_,_,_,_,_,rfl,k⟩) a.1.2 hc (h2.trans e.symm)
      have := (here_old h1).2 rfl
      rw [kid_len] at this; omega
    rcases h with ⟨rfl,-,h⟩ | ⟨n,L,c,k1,k2,rfl,k3⟩ <;> rcases h' with ⟨rfl,-,h'⟩ | ⟨n',L',c',k1',k2',rfl,k3'⟩
    · obtain ⟨r,h1,-,rfl⟩ := h
      obtain ⟨r',h1',-,rfl⟩ := h'
      rw [G.one _ _ _ h1 h1']; exact ⟨rfl,rfl⟩
    · exact (old h (.inr k1') k2' k3').elim
    · exact (old h' (.inl k1) k2 k3).elim
    · obtain ⟨e,rfl⟩ := S _ _ _ _ (.inr ⟨_,_,_,_,_,rfl,k1⟩) (.inr ⟨_,_,_,_,_,rfl,k1'⟩) k2 k2' (k3.trans k3'.symm)
      obtain rfl := kid_inj e
      obtain ⟨-,-,rfl,-,rfl⟩ := kid_uniq R k1 k1' (.inl rfl)
      exact ⟨rfl,rfl⟩
  dense {t₀ t h} ht h1 h0 h2 := by
    obtain ⟨H,t₁,q,a1,a2,a3⟩ := side_dense R G hp s ht (fun e => by obtain ⟨t,_⟩ := t; subst e; exact (zero_le (a := t₀)).trans_lt (not_origin h1)) h0 h2 (low_val (side_pos R hp ht s) h1)
    exact ⟨H,t₁,q,a1,a2,a3⟩
  dips {t₀ t h} ht h1 h2 h3 := by
    obtain ⟨n,ρ,L,a1,a2,a3,a4,a5⟩ := R.sides.dips b p s t₀ t hp ht h1 h h2 h3
    obtain ⟨q,b1,b2⟩ := J b p n s ρ L hp a1
    exact ⟨ρ,q,⟨⟨n,L,a1⟩,b1,b2⟩,a2,a3,a4,a5⟩
  lands {ρ q} _ h := by
    obtain ⟨⟨n,L,k⟩,h,-⟩ := h
    rcases (side_iff R hp).1 h with ⟨e,-⟩ | ⟨-,t₁,h1,h2,h3⟩
    · simp [origin] at e
    · exact ⟨t₁,h1,not_origin h2,h3⟩
end Side

/-! ### The rims -/

theorem rim_blue {p : S12.PrimaryNode} (hp : nodeAt v [] = some p) {H : ℝ} {q : ST1.Sphere} : Place v P [] none H q ↔ ∃ c ∈ Ioo (0:ℝ) 1, H = c * perimOf p ∧ P [] c = q := by
  constructor
  · rintro ⟨d,c,h,rfl⟩
    generalize hb : ([] : S12.Address) = b at h
    generalize hl : (none : At) = l at h
    cases h with
    | blue h1 h2 h3 => cases Option.some.inj (hp.symm.trans h1); exact ⟨c,⟨h2,h3⟩,rfl,rfl⟩
    | red => cases hb
    | whole => exact absurd hb.symm (kid_ne _ _)
    | born => exact absurd hb.symm (kid_ne _ _)
    | _ => cases hl
  · rintro ⟨c,hc,rfl,rfl⟩; exact ⟨_,_,.blue hp hc.1 hc.2,rfl⟩

theorem rim_red {p : S12.PrimaryNode} (hp : nodeAt v [0] = some p) {H : ℝ} {q : ST1.Sphere} : Place v P [0] none H q ↔ ∃ c ∈ Ioo (0:ℝ) 1, H = (1 - c) * perimOf p ∧ P [] c = q := by
  constructor
  · rintro ⟨d,c,h,rfl⟩
    generalize hb : ([0] : S12.Address) = b at h
    generalize hl : (none : At) = l at h
    cases h with
    | blue => cases hb
    | red h1 h2 h3 => cases Option.some.inj (hp.symm.trans h1); exact ⟨c,⟨h2,h3⟩,rfl,rfl⟩
    | whole => exact absurd hb.symm (kid_ne_red _ _)
    | born => exact absurd hb.symm (kid_ne_red _ _)
    | _ => cases hl
  · rintro ⟨c,hc,rfl,rfl⟩; exact ⟨_,_,.red hp hc.1 hc.2,rfl⟩

theorem rim_whole (R : Ready v D V) {b : S12.Address} {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {L : ℝ} (hk : Kid v b n s τ true L) {H : ℝ} {q : ST1.Sphere} :
    Place v P (kid b n) none H q ↔ ∃ c ∈ Ioo (0:ℝ) 1, H = onRing s L c ∧ P (kid b n) c = q := by
  constructor
  · rintro ⟨d,c,h,rfl⟩
    generalize hb : kid b n = b' at h
    generalize hl : (none : At) = l at h
    cases h with
    | blue => exact absurd hb (kid_ne _ _)
    | red => exact absurd hb (kid_ne_red _ _)
    | whole h1 h2 h3 =>
      obtain ⟨rfl,rfl⟩ := kid_inj2 hb
      obtain ⟨-,rfl,-,-,rfl⟩ := kid_uniq R hk h1 (.inl rfl)
      exact ⟨c,⟨h2,h3⟩,rfl,rfl⟩
    | born _ h1 =>
      obtain ⟨rfl,rfl⟩ := kid_inj2 hb
      cases (kid_uniq R hk h1 (.inl rfl)).2.2.2.1
    | _ => cases hl
  · rintro ⟨c,hc,rfl,rfl⟩; exact ⟨_,_,.whole hk hc.1 hc.2,rfl⟩

theorem rim_born (R : Ready v D V) {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {L : ℝ} (hk : Kid v b n s τ false L) {H : ℝ} {q : ST1.Sphere} :
    Place v P (kid b n) none H q ↔ ∃ K, Place v P b (some (s,(τ,false))) K q ∧ sideVal (path p) s τ < K ∧ K < valAt (path p) s (τ,false) ∧ H = onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) K := by
  constructor
  · rintro ⟨d,c,h,rfl⟩
    generalize hb : kid b n = b' at h
    generalize hl : (none : At) = l at h
    cases h with
    | blue => exact absurd hb (kid_ne _ _)
    | red => exact absurd hb (kid_ne_red _ _)
    | whole h1 h2 h3 =>
      obtain ⟨rfl,rfl⟩ := kid_inj2 hb
      cases (kid_uniq R hk h1 (.inl rfl)).2.2.2.1
    | born h0 h1 h2 h3 h4 =>
      obtain ⟨rfl,rfl⟩ := kid_inj2 hb
      obtain ⟨-,rfl,rfl,-,-⟩ := kid_uniq R hk h1 (.inl rfl)
      cases Option.some.inj (hp.symm.trans h0)
      exact ⟨_,⟨d,c,h2,rfl⟩,h3,h4,rfl⟩
    | _ => cases hl
  · rintro ⟨K,⟨d,c,h,rfl⟩,h1,h2,rfl⟩; exact ⟨d,c,.born hp hk h h1 h2,rfl⟩

/-- Every address is a root or a child. -/
theorem addr_cases (d : S12.Address) : d = [] ∨ d = [0] ∨ ∃ b n, d = kid b n := by
  induction d using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton b i _ =>
    right
    by_cases hb : b = []
    · subst hb
      cases i with
      | zero => exact .inl rfl
      | succ i => exact .inr ⟨[],i,rfl⟩
    · exact .inr ⟨b,i,by unfold kid below'; rw [ite_eq_right hb]⟩

/-- Every child is born, as a ring or as a bridge. -/
theorem kid_all (R : Ready v D V) (b : S12.Address) (n : ℕ) : ∃ s τ f, ∃ c, nodeAt v (kid b n) = some c ∧ Kid v b n s τ f (perimOf c) := by
  obtain ⟨k,τ,h⟩ := born_all R b n
  obtain ⟨c,hc,-⟩ := R.fine.live (kid b n)
  refine ⟨if k = 0 then .left else .right,τ,c.2.1,c,hc,?_,c,hc,rfl,rfl⟩
  have : ix (if k = 0 then F14.Side.left else .right) = k := by fin_cases k <;> rfl
  rw [this]; exact h

/-- **All rims are good.** -/
theorem rim_good (R : Ready v D V) (S : Sep v P) (J : Lands v P Q) (b : S12.Address) : RimGood v P b := by
  have ring0 : IsRing v [] := .inl rfl
  -- a fraction in an interval
  have frac : ∀ {L x y : ℝ}, 0 < L → 0 ≤ x → x < y → y ≤ L → ∃ c ∈ Ioo (0:ℝ) 1, x < c * L ∧ c * L < y := fun {L x y} hL h0 h1 h2 => by
    obtain ⟨r,r1,r2⟩ := exists_between h1
    refine ⟨r / L,⟨div_pos (by linarith) hL,(div_lt_one hL).2 (by linarith)⟩,?_,?_⟩ <;> rwa [div_mul_cancel₀ _ hL.ne']
  have frac' : ∀ {L x y : ℝ}, 0 < L → 0 ≤ x → x < y → y ≤ L → ∃ c ∈ Ioo (0:ℝ) 1, x < (1 - c) * L ∧ (1 - c) * L < y := fun {L x y} hL h0 h1 h2 => by
    obtain ⟨c,hc,h⟩ := frac hL h0 h1 h2
    exact ⟨1 - c,⟨by linarith [hc.2],by linarith [hc.1]⟩,by rwa [sub_sub_cancel]⟩
  induction hn : b.length using Nat.strong_induction_on generalizing b with
  | _ N ih =>
  rcases addr_cases b with rfl | rfl | ⟨b,n,rfl⟩
  · obtain ⟨p,hp,-,hL⟩ := R.fine.live []
    refine ⟨fun H H' q h h' => ?_,fun p' hp' x y h0 h1 h2 => ?_⟩
    · obtain ⟨c,hc,rfl,rfl⟩ := (rim_blue hp).1 h
      obtain ⟨c',hc',rfl,e⟩ := (rim_blue hp).1 h'
      rw [(S _ _ _ _ ring0 ring0 hc' hc e).2]
    · cases Option.some.inj (hp.symm.trans hp')
      obtain ⟨c,hc,h⟩ := frac hL h0 h1 h2
      exact ⟨_,_,(rim_blue hp).2 ⟨c,hc,rfl,rfl⟩,h⟩
  · obtain ⟨p,hp,-,hL⟩ := R.fine.live [0]
    refine ⟨fun H H' q h h' => ?_,fun p' hp' x y h0 h1 h2 => ?_⟩
    · obtain ⟨c,hc,rfl,rfl⟩ := (rim_red hp).1 h
      obtain ⟨c',hc',rfl,e⟩ := (rim_red hp).1 h'
      rw [(S _ _ _ _ ring0 ring0 hc' hc e).2]
    · cases Option.some.inj (hp.symm.trans hp')
      obtain ⟨c,hc,h⟩ := frac' hL h0 h1 h2
      exact ⟨_,_,(rim_red hp).2 ⟨c,hc,rfl,rfl⟩,h⟩
  · obtain ⟨s,τ,f,c₀,hc₀,hk⟩ := kid_all R b n
    obtain ⟨p,hp,-⟩ := R.fine.live b
    obtain ⟨f1,f2,hL,f4⟩ := kid_facts hp hk
    cases f with
    | true =>
      refine ⟨fun H H' q h h' => ?_,fun p' hp' x y h0 h1 h2 => ?_⟩
      · obtain ⟨c,hc,rfl,rfl⟩ := (rim_whole R hk).1 h
        obtain ⟨c',hc',rfl,e⟩ := (rim_whole R hk).1 h'
        rw [(S _ _ _ _ (.inr ⟨_,_,_,_,_,rfl,hk⟩) (.inr ⟨_,_,_,_,_,rfl,hk⟩) hc' hc e).2]
      · cases Option.some.inj (hc₀.symm.trans hp')
        obtain ⟨c,hc,h⟩ : ∃ c ∈ Ioo (0:ℝ) 1, x < onRing s (perimOf c₀) c ∧ onRing s (perimOf c₀) c < y := by
          cases s
          · exact frac' hL h0 h1 h2
          · exact frac hL h0 h1 h2
        exact ⟨_,_,(rim_whole R hk).2 ⟨c,hc,rfl,rfl⟩,h⟩
    | false =>
      have G := ih b.length (by rw [← hn, kid_len]; exact Nat.lt_succ_self _) b rfl
      refine ⟨fun H H' q h h' => ?_,fun p' hp' x y h0 h1 h2 => ?_⟩
      · obtain ⟨K,a1,-,-,rfl⟩ := (rim_born R hp hk).1 h
        obtain ⟨K',a1',-,-,rfl⟩ := (rim_born R hp hk).1 h'
        have no : ((τ,false) : Cut) ≠ origin := by simp [origin]
        have b1 := ((side_iff R hp).1 a1).resolve_left fun h => no h.1
        have b2 := ((side_iff R hp).1 a1').resolve_left fun h => no h.1
        rw [Left.one (side_line R S J G hp s) b1.2 b2.2]
      · cases Option.some.inj (hc₀.symm.trans hp')
        have e : valAt (path p) s (τ,false) = sideVal (path p) s τ + perimOf c₀ := by simpa [valAt] using f4
        have h3 := R.sides.pos b p s τ hp f2
        have key : ∀ x' y', sideVal (path p) s τ ≤ x' → x' < y' → y' ≤ valAt (path p) s (τ,false) → ∃ K q, Place v P b (some (s,(τ,false))) K q ∧ x' < K ∧ K < y' := fun x' y' u1 u2 u3 => by
          obtain ⟨K,t₁,q,g1,g2,g3,g4,g5⟩ := side_dense R G hp s (t := (τ,false)) f2 (fun _ => f1) (h3.le.trans u1) u2 u3
          exact ⟨K,q,(side_iff R hp).2 (.inr ⟨f2,t₁,g3,g4,g5⟩),g1,g2⟩
        cases s with
        | left =>
          obtain ⟨K,q,g1,g2,g3⟩ := key (sideVal (path p) .left τ + perimOf c₀ - y) (sideVal (path p) .left τ + perimOf c₀ - x) (by linarith) (by linarith) (by linarith)
          refine ⟨_,q,(rim_born R hp hk).2 ⟨K,g1,by linarith,by linarith,rfl⟩,?_,?_⟩ <;> simp only [onKid, e] <;> linarith
        | right =>
          obtain ⟨K,q,g1,g2,g3⟩ := key (sideVal (path p) .right τ + x) (sideVal (path p) .right τ + y) (by linarith) (by linarith) (by linarith)
          refine ⟨_,q,(rim_born R hp hk).2 ⟨K,g1,by linarith,by linarith,rfl⟩,?_,?_⟩ <;> simp only [onKid] <;> linarith

end CriticalFK.P2190
