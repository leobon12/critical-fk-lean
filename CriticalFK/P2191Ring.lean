import CriticalFK.P2191Twin

/-! P2191, part 4: ends of slices on a side and on the rim of a ring (`slice_sep`, `ring_sep`), the rim behind a bridge (`born_sep`), the source (`source_sep`), and the minima at the start. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2191
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

/-- Fractions of partner rings which cut them in the same way. -/
structure Frac (X : Duo) (d d' : S12.Address) (c c' : ℝ) : Prop where
  low : 0 ≤ c
  high : c ≤ 1
  low' : 0 ≤ c'
  high' : c' ≤ 1
  sep : ∀ x x', X.R d x d' x' → (x < c → x' ≤ c') ∧ (x' < c' → x ≤ c)
  own : ∀ e x e' x', X.R e x e' x' → (e = d ↔ e' = d')

theorem Frac.swap {X : Duo} {d d' c c'} (h : Frac X d d' c c') : Frac X.swap d' d c' c :=
  ⟨h.low',h.high',h.low,h.high,fun x x' k => (h.sep x' x k).symm,fun e x e' x' k => (h.own e' x' e x k).symm⟩

variable {X : Duo}

theorem Frac.ge {d d' c c' x x'} (h : Frac X d d' c c') (k : X.R d x d' x') (h1 : c < x) : c' ≤ x' := not_lt.1 fun h2 => absurd ((h.sep _ _ k).2 h2) (not_le.2 h1)

theorem cut_ne (τ : ℝ≥0) : ((τ,false) : Cut) ≠ origin := fun h => by simp [origin] at h

section
variable {v : SurfaceInput} (F : TreeFine v) {b p} (hp : nodeAt v b = some p) {n s τ L} (hk : Kid v b n s τ true L)
include F hp hk

/-- The new places at a ring. -/
theorem ring_at {K c} (h : Here v b (some (s,(τ,true))) K (kid b n) c) : K = sideVal (path p) s τ - c * L := by
  rcases source_of h s _ rfl p hp (kid_jump hp hk).2.1 with ⟨r,h1,-⟩ | ⟨n',τ',L',h1,h2,h3,-⟩
  · exact (rim_own h1).elim
  · obtain rfl := kid_inj h2
    obtain ⟨rfl,-,rfl⟩ := kid_unique F hk h1
    exact h3

/-- The other places at a ring are below it. -/
theorem old_at {K d c} (h : Here v b (some (s,(τ,true))) K d c) (hd : d ≠ kid b n) : K < sideVal (path p) s τ - L := by
  obtain ⟨k1,k2,-,k4⟩ := kid_jump hp hk
  simp only [ite_true] at k4
  have low : ∀ {a : Cut}, Le a (τ,false) → lowLim (path p) s a (τ,true) ≤ sideVal (path p) s τ - L := fun {a} ha => by
    have := (low_left (path p) s ha (le_half' τ)).trans (low_le_val _ _ ha fun _ => k1)
    linarith
  rcases source_of h s _ rfl p hp k2 with ⟨r,-,-,-,h1⟩ | ⟨n',τ',L',h1,h2,-,h3,h4⟩
  · rcases h1 with h1 | h1
    · exact absurd (congrArg Prod.fst h1) k1.ne'
    · exact h1.trans_le (low (.inl k1))
  · refine h4.trans_le (low ?_)
    rcases h3 with h3 | ⟨h3,-⟩
    · exact .inl h3
    · obtain rfl : τ' = τ := h3
      exact absurd (h2.trans (by rw [F.apart _ _ _ _ _ _ h1.1 hk.1])) hd
end

variable (Z : Twin X)
include Z

theorem slice_half {n n' s τ L L' c c'} (hk : Kid X.v X.b n s τ true L) (hk' : Kid X.v' X.b' n' s (X.T τ) true L') (hf : Frac X (kid X.b n) (kid X.b' n') c c') {K K'}
    (hh : Same X (some (s,(τ,true))) K K') (hl : K < sideVal (path X.p) s τ - c * L) : K' ≤ sideVal (path X.p') s (X.T τ) - c' * L' := by
  obtain ⟨d,x,d',x',hR,h1,h2⟩ := hh
  have L0 := (kid_jump Z.node hk).2.2.1
  have L0' := (kid_jump Z.node' hk').2.2.1
  by_cases hd : d = kid X.b n
  · obtain rfl := (hf.own _ _ _ _ hR).1 hd
    subst hd
    rw [ring_at Z.fine Z.node hk h1] at hl
    rw [ring_at Z.fine' Z.node' hk' h2]
    have := hf.ge hR (lt_of_mul_lt_mul_right (by linarith) L0.le)
    nlinarith
  · have := old_at Z.fine' Z.node' hk' h2 fun h => hd ((hf.own _ _ _ _ hR).2 h)
    nlinarith [hf.high']

/-- **The end of a slice**, on the side where the ring is born. -/
theorem slice_sep {n n' s τ L L' c c'} (hk : Kid X.v X.b n s τ true L) (hk' : Kid X.v' X.b' n' s (X.T τ) true L') (hf : Frac X (kid X.b n) (kid X.b' n') c c') :
    Sep X (some (s,(τ,true))) (sideVal (path X.p) s τ - c * L) (sideVal (path X.p') s (X.T τ) - c' * L') := by
  refine sep_half (fun K K' hh hl => slice_half Z hk hk' hf hh hl) fun K K' hh hl => ?_
  have e : X.swap.T (X.T τ) = τ := X.T.symm_apply_apply τ
  have := slice_half (X := X.swap) Z.swap (s := s) hk' (by rw [e]; exact hk) hf.swap hh hl
  rwa [e] at this

omit Z in
/-- **A point of a ring**, on a rim which is this ring. -/
theorem ring_sep {s L L' d d' c c'} (hL : 0 < L) (hL' : 0 < L') (h : ∀ K e x, Here X.v X.b none K e x → e = d ∧ K = onRing s L x) (h' : ∀ K e x, Here X.v' X.b' none K e x → e = d' ∧ K = onRing s L' x)
    (hf : Frac X d d' c c') : Sep X none (onRing s L c) (onRing s L' c') := by
  rintro K K' ⟨e,x,e',x',hR,h1,h2⟩
  obtain ⟨rfl,rfl⟩ := h _ _ _ h1
  obtain ⟨rfl,rfl⟩ := h' _ _ _ h2
  have a := hf.sep _ _ hR
  have b := hf.ge hR
  have b' := hf.swap.ge hR
  cases s <;> simp only [onRing] <;> constructor <;> intro hl
  · have := b (by linarith [lt_of_mul_lt_mul_right hl hL.le]); nlinarith
  · have := b' (by linarith [lt_of_mul_lt_mul_right hl hL'.le]); nlinarith
  · have := a.1 (lt_of_mul_lt_mul_right hl hL.le); nlinarith
  · have := a.2 (lt_of_mul_lt_mul_right hl hL'.le); nlinarith

/-- The rim inside a ring is the ring. -/
theorem whole_rim {a n s τ L} (hb : X.b = kid a n) (hk : Kid X.v a n s τ true L) : ∀ K d x, Here X.v X.b none K d x → d = kid a n ∧ K = onRing s L x := by
  intro K d x h
  have hd : d = kid a n := by
    rw [hb] at h
    generalize hl : (none : At) = l at h
    generalize hc : kid a n = c at h
    cases h with
    | blue => exact absurd hc (P1553.kid_ne _ _)
    | red => exact absurd hc (kid_red _ _)
    | whole => rfl
    | born _ hk' =>
      obtain ⟨rfl,rfl⟩ := kid_both hc
      cases (kid_unique Z.fine hk hk').2.1
    | start => cases hl
    | ring => cases hl
    | stay => cases hl
  subst hd
  obtain ⟨-,d',c',hR,-⟩ := Z.there _ _ _ _ h
  exact ⟨rfl,rim_once Z.swap (X := X.swap) hR h (by
    show Here X.v X.b none _ _ _
    rw [hb]; exact .whole hk (here_frac h).1 (here_frac h).2)⟩

/-- It is enough to look at a dense set of places. -/
theorem sep_dense {V W} (h0 : 0 ≤ V) (h1 : V ≤ perimOf X.p) (h : ∀ h h', 0 ≤ h → h < h' → h' ≤ perimOf X.p → ∃ H ∈ Ioo h h', ∃ H', Same X none H H' ∧ (H < V → H' ≤ W) ∧ (V < H → W ≤ H')) : Sep X none V W := by
  intro K K' hh
  obtain ⟨d,x,d',x',hR,k1,k2⟩ := id hh
  have r := here_range Z.fine Z.sides k1 _ Z.node trivial
  constructor
  · intro hl
    obtain ⟨H,⟨a1,a2⟩,H',s,b1,-⟩ := h K V r.1.le hl h1
    exact ((Z.order _ _ _ _ _ hh s).1 a1).le.trans (b1 a2)
  · intro hl
    by_contra hc
    obtain ⟨H,⟨a1,a2⟩,H',s,-,b1⟩ := h V K h0 (not_le.1 hc) r.2.le
    exact absurd ((b1 a1).trans_lt ((Z.order _ _ _ _ _ s hh).1 a2)) hl.not_gt

theorem dense_at (s : F14.Side) {t : Cut} (ht : (t.1 : ℝ≥0∞) < lifeOf X.p) (hg : Good t) : Dense X.v X.b X.p (some (s,t)) := dense_side Z.fine Z.sides Z.node Z.dense s t ⟨ht,hg⟩

theorem le_of {l V W V' W'} (hd : Dense X.v X.b X.p l) (h : Sep X l V W) (h' : Sep X l V' W') (h0 : 0 ≤ V') (h2 : V ≤ lenAt X.p l) (hW : W ≤ W') : V ≤ V' :=
  not_lt.1 fun h1 => absurd (lt_of Z hd h' h h0 h1 h2) hW.not_gt

/-- The height after a jump down, seen before the jump. -/
theorem jump_sep {n n' s τ L L'} (hk : Kid X.v X.b n s τ false L) (hk' : Kid X.v' X.b' n' s (X.T τ) false L') :
    Sep X (some (s,(τ,false))) (sideVal (path X.p) s τ) (sideVal (path X.p') s (X.T τ)) := by
  obtain ⟨k1,k2,k3,k4⟩ := kid_jump Z.node hk
  obtain ⟨k1',k2',k3',k4'⟩ := kid_jump Z.node' hk'
  simp only [Bool.false_eq_true, ite_false] at k4 k4'
  have := low_sep' Z (s := s) (le_refl' (τ,false)) (le_half' τ) (fun _ => k1) (fun h => k1.ne' (congrArg Prod.fst h)) k2 k2'
  rwa [low_jump _ _ (by linarith), show sh X.T (τ,false) = (X.T τ,false) from rfl, show sh X.T (τ,true) = (X.T τ,true) from rfl, low_jump _ _ (by linarith)] at this

/-- **A cut of a side just before a bridge**, seen on the rim of the disk behind it. -/
theorem born_sep {n n' s τ L L' q q' T V W} (hk : Kid X.v X.b n s τ false L) (hk' : Kid X.v' X.b' n' s (X.T τ) false L') (Y : Twin ⟨X.v,X.v',kid X.b n,kid X.b' n',q,q',T,X.R⟩)
    (h : Sep X (some (s,(τ,false))) V W) (h0 : sideVal (path X.p) s τ ≤ V) (h1 : V ≤ valAt (path X.p) s (τ,false)) :
    Sep ⟨X.v,X.v',kid X.b n,kid X.b' n',q,q',T,X.R⟩ none (onKid s (valAt (path X.p) s (τ,false)) (sideVal (path X.p) s τ) V)
      (onKid s (valAt (path X.p') s (X.T τ,false)) (sideVal (path X.p') s (X.T τ)) W) := by
  obtain ⟨k1,k2,k3,k4⟩ := kid_jump Z.node hk
  obtain ⟨k1',k2',k3',k4'⟩ := kid_jump Z.node' hk'
  simp only [Bool.false_eq_true, ite_false] at k4 k4'
  have hq : perimOf q = L := by
    obtain ⟨-,c,e1,-,e3⟩ := hk
    cases Option.some.inj (Y.node.symm.trans e1); exact e3
  have hs := dense_at Z s (t := (τ,false)) k2 fun _ => k1
  have hB := (Z.sides.pos _ _ s _ Z.node k2).le
  have hA := val_le_len Z.sides Z.fine Z.node s (τ,false)
  refine sep_dense Y (by cases s <;> simp only [onKid] <;> linarith) (by show _ ≤ perimOf q; cases s <;> simp only [onKid] <;> linarith) fun h₁ h₂ g0 g1 g2 => ?_
  obtain ⟨k,k',q1,q2,q3,q4⟩ := kid_piece (s := s) (A := valAt (path X.p) s (τ,false)) (B := sideVal (path X.p) s τ) g0 g1 (by have : h₂ ≤ perimOf q := g2; linarith)
  obtain ⟨H,⟨a1,a2⟩,d,c,hH⟩ := hs k k' (hB.trans q1) q2 (q3.trans hA)
  obtain ⟨H₀,⟨b1,b2⟩,d₀,c₀,hH₀⟩ := hs k H (hB.trans q1) a1 (a2.le.trans (q3.trans hA))
  obtain ⟨H',d',c',hR,hH'⟩ := Z.there _ _ _ _ hH
  obtain ⟨H₀',d₀',c₀',hR₀,hH₀'⟩ := Z.there _ _ _ _ hH₀
  have S : Same X _ H H' := ⟨_,_,_,_,hR,hH,hH'⟩
  have S₀ : Same X _ H₀ H₀' := ⟨_,_,_,_,hR₀,hH₀,hH₀'⟩
  have lo : sideVal (path X.p') s (X.T τ) < H' := by
    have := not_lt.1 fun hc => absurd ((jump_sep Z hk hk' _ _ S₀).2 hc) (not_le.2 (q1.trans_lt b1))
    exact this.trans_lt ((Z.order _ _ _ _ _ S₀ S).1 b2)
  have hi : H' < valAt (path X.p') s (X.T τ,false) := by
    have := (here_range Z.fine' Z.sides' hH' _ Z.node' ⟨k2',fun _ => k1'⟩).2
    rwa [show shift X.T (some (s,(τ,false))) = some (s,(X.T τ,false)) from rfl, lenAt, ite_eq_right (cut_ne _)] at this
  refine ⟨_,q4 H ⟨a1,a2⟩,_,⟨d,c,d',c',hR,.born Z.node hk hH (q1.trans_lt a1) (a2.trans_le q3),.born Z.node' hk' hH' lo hi⟩,?_⟩
  have m1 := (h _ _ S).1
  have m2 : V < H → W ≤ H' := fun hl => not_lt.1 fun hc => absurd ((h _ _ S).2 hc) (not_le.2 hl)
  cases s <;> simp only [onKid] <;> constructor <;> intro hl
  · linarith [m2 (by linarith)]
  · linarith [m1 (by linarith)]
  · linarith [m1 (by linarith)]
  · linarith [m2 (by linarith)]

/-! ### The source -/

omit Z in
/-- The source divides the rim into the two sides. -/
theorem fall_source {v : SurfaceInput} (F : TreeFine v) (S : Sides v) {b p} (hp : nodeAt v b = some p) (h0 : 0 ≤ srcOf p) (h1 : srcOf p < perimOf p) (s : F14.Side) :
    srcOf p ≠ aimOf p ∧ fall s (perimOf p) (aimOf p) (srcOf p) = sideVal (path p) s 0 := by
  obtain ⟨l0,r0,-⟩ := perim_two S F hp
  have hP := (aim_range F hp).2.2
  have e := perim_eq p
  set l := sideVal (path p) .left 0
  set r := sideVal (path p) .right 0
  have s0 : 0 ≤ sourceOf p := nonneg_of_mul_nonneg_left h0 hP
  have s1 : sourceOf p < 1 := by
    have : sourceOf p * perimOf p < 1 * perimOf p := by rw [one_mul]; exact h1
    exact lt_of_mul_lt_mul_right this hP.le
  have ed : l / perimOf p * perimOf p = l := div_mul_cancel₀ _ hP.ne'
  have a0 : 0 < l / perimOf p := div_pos l0 hP
  have a1 : l / perimOf p < 1 := (div_lt_one hP).2 (by linarith)
  have ha : aimOf p = srcOf p + l ∨ aimOf p = srcOf p + l - perimOf p := by
    unfold aimOf srcOf
    rw [show sideOf p 0 0 = l from rfl]
    rcases lt_or_ge (sourceOf p + l / perimOf p) 1 with h | h
    · left; rw [Int.fract_eq_self.2 ⟨by linarith,h⟩, add_mul, ed]
    · right
      rw [show Int.fract (sourceOf p + l / perimOf p) = sourceOf p + l / perimOf p - 1 from Int.fract_eq_iff.2 ⟨by linarith,by linarith,1,by push_cast; ring⟩, sub_mul, add_mul, ed, one_mul]
  rcases ha with ha | ha
  · have h2 : srcOf p < aimOf p := by linarith
    refine ⟨h2.ne,?_⟩
    cases s <;> simp only [fall, fallLeft, fallRight, h2, h2.not_gt, ite_true, ite_false] <;> simp only [ha, e] <;> ring
  · have h2 : aimOf p < srcOf p := by linarith
    refine ⟨h2.ne',?_⟩
    cases s <;> simp only [fall, fallLeft, fallRight, h2, h2.not_gt, ite_true, ite_false] <;> simp only [ha, e] <;> ring

/-- What `Twinned.source` says. -/
def Source (X : Duo) : Prop := (srcOf X.p = 0 ∧ srcOf X.p' = 0) ∨ Same X none (srcOf X.p) (srcOf X.p')

theorem source_sep (h : Source X) : Sep X none (srcOf X.p) (srcOf X.p') ∧ (0 ≤ srcOf X.p ∧ srcOf X.p < perimOf X.p) ∧ 0 ≤ srcOf X.p' ∧ srcOf X.p' < perimOf X.p' := by
  rcases h with ⟨h,h'⟩ | h
  · rw [h,h']
    refine ⟨?_,⟨le_rfl,(aim_range Z.fine Z.node).2.2⟩,le_rfl,(aim_range Z.fine' Z.node').2.2⟩
    rintro K K' ⟨d,c,d',c',-,h1,h2⟩
    exact ⟨fun hl => absurd hl (here_range Z.fine Z.sides h1 _ Z.node trivial).1.not_gt,fun hl => absurd hl (here_range Z.fine' Z.sides' h2 _ Z.node' trivial).1.not_gt⟩
  · have hs := same_sep Z h
    obtain ⟨d,c,d',c',-,h1,h2⟩ := h
    have a := here_range Z.fine Z.sides h1 _ Z.node trivial
    have b := here_range Z.fine' Z.sides' h2 _ Z.node' trivial
    exact ⟨hs,⟨a.1.le,a.2⟩,b.1.le,b.2⟩

/-- **Minima between two cuts**, seen at a cut between them. -/
theorem low_sep (h : Source X) {s} {a e t : Cut} (h1 : Le a e) (h2 : Le e t) (ga : Good a) (ht : (t.1 : ℝ≥0∞) < lifeOf X.p) (ht' : ((sh X.T t).1 : ℝ≥0∞) < lifeOf X.p') :
    Sep X (some (s,e)) (lowLim (path X.p) s a t) (lowLim (path X.p') s (sh X.T a) (sh X.T t)) := by
  by_cases h0 : t = origin
  · subst h0
    obtain rfl := le_origin (good_mono ga h1) h2
    obtain rfl := le_origin ga h1
    obtain ⟨k,⟨k1,k2⟩,k3,k4⟩ := source_sep Z h
    obtain ⟨-,a2⟩ := fall_source Z.fine Z.sides Z.node k1 k2 s
    obtain ⟨b1,b2⟩ := fall_source Z.fine' Z.sides' Z.node' k3 k4 s
    have := fall_sep Z s k k1 k2.le k3 k4.le b1
    rwa [sh_origin, show origin = ((0:ℝ≥0),true) from rfl, low_self, low_self, ← a2, ← b2]
  · exact low_sep' Z h1 h2 ga h0 ht ht'

end CriticalFK.P2191
