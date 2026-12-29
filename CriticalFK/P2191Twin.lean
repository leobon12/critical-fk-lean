import CriticalFK.P2191Dense

/-! P2191, part 3: two callers whose places correspond (`Twin`, symmetric), and places which separate the correspondence (`Sep`): minima, places at the start, ends of slices, rims of the children. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2191
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

/-- Two callers, their nodes, the change of time, and a relation of ring points. -/
structure Duo where
  v : SurfaceInput
  v' : SurfaceInput
  b : S12.Address
  b' : S12.Address
  p : S12.PrimaryNode
  p' : S12.PrimaryNode
  T : ℝ≥0 ≃o ℝ≥0
  R : S12.Address → ℝ → S12.Address → ℝ → Prop

def Duo.swap (X : Duo) : Duo := ⟨X.v',X.v,X.b',X.b,X.p',X.p,X.T.symm,fun d c d' c' => X.R d' c' d c⟩

/-- A cut in the clock of the partner. -/
def sh (T : ℝ≥0 ≃o ℝ≥0) (t : Cut) : Cut := (T t.1,t.2)

theorem sh_symm (T : ℝ≥0 ≃o ℝ≥0) (t : Cut) : sh T.symm (sh T t) = t := by simp [sh]
theorem shift_symm (T : ℝ≥0 ≃o ℝ≥0) (l : At) : shift T.symm (shift T l) = l := by cases l <;> simp [shift]
theorem shift_symm' (T : ℝ≥0 ≃o ℝ≥0) (l : At) : shift T (shift T.symm l) = l := by cases l <;> simp [shift]
theorem sh_origin (T : ℝ≥0 ≃o ℝ≥0) : sh T origin = origin := Prod.ext (map_bot T) rfl
theorem sh_good {T : ℝ≥0 ≃o ℝ≥0} {t : Cut} (h : Good t) : Good (sh T t) := fun e => lt_of_le_of_lt zero_le (T.strictMono (h e))
theorem sh_le {T : ℝ≥0 ≃o ℝ≥0} {t t' : Cut} (h : Le t t') : Le (sh T t) (sh T t') :=
  h.imp (fun h => T.strictMono h) fun h => ⟨congrArg T h.1,h.2⟩
theorem sh_ne {T : ℝ≥0 ≃o ℝ≥0} {t : Cut} (h : t ≠ origin) : sh T t ≠ origin := fun e => h (by rw [← sh_symm T t, e, sh_origin])

/-- The place H of the first caller and the place H' of the second are the same ring point. -/
def Same (X : Duo) (l : At) (H H' : ℝ) : Prop := ∃ d c d' c', X.R d c d' c' ∧ Here X.v X.b l H d c ∧ Here X.v' X.b' (shift X.T l) H' d' c'

/-- **The two callers have the same places in the same order.** -/
structure Twin (X : Duo) : Prop where
  fine : TreeFine X.v
  fine' : TreeFine X.v'
  sides : Sides X.v
  sides' : Sides X.v'
  node : nodeAt X.v X.b = some X.p
  node' : nodeAt X.v' X.b' = some X.p'
  there : ∀ l H d c, Here X.v X.b l H d c → ∃ H' d' c', X.R d c d' c' ∧ Here X.v' X.b' (shift X.T l) H' d' c'
  back : ∀ l H' d' c', Here X.v' X.b' (shift X.T l) H' d' c' → ∃ H d c, X.R d c d' c' ∧ Here X.v X.b l H d c
  order : ∀ l H₁ H₁' H₂ H₂', Same X l H₁ H₁' → Same X l H₂ H₂' → (H₁ < H₂ ↔ H₁' < H₂')
  fn : ∀ d c d₁ c₁ d₂ c₂, X.R d c d₁ c₁ → X.R d c d₂ c₂ → d₁ = d₂ ∧ c₁ = c₂
  inj : ∀ d c d₁ c₁ d₂ c₂, X.R d₁ c₁ d c → X.R d₂ c₂ d c → d₁ = d₂ ∧ c₁ = c₂
  aim : Same X none (aimOf X.p) (aimOf X.p')
  dense : Dense X.v X.b X.p none
  dense' : Dense X.v' X.b' X.p' none

theorem same_swap {X : Duo} {l H H'} (h : Same X l H H') : Same X.swap (shift X.T l) H' H := by
  obtain ⟨d,c,d',c',h1,h2,h3⟩ := h
  exact ⟨d',c',d,c,h1,h3,by show Here X.v X.b (shift X.T.symm _) H d c; rwa [shift_symm]⟩

theorem same_swap' {X : Duo} {l H H'} (h : Same X.swap (shift X.T l) H' H) : Same X l H H' := by
  have := same_swap h
  rwa [show shift X.swap.T (shift X.T l) = l from shift_symm _ _] at this

theorem Twin.swap {X : Duo} (h : Twin X) : Twin X.swap where
  fine := h.fine'
  fine' := h.fine
  sides := h.sides'
  sides' := h.sides
  node := h.node'
  node' := h.node
  there l H d c hh := by
    obtain ⟨H',d',c',h1,h2⟩ := h.back (shift X.T.symm l) H d c (by rw [shift_symm']; exact hh)
    exact ⟨H',d',c',h1,h2⟩
  back l H' d' c' hh := by
    obtain ⟨H,d,c,h1,h2⟩ := h.there (shift X.T.symm l) H' d' c' hh
    rw [shift_symm'] at h2
    exact ⟨H,d,c,h1,h2⟩
  order l H₁ H₁' H₂ H₂' h1 h2 := (h.order (shift X.T.symm l) H₁' H₁ H₂' H₂ (same_swap h1) (same_swap h2)).symm
  fn d c d₁ c₁ d₂ c₂ h1 h2 := h.inj d c d₁ c₁ d₂ c₂ h1 h2
  inj d c d₁ c₁ d₂ c₂ h1 h2 := h.fn d c d₁ c₁ d₂ c₂ h1 h2
  aim := same_swap h.aim
  dense := h.dense'
  dense' := h.dense

/-- **V and W cut the places in the same way**: no partners lie strictly on different sides. -/
def Sep (X : Duo) (l : At) (V W : ℝ) : Prop := ∀ H H', Same X l H H' → (H < V → H' ≤ W) ∧ (H' < W → H ≤ V)

theorem sep_swap {X : Duo} {l V W} (h : Sep X l V W) : Sep X.swap (shift X.T l) W V := fun H' H hh => (h H H' (same_swap' hh)).symm

theorem sep_half {X : Duo} {l V W} (h : ∀ H H', Same X l H H' → H < V → H' ≤ W) (h' : ∀ H H', Same X.swap (shift X.T l) H H' → H < W → H' ≤ V) : Sep X l V W :=
  fun _ _ hh => ⟨h _ _ hh,h' _ _ (same_swap hh)⟩

variable {X : Duo} (Z : Twin X)
include Z

theorem same_sep {l V W} (h : Same X l V W) : Sep X l V W := fun _ _ hh => ⟨fun h1 => ((Z.order _ _ _ _ _ hh h).1 h1).le,fun h1 => ((Z.order _ _ _ _ _ hh h).2 h1).le⟩

/-- **The order of two cuts.** -/
theorem lt_of {l V W V' W'} (hd : Dense X.v X.b X.p l) (h : Sep X l V W) (h' : Sep X l V' W') (h0 : 0 ≤ V) (h1 : V < V') (h2 : V' ≤ lenAt X.p l) : W < W' := by
  obtain ⟨H,⟨a1,a2⟩,d,c,k⟩ := hd V V' h0 h1 h2
  obtain ⟨H₁,⟨b1,b2⟩,d₁,c₁,k₁⟩ := hd V H h0 a1 (a2.le.trans h2)
  obtain ⟨K,e,x,m1,m2⟩ := Z.there _ _ _ _ k
  obtain ⟨K₁,e₁,x₁,n1,n2⟩ := Z.there _ _ _ _ k₁
  have s : Same X l H K := ⟨_,_,_,_,m1,k,m2⟩
  have s₁ : Same X l H₁ K₁ := ⟨_,_,_,_,n1,k₁,n2⟩
  have q1 : K₁ < K := (Z.order _ _ _ _ _ s₁ s).1 b2
  have q2 : W ≤ K₁ := not_lt.1 fun hh => absurd ((h _ _ s₁).2 hh) (not_le.2 b1)
  exact (q2.trans_lt q1).trans_le ((h' _ _ s).1 a2)

/-- The point of the rim of the second caller is unique. -/
theorem rim_once {d c d' c' r r'} (hR : X.R d c d' c') (h : Here X.v' X.b' none r d' c') (h' : Here X.v' X.b' none r' d' c') : r = r' := by
  obtain ⟨r₀,d₀,c₀,k1,k2⟩ := Z.back none r d' c' h
  have s : Same X none r₀ r := ⟨_,_,_,_,k1,k2,h⟩
  have s' : Same X none r₀ r' := ⟨_,_,_,_,k1,k2,h'⟩
  have a1 := Z.order _ _ _ _ _ s s'
  have a2 := Z.order _ _ _ _ _ s' s
  simp only [lt_irrefl, false_iff, not_lt] at a1 a2
  exact le_antisymm a2 a1

/-- **A place which is there at another cut in x is there in y, at the same height.** -/
theorem move {s a t H H₁ d c d' c'} (hR : X.R d c d' c') (h : Here X.v' X.b' (some (s,sh X.T a)) H d' c') (h' : Here X.v X.b (some (s,t)) H₁ d c)
    (ha : ((sh X.T a).1 : ℝ≥0∞) < lifeOf X.p') (ht : ((sh X.T t).1 : ℝ≥0∞) < lifeOf X.p') : Here X.v' X.b' (some (s,sh X.T t)) H d' c' := by
  obtain ⟨H',d₁,c₁,k1,k2⟩ := Z.there _ _ _ _ h'
  obtain ⟨rfl,rfl⟩ := Z.fn _ _ _ _ _ _ hR k1
  rw [height Z.fine' Z.node' h k2 ha ht fun r r' => rim_once Z hR]
  exact k2

theorem low_half {s} {a e t : Cut} (h1 : Le a e) (h2 : Le e t) (ga : Good a) (h0 : t ≠ origin) (ht : (t.1 : ℝ≥0∞) < lifeOf X.p) (ht' : ((sh X.T t).1 : ℝ≥0∞) < lifeOf X.p') {H H'}
    (hh : Same X (some (s,e)) H H') (hl : H < lowLim (path X.p) s a t) : H' ≤ lowLim (path X.p') s (sh X.T a) (sh X.T t) := by
  obtain ⟨d,c,d',c',hR,k1,k2⟩ := hh
  have ge := good_mono ga h1
  have he : (e.1 : ℝ≥0∞) < lifeOf X.p := lt_of_le_of_lt (by exact_mod_cast le_fst' h2) ht
  have he' : ((sh X.T e).1 : ℝ≥0∞) < lifeOf X.p' := lt_of_le_of_lt (by exact_mod_cast le_fst' (sh_le h2)) ht'
  have ha' : ((sh X.T a).1 : ℝ≥0∞) < lifeOf X.p' := lt_of_le_of_lt (by exact_mod_cast le_fst' (sh_le (le_trans' h1 h2))) ht'
  have m1 : Here X.v X.b (some (s,t)) H d c := .stay Z.node k1 h2 ht (hl.trans_le (low_right _ _ h1 h2 ge))
  have m2 : Here X.v X.b (some (s,a)) H d c := P2191.back Z.node k1 he h1 ga (hl.trans_le (low_left _ _ h1 h2))
  exact (between Z.fine' Z.node' (move Z hR k2 m1 he' ht') (move Z hR k2 m2 he' ha') ht' (sh_le (le_trans' h1 h2)) (sh_ne h0)).le

/-- **Minima between two cuts**, seen at a cut between them; not at the start alone. -/
theorem low_sep' {s} {a e t : Cut} (h1 : Le a e) (h2 : Le e t) (ga : Good a) (h0 : t ≠ origin) (ht : (t.1 : ℝ≥0∞) < lifeOf X.p) (ht' : ((sh X.T t).1 : ℝ≥0∞) < lifeOf X.p') :
    Sep X (some (s,e)) (lowLim (path X.p) s a t) (lowLim (path X.p') s (sh X.T a) (sh X.T t)) := by
  refine sep_half (fun H H' hh hl => low_half Z h1 h2 ga h0 ht ht' hh hl) fun H H' hh hl => ?_
  have := low_half (X := X.swap) Z.swap (s := s) (a := sh X.T a) (e := sh X.T e) (t := sh X.T t) (sh_le h1) (sh_le h2) (sh_good ga) (sh_ne h0) ht'
    (by show ((sh X.T.symm (sh X.T t)).1 : ℝ≥0∞) < _; rw [sh_symm]; exact ht) hh hl
  rwa [show sh X.swap.T (sh X.T a) = a from sh_symm _ _, show sh X.swap.T (sh X.T t) = t from sh_symm _ _] at this

/-! ### The start -/

omit Z in
theorem fall_mono {s L L' T T' y y' r r'} (h1 : y < T ↔ y' < T') (h2 : r < T ↔ r' < T') (n1 : y ≠ T) (n2 : y' ≠ T') (n3 : r ≠ T) (n4 : r' ≠ T') (a : r < y → r' ≤ y') (b : r' < y' → r ≤ y)
    (e1 : 0 ≤ y) (e2 : y ≤ L) (e1' : 0 ≤ y') (e2' : y' ≤ L') (k1 : 0 < r) (k2 : r < L) (k1' : 0 < r') (k2' : r' < L') (h : fall s L T r < fall s L T y) : fall s L' T' r' ≤ fall s L' T' y' := by
  have a' : y' < r' → y ≤ r := fun h => not_lt.1 fun h' => absurd (a h') (not_le.2 h)
  have b' : y < r → y' ≤ r' := fun h => not_lt.1 fun h' => absurd (b h') (not_le.2 h)
  rcases lt_or_gt_of_ne n1 with c | c <;> rcases lt_or_gt_of_ne n3 with d | d
  · have c' := h1.1 c; have d' := h2.1 d
    cases s <;> simp only [fall, fallLeft, fallRight, c, c', d, d', c.not_gt, c'.not_gt, d.not_gt, d'.not_gt, ite_true, ite_false] at h ⊢
    · linarith [b' (by linarith)]
    · linarith [a (by linarith)]
  · have c' := h1.1 c; have d' : T' < r' := lt_of_le_of_ne (not_lt.1 fun h => d.not_gt (h2.2 h)) n4.symm
    cases s <;> simp only [fall, fallLeft, fallRight, c, c', d, d', c.not_gt, c'.not_gt, d.not_gt, d'.not_gt, ite_true, ite_false] at h ⊢ <;> linarith
  · have c' : T' < y' := lt_of_le_of_ne (not_lt.1 fun h => c.not_gt (h1.2 h)) n2.symm; have d' := h2.1 d
    cases s <;> simp only [fall, fallLeft, fallRight, c, c', d, d', c.not_gt, c'.not_gt, d.not_gt, d'.not_gt, ite_true, ite_false] at h ⊢ <;> linarith
  · have c' : T' < y' := lt_of_le_of_ne (not_lt.1 fun h => c.not_gt (h1.2 h)) n2.symm; have d' : T' < r' := lt_of_le_of_ne (not_lt.1 fun h => d.not_gt (h2.2 h)) n4.symm
    cases s <;> simp only [fall, fallLeft, fallRight, c, c', d, d', c.not_gt, c'.not_gt, d.not_gt, d'.not_gt, ite_true, ite_false] at h ⊢
    · linarith [b' (by linarith)]
    · linarith [a (by linarith)]

theorem aim_pos : 0 < aimOf X.p ∧ 0 < aimOf X.p' ∧ aimOf X.p < perimOf X.p ∧ aimOf X.p' < perimOf X.p' := by
  obtain ⟨d,c,d',c',-,h1,h2⟩ := Z.aim
  have a := here_range Z.fine Z.sides h1 _ Z.node trivial
  have b := here_range Z.fine' Z.sides' h2 _ Z.node' trivial
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem aim_iff {y y'} (h : Sep X none y y') (e1' : 0 ≤ y') (e2' : y' ≤ perimOf X.p') (n : y' ≠ aimOf X.p') : y ≠ aimOf X.p ∧ (y < aimOf X.p ↔ y' < aimOf X.p') := by
  obtain ⟨a1,a2,a3,a4⟩ := aim_pos Z
  have k := same_sep Z Z.aim
  have ks : Sep X.swap none (aimOf X.p') (aimOf X.p) := sep_swap k
  have hs : Sep X.swap none y' y := sep_swap h
  rcases lt_or_gt_of_ne n with n | n
  · have := lt_of Z.swap Z.dense' hs ks e1' n a4.le
    exact ⟨this.ne,iff_of_true this n⟩
  · have := lt_of Z.swap Z.dense' ks hs a2.le n e2'
    exact ⟨this.ne',iff_of_false this.not_gt n.not_gt⟩

/-- A place at the start comes from the rim. -/
theorem from_rim {s K K'} (h : Same X (some (s,origin)) K K') : ∃ r r', Same X none r r' ∧ r ≠ aimOf X.p ∧ r' ≠ aimOf X.p' ∧ K = fall s (perimOf X.p) (aimOf X.p) r ∧ K' = fall s (perimOf X.p') (aimOf X.p') r' := by
  have key : ∀ {v : SurfaceInput} {b p d c K}, TreeFine v → Sides v → nodeAt v b = some p → Here v b (some (s,origin)) K d c → ∃ r, Here v b none r d c ∧ r ≠ aimOf p ∧ K = fall s (perimOf p) (aimOf p) r := by
    intro v b p d c K F S hp h
    rcases source_of h s origin rfl p hp (by simpa [origin] using (perim_two S F hp).2.2) with ⟨r,h1,h2,h3,-⟩ | ⟨n,τ,L,h1,-,-,h2,-⟩
    · exact ⟨r,h1,h2,h3⟩
    · exact absurd (le_fst' h2) (not_le.2 (kid_jump hp h1).1)
  obtain ⟨d,c,d',c',hR,h1,h2⟩ := h
  obtain ⟨r,a1,a2,a3⟩ := key Z.fine Z.sides Z.node h1
  obtain ⟨r',b1,b2,b3⟩ := key Z.fine' Z.sides' Z.node' (by rwa [show shift X.T (some (s,origin)) = some (s,origin) from congrArg (fun t => some (s,t)) (sh_origin X.T)] at h2)
  exact ⟨r,r',⟨_,_,_,_,hR,a1,b1⟩,a2,b2,a3,b3⟩

theorem fall_half {s y y'} (h : Sep X none y y') (e1 : 0 ≤ y) (e2 : y ≤ perimOf X.p) (e1' : 0 ≤ y') (e2' : y' ≤ perimOf X.p') (n : y' ≠ aimOf X.p') {K K'} (hh : Same X (some (s,origin)) K K')
    (hl : K < fall s (perimOf X.p) (aimOf X.p) y) : K' ≤ fall s (perimOf X.p') (aimOf X.p') y' := by
  obtain ⟨n',hi⟩ := aim_iff Z h e1' e2' n
  obtain ⟨r,r',hr,n1,n2,rfl,rfl⟩ := from_rim Z hh
  have hr2 := h _ _ hr
  have h3 := Z.order _ _ _ _ _ hr Z.aim
  obtain ⟨d,c,d',c',-,h1,h2⟩ := hr
  have a := here_range Z.fine Z.sides h1 _ Z.node trivial
  have b := here_range Z.fine' Z.sides' h2 _ Z.node' trivial
  exact fall_mono hi h3 n' n n1 n2 hr2.1 hr2.2 e1 e2 e1' e2' a.1 a.2 b.1 b.2 hl

/-- **A cut of the rim, seen on a side at the start.** -/
theorem fall_sep (s) {y y'} (h : Sep X none y y') (e1 : 0 ≤ y) (e2 : y ≤ perimOf X.p) (e1' : 0 ≤ y') (e2' : y' ≤ perimOf X.p') (n : y' ≠ aimOf X.p') :
    Sep X (some (s,origin)) (fall s (perimOf X.p) (aimOf X.p) y) (fall s (perimOf X.p') (aimOf X.p') y') := by
  refine sep_half (fun K K' hh hl => fall_half Z h e1 e2 e1' e2' n hh hl) fun K K' hh hl => ?_
  have n' := (aim_iff Z h e1' e2' n).1
  refine fall_half (X := X.swap) Z.swap (sep_swap h) e1' e2' e1 e2 n' (s := s) ?_ hl
  rwa [show shift X.T (some (s,origin)) = some (s,origin) from congrArg (fun t => some (s,t)) (sh_origin X.T)] at hh

end CriticalFK.P2191
