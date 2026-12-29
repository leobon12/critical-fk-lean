import CriticalFK.P2114Defs
import CriticalFK.P1675
import CriticalFK.P1553Trans
import CriticalFK.P1991Skel

/-! P2191, part 1: one surface. Minima between cuts, the range of the places `Here`, where a place on a side comes from (`source_of`), and when it is there at two cuts (`back`, `between`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2191
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

/-! ### Minima between two cuts -/

theorem le_refl' (t : Cut) : Le t t := .inr ⟨rfl,id⟩
theorem le_trans' {a b c : Cut} (h : Le a b) (h' : Le b c) : Le a c := by
  rcases h with h | ⟨h,k⟩ <;> rcases h' with h' | ⟨h',k'⟩
  · exact .inl (h.trans h')
  · exact .inl (h' ▸ h)
  · exact .inl (h ▸ h')
  · exact .inr ⟨h.trans h',k' ∘ k⟩
theorem le_fst' {a b : Cut} (h : Le a b) : a.1 ≤ b.1 := h.elim le_of_lt fun h => h.1.le
theorem le_total' (a b : Cut) : Le a b ∨ Le b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact .inl (.inl h)
  · rcases a with ⟨a,x⟩; rcases b with ⟨b,y⟩
    cases x
    · exact .inl (.inr ⟨h,by simp⟩)
    · exact .inr (.inr ⟨h.symm,fun _ => rfl⟩)
  · exact .inr (.inl h)
theorem le_off' {a : Cut} {τ : ℝ≥0} (h : ¬ Le (τ,true) a) : Le a (τ,false) := by
  rcases lt_trichotomy a.1 τ with h' | h' | h'
  · exact .inl h'
  · rcases a with ⟨a,x⟩
    cases x
    · exact .inr ⟨h',by simp⟩
    · exact (h (.inr ⟨h'.symm,fun _ => rfl⟩)).elim
  · exact (h (.inl h')).elim
theorem le_half' (τ : ℝ≥0) : Le (τ,false) (τ,true) := .inr ⟨rfl,fun _ => rfl⟩

/-- A cut just before a time is after the start. -/
def Good (t : Cut) : Prop := t.2 = false → 0 < t.1

theorem good_true (τ : ℝ≥0) : Good (τ,true) := fun h => by cases h
theorem origin_le {t : Cut} (h : Good t) : Le origin t := by
  rcases eq_or_ne t.1 0 with h0 | h0
  · refine .inr ⟨h0.symm,fun _ => ?_⟩
    by_contra h1
    exact (h (by simpa using h1)).ne' h0
  · exact .inl (pos_iff_ne_zero.2 h0)
theorem le_origin {t : Cut} (h : Good t) (h' : Le t origin) : t = origin := by
  have h0 : t.1 = 0 := le_antisymm (le_fst' h') zero_le
  rcases origin_le h with h1 | ⟨-,h1⟩
  · exact absurd h0 h1.ne'
  · exact Prod.ext h0 (h1 rfl)

section
variable (w : S12.SidePath) (s : F14.Side)

theorem low_ne {a b : Cut} (h : Le a b) : (lowSet w s a b).Nonempty := by
  refine (P1675.open_iff w s a b).2 ?_
  rcases h with h | ⟨h,k⟩
  · exact .inl h
  · refine .inr ⟨h,?_⟩
    cases e : a.2
    · exact .inr rfl
    · exact .inl (k e)

theorem left_lim {t : ℝ≥0} (h : 0 < t) : (𝓝[<] t).NeBot ∧ Tendsto (sideVal w s) (𝓝[<] t) (𝓝 (Function.leftLim (sideVal w s) t)) :=
  ⟨nhdsLT_neBot_of_exists_lt ⟨0,h⟩,(P1675.cadlag_val w s).tendsto_nhdsLT_leftLim t⟩

theorem low_le_of {a b : Cut} {x : ℝ} (h : x ∈ lowSet w s a b) : lowLim w s a b ≤ x := csInf_le (P1675.lowSet_bdd w s a b) h

/-- The minimum is at most the last value. -/
theorem low_le_val {a t : Cut} (h : Le a t) (ht : Good t) : lowLim w s a t ≤ valAt w s t := by
  unfold valAt
  cases e : t.2
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨i,l⟩ := left_lim w s (ht e)
    rcases h with h | ⟨h,k⟩
    · refine ge_of_tendsto l ?_
      filter_upwards [Ioo_mem_nhdsLT h] with r hr
      exact low_le_of w s (.inl ⟨r,hr.1.le,hr.2.le,fun h => absurd h hr.2.ne,rfl⟩)
    · refine low_le_of w s (.inr ⟨?_,h.le,by rw [h]⟩)
      by_contra h1
      simpa [e] using k (by simpa using h1)
  · simp only [ite_true]
    exact low_le_of w s (.inl ⟨t.1,(le_fst' h),le_rfl,fun _ => e,rfl⟩)

theorem low_left {a b c : Cut} (h : Le a b) (h' : Le b c) : lowLim w s a c ≤ lowLim w s a b := by
  refine csInf_le_csInf (P1675.lowSet_bdd w s a c) (low_ne w s h) ?_
  rintro x (⟨r,h1,h2,h3,rfl⟩ | ⟨h1,h2,rfl⟩)
  · refine .inl ⟨r,h1,h2.trans (le_fst' h'),fun e => ?_,rfl⟩
    rcases h' with h' | ⟨h',k⟩
    · exact absurd e (h2.trans_lt h').ne
    · exact k (h3 (e.trans h'.symm))
  · exact .inr ⟨h1,h2.trans (le_fst' h'),rfl⟩

theorem low_right {a b c : Cut} (h : Le a b) (h' : Le b c) (hb : Good b) : lowLim w s a c ≤ lowLim w s b c := by
  refine le_csInf (low_ne w s h') ?_
  rintro x (⟨r,h1,h2,h3,rfl⟩ | ⟨h1,h2,rfl⟩)
  · exact low_le_of w s (.inl ⟨r,(le_fst' h).trans h1,h2,h3,rfl⟩)
  · have := (low_left w s h h').trans (low_le_val w s h hb)
    rwa [valAt, h1] at this

theorem low_join {a b c : Cut} (h : Le a b) (h' : Le b c) {H : ℝ} (h1 : H < lowLim w s a b) (h2 : H < lowLim w s b c) : H < lowLim w s a c := by
  refine lt_of_lt_of_le (lt_min h1 h2) (le_csInf (low_ne w s (le_trans' h h')) ?_)
  rintro x (⟨r,g1,g2,g3,rfl⟩ | ⟨g1,g2,rfl⟩)
  · rcases lt_trichotomy r b.1 with e | e | e
    · exact (min_le_left _ _).trans (low_le_of w s (.inl ⟨r,g1,e.le,fun h => absurd h e.ne,rfl⟩))
    · cases eb : b.2
      · exact (min_le_right _ _).trans (low_le_of w s (.inl ⟨r,e.ge,g2,g3,rfl⟩))
      · exact (min_le_left _ _).trans (low_le_of w s (.inl ⟨r,g1,e.le,fun _ => eb,rfl⟩))
    · exact (min_le_right _ _).trans (low_le_of w s (.inl ⟨r,e.le,g2,g3,rfl⟩))
  · exact (min_le_left _ _).trans (low_le_of w s (.inr ⟨g1,(le_fst' h),rfl⟩))

theorem low_self (τ : ℝ≥0) : lowLim w s (τ,true) (τ,true) = sideVal w s τ := by
  refine le_antisymm (low_le_val w s (le_refl' _) (good_true τ)) (le_csInf (low_ne w s (le_refl' _)) ?_)
  rintro x (⟨r,g1,g2,-,rfl⟩ | ⟨g1,-⟩)
  · rw [le_antisymm g2 g1]
  · cases g1

/-- At a jump down the minimum is the value after the jump. -/
theorem low_jump {τ : ℝ≥0} (h : sideVal w s τ ≤ valAt w s (τ,false)) : lowLim w s (τ,false) (τ,true) = sideVal w s τ := by
  refine le_antisymm (low_le_val w s (le_half' τ) (good_true τ)) (le_csInf (low_ne w s (le_half' τ)) ?_)
  rintro x (⟨r,g1,g2,-,rfl⟩ | ⟨-,-,rfl⟩)
  · rw [le_antisymm g2 g1]
  · exact h
end

/-! ### Births -/

variable {v : SurfaceInput}

theorem kid_len (b : S12.Address) (n : ℕ) : (kid b n).length = b.length + 1 := by unfold kid below'; split_ifs with h <;> simp [h]

theorem kid_both {b b' : S12.Address} {n n' : ℕ} (h : kid b n = kid b' n') : b = b' ∧ n = n' := by
  have hb : b = b' := by
    have hl := congrArg List.length h
    rw [kid_len, kid_len] at hl
    by_cases h0 : b = []
    · subst h0; exact (List.eq_nil_of_length_eq_zero (by simpa using hl.symm)).symm
    · have h1 : b' ≠ [] := fun e => h0 (List.eq_nil_of_length_eq_zero (by subst e; simpa using hl))
      unfold kid below' at h
      rw [ite_eq_right h0, ite_eq_right h1] at h
      exact (List.append_inj' h rfl).1
  subst hb
  exact ⟨rfl,kid_inj h⟩

theorem kid_red (b : S12.Address) (n : ℕ) : kid b n ≠ [0] := by
  unfold kid below'; split_ifs with h
  · simp
  · intro e
    have := congrArg List.length e
    simp at this; exact h this

/-- The heights before and after a birth. -/
theorem kid_jump {b p n s τ f L} (hp : nodeAt v b = some p) (h : Kid v b n s τ f L) :
    0 < τ ∧ (τ : ℝ≥0∞) < lifeOf p ∧ 0 < L ∧ valAt (path p) s (τ,false) = sideVal (path p) s τ + if f = true then -L else L := by
  obtain ⟨⟨p',c,h1,h2,h3,h4,h5,h6⟩,c',g1,g2,g3⟩ := h
  cases Option.some.inj (hp.symm.trans h1)
  cases Option.some.inj (h2.symm.trans g1)
  subst g2 g3
  obtain ⟨i,l⟩ := left_lim (path p) s h4
  refine ⟨h4,h5,h3,?_⟩
  have := tendsto_nhds_unique l h6
  simp only [valAt, Bool.false_eq_true, ite_false]
  exact this

theorem kid_unique (F : TreeFine v) {b n s s' τ τ' f f' L L'} (h : Kid v b n s τ f L) (h' : Kid v b n s' τ' f' L') : τ = τ' ∧ f = f' ∧ L = L' := by
  obtain ⟨h1,c,h2,rfl,rfl⟩ := h
  obtain ⟨h1',c',h2',rfl,rfl⟩ := h'
  cases Option.some.inj (h2.symm.trans h2')
  exact ⟨F.once _ _ _ _ _ _ h1 h1',rfl,rfl⟩

/-! ### Range of the places -/

theorem perim_eq (p : S12.PrimaryNode) : perimOf p = sideVal (path p) .left 0 + sideVal (path p) .right 0 := rfl

/-- The length of what is there at l. -/
def lenAt (p : S12.PrimaryNode) : At → ℝ
  | none => perimOf p
  | some (s,t) => if t = origin then perimOf p else valAt (path p) s t

/-- The place l is before the end of the caller. -/
def Live (p : S12.PrimaryNode) : At → Prop
  | none => True
  | some (_,t) => (t.1 : ℝ≥0∞) < lifeOf p ∧ Good t

theorem val_nonneg (S : Sides v) {b p s} {t : Cut} (hp : nodeAt v b = some p) (ht : (t.1 : ℝ≥0∞) < lifeOf p) : 0 ≤ valAt (path p) s t := by
  unfold valAt
  split_ifs with h
  · exact (S.pos b p s _ hp ht).le
  · rcases eq_or_ne t.1 0 with h0 | h0
    · have : (𝓝[<] t.1) = ⊥ := by rw [h0]; simp
      rw [leftLim_eq_of_eq_bot _ this]
      exact (S.pos b p s _ hp ht).le
    · obtain ⟨i,l⟩ := left_lim (path p) s (pos_iff_ne_zero.2 h0)
      refine ge_of_tendsto l ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (S.pos b p s _ hp (lt_trans (by exact_mod_cast hr) ht)).le

theorem perim_two (S : Sides v) (F : TreeFine v) {b p} (hp : nodeAt v b = some p) : 0 < sideVal (path p) .left 0 ∧ 0 < sideVal (path p) .right 0 ∧ 0 < lifeOf p := by
  obtain ⟨p',h1,h2,-⟩ := F.live b
  cases Option.some.inj (hp.symm.trans h1)
  exact ⟨S.pos b p _ 0 hp (by simpa using h2),S.pos b p _ 0 hp (by simpa using h2),h2⟩

theorem side_le_perim (S : Sides v) (F : TreeFine v) {b p} (hp : nodeAt v b = some p) (s : F14.Side) : sideVal (path p) s 0 < perimOf p := by
  obtain ⟨h1,h2,-⟩ := perim_two S F hp
  rw [perim_eq]
  cases s <;> linarith

theorem val_le_len (S : Sides v) (F : TreeFine v) {b p} (hp : nodeAt v b = some p) (s : F14.Side) (t : Cut) : valAt (path p) s t ≤ lenAt p (some (s,t)) := by
  unfold lenAt
  dsimp only
  split_ifs with h
  · subst h; exact (side_le_perim S F hp s).le
  · exact le_rfl

theorem aim_range (F : TreeFine v) {b p} (hp : nodeAt v b = some p) : 0 ≤ aimOf p ∧ aimOf p < perimOf p ∧ 0 < perimOf p := by
  obtain ⟨p',h1,-,h2⟩ := F.live b
  cases Option.some.inj (hp.symm.trans h1)
  refine ⟨mul_nonneg (Int.fract_nonneg _) h2.le,?_,h2⟩
  have := mul_lt_mul_of_pos_right (Int.fract_lt_one (sourceOf p + sideOf p 0 0 / perimOf p)) h2
  rwa [one_mul] at this

/-- Height at the start: between 0 and the length. -/
theorem fall_range {s L T r} (hT : 0 ≤ T) (hT' : T < L) (h0 : 0 ≤ r) (h1 : r ≤ L) (h2 : r ≠ T) (h3 : 0 < T ∨ r < L) : 0 < fall s L T r ∧ fall s L T r ≤ L := by
  rcases lt_or_gt_of_ne h2 with h | h <;> cases s <;> simp only [fall, fallLeft, fallRight, h, h.not_gt, ite_true, ite_false] <;> refine ⟨?_,?_⟩ <;> rcases h3 with h3 | h3 <;> linarith

theorem good_mono {t t' : Cut} (h : Good t) (h' : Le t t') : Good t' := fun e => by
  rcases h' with h' | ⟨h',k⟩
  · exact lt_of_le_of_lt zero_le h'
  · refine h' ▸ h ?_
    by_contra h1
    simpa [e] using k (by simpa using h1)

/-- Places are only at good cuts. -/
theorem here_good {b l H d c} (h : Here v b l H d c) : ∀ s t, l = some (s,t) → Good t := by
  induction h with
  | start => rintro _ _ ⟨⟩; exact good_true 0
  | ring => rintro _ _ ⟨⟩; exact good_true _
  | stay _ _ hle _ _ ih => rintro _ _ ⟨⟩; exact good_mono (ih _ _ rfl) hle
  | _ => rintro _ _ ⟨⟩

/-- **Every place is inside.** -/
theorem here_range (F : TreeFine v) (S : Sides v) {b l H d c} (h : Here v b l H d c) : ∀ p, nodeAt v b = some p → Live p l → 0 < H ∧ H < lenAt p l := by
  have one : ∀ {b p s L c}, nodeAt v b = some p → perimOf p = L → 0 < c → c < 1 → 0 < onRing s L c ∧ onRing s L c < L := fun {b p s L c} hp hL h0 h1 => by
    have h2 := (aim_range F hp).2.2
    rw [hL] at h2
    cases s <;> simp only [onRing] <;> constructor <;> nlinarith
  have low_len : ∀ {b p s} {t : Cut}, nodeAt v b = some p → (t.1 : ℝ≥0∞) < lifeOf p → valAt (path p) s t ≤ lenAt p (some (s,t)) := fun hp _ => val_le_len S F hp _ _
  induction h with
  | blue hp h0 h1 => intro p' hp' _; cases Option.some.inj (hp.symm.trans hp'); exact one (s := .right) hp rfl h0 h1
  | red hp h0 h1 => intro p' hp' _; cases Option.some.inj (hp.symm.trans hp'); exact one (s := .left) hp rfl h0 h1
  | whole hk h0 h1 =>
    intro p' hp' _
    obtain ⟨-,c,g1,-,rfl⟩ := hk
    cases Option.some.inj (g1.symm.trans hp')
    exact one hp' rfl h0 h1
  | @start b p s r d c hp hr hne ih =>
    intro p' hp' _
    cases Option.some.inj (hp.symm.trans hp')
    obtain ⟨g1,g2⟩ := ih p hp trivial
    obtain ⟨a1,a2,a3⟩ := aim_range F hp
    simp only [lenAt, ite_true] at g2 ⊢
    obtain ⟨k1,k2⟩ := fall_range (s := s) a1 a2 g1.le g2.le hne (.inr g2)
    refine ⟨k1,lt_of_le_of_ne k2 fun e => ?_⟩
    revert e
    rcases lt_or_gt_of_ne hne with h | h <;> cases s <;> simp only [fall, fallLeft, fallRight, h, h.not_gt, ite_true, ite_false] <;> intro e <;> linarith
  | @ring b p n s τ L c hp hk h0 h1 =>
    intro p' hp' hl
    cases Option.some.inj (hp.symm.trans hp')
    obtain ⟨k1,k2,k3,k4⟩ := kid_jump hp hk
    have := val_nonneg S (s := s) (t := (τ,false)) hp k2
    simp only [ite_true] at k4
    have h3 := low_len (s := s) (t := (τ,true)) hp k2
    simp only [valAt, ite_true] at h3
    constructor
    · nlinarith
    · exact lt_of_lt_of_le (by nlinarith) h3
  | @stay b p s t t' H d c hp h1 hle hl hlow ih =>
    intro p' hp' hL
    cases Option.some.inj (hp.symm.trans hp')
    refine ⟨?_,hlow.trans_le ((low_le_val _ _ hle hL.2).trans (low_len hp hl))⟩
    exact (ih p hp ⟨lt_of_le_of_lt (by exact_mod_cast (le_fst' hle)) hl,here_good h1 _ _ rfl⟩).1
    | @born b p n s τ L H d c hp hk h1 h2 h3 ih =>
    intro p' hp' _
    obtain ⟨-,c',g1,-,g3⟩ := id hk
    cases Option.some.inj (g1.symm.trans hp')
    have k4 := (kid_jump hp hk).2.2.2
    simp only [Bool.false_eq_true, ite_false] at k4
    show 0 < _ ∧ _ < perimOf p'
    rw [g3]
    cases s <;> simp only [onKid] <;> constructor <;> linarith

theorem here_frac {b l H d c} (h : Here v b l H d c) : 0 < c ∧ c < 1 := by
  induction h with
  | blue _ h0 h1 | red _ h0 h1 | whole _ h0 h1 | ring _ _ h0 h1 => exact ⟨h0,h1⟩
  | start _ _ _ ih | stay _ _ _ _ _ ih | born _ _ _ _ _ ih => exact ih

/-! ### Where a place comes from -/

/-- The ring of a place on the rim is not a ring of the caller. -/
theorem here_len {b l H d c} (h : Here v b l H d c) : d.length ≤ b.length + if l = none then 0 else 1 := by
  induction h with
  | blue | whole => simp
  | red => simp
  | ring => simp [kid_len]
  | start _ _ _ ih => simp at ih ⊢; omega
  | stay _ _ _ _ _ ih => simpa using ih
  | born _ _ _ _ _ ih => simpa [kid_len] using ih

theorem rim_own {b H n c} (h : Here v b none H (kid b n) c) : False := by
  have := here_len h
  simp [kid_len] at this

/-- **The source of a place on a side**: the rim at the start, or a ring of the caller. -/
theorem source_of {b l H d c} (h : Here v b l H d c) : ∀ s t, l = some (s,t) → ∀ p, nodeAt v b = some p → (t.1 : ℝ≥0∞) < lifeOf p →
    (∃ r, Here v b none r d c ∧ r ≠ aimOf p ∧ H = fall s (perimOf p) (aimOf p) r ∧ (t = origin ∨ H < lowLim (path p) s origin t)) ∨
    ∃ n τ L, Kid v b n s τ true L ∧ d = kid b n ∧ H = sideVal (path p) s τ - c * L ∧ Le (τ,true) t ∧ H < lowLim (path p) s (τ,true) t := by
  induction h with
  | @start b p s r d c hp hr hne ih =>
    rintro _ _ ⟨⟩ p' hp' _
    cases Option.some.inj (hp.symm.trans hp')
    exact .inl ⟨r,hr,hne,rfl,.inl rfl⟩
  | @ring b p n s τ L c hp hk h0 h1 =>
    rintro _ _ ⟨⟩ p' hp' _
    cases Option.some.inj (hp.symm.trans hp')
    have h2 := (kid_jump hp hk).2.2.1
    exact .inr ⟨n,τ,L,hk,rfl,rfl,le_refl' _,by rw [low_self]; nlinarith⟩
  | @stay b p s t t' H d c hp h1 hle hl hlow ih =>
    rintro _ _ ⟨⟩ p' hp' _
    cases Option.some.inj (hp.symm.trans hp')
    rcases ih s t rfl p hp (lt_of_le_of_lt (by exact_mod_cast le_fst' hle) hl) with ⟨r,g1,g2,g3,g4⟩ | ⟨n,τ,L,g1,g2,g3,g4,g5⟩
    · refine .inl ⟨r,g1,g2,g3,.inr ?_⟩
      rcases g4 with rfl | g4
      · exact hlow
      · exact low_join _ _ (origin_le (here_good h1 _ _ rfl)) hle g4 hlow
    · exact .inr ⟨n,τ,L,g1,g2,g3,le_trans' g4 hle,low_join _ _ g4 hle g5 hlow⟩
  | _ => rintro _ _ ⟨⟩

/-- **A place below the minimum was there before.** -/
theorem back {b p s a t H d c} (hp : nodeAt v b = some p) (h : Here v b (some (s,t)) H d c) (ht : (t.1 : ℝ≥0∞) < lifeOf p) (hle : Le a t) (ha : Good a)
    (hlow : H < lowLim (path p) s a t) : Here v b (some (s,a)) H d c := by
  have hal : (a.1 : ℝ≥0∞) < lifeOf p := lt_of_le_of_lt (by exact_mod_cast le_fst' hle) ht
  rcases source_of h s t rfl p hp ht with ⟨r,g1,g2,g3,g4⟩ | ⟨n,τ,L,g1,rfl,g3,g4,g5⟩
  · have h0 : Here v b (some (s,origin)) H d c := g3 ▸ .start hp g1 g2
    rcases g4 with rfl | g4
    · rw [le_origin ha hle]; exact h0
    · exact .stay hp h0 (origin_le ha) hal (g4.trans_le (low_left _ _ (origin_le ha) hle))
  · by_cases h1 : Le (τ,true) a
    · have h0 : Here v b (some (s,(τ,true))) H (kid b n) c := g3 ▸ .ring hp g1 (here_frac h).1 (here_frac h).2
      exact .stay hp h0 h1 hal (g5.trans_le (low_left _ _ h1 hle))
    · exfalso
      have h2 := le_off' h1
      obtain ⟨k1,k2,k3,k4⟩ := kid_jump hp g1
      have h3 := (low_left (path p) s h2 (le_trans' (le_half' τ) g4)).trans (low_le_val _ _ h2 fun _ => k1)
      have h4 := (here_frac h).2
      simp only [ite_true] at k4
      nlinarith

/-- **A place which is there at two cuts is below the minimum between them.** -/
theorem between (F : TreeFine v) {b p s a t H H₁ d c} (hp : nodeAt v b = some p) (h : Here v b (some (s,t)) H d c) (h' : Here v b (some (s,a)) H₁ d c) (ht : (t.1 : ℝ≥0∞) < lifeOf p) (hle : Le a t)
    (h0 : t ≠ origin) : H < lowLim (path p) s a t := by
  have ha := here_good h' _ _ rfl
  rcases source_of h s t rfl p hp ht with ⟨r,g1,g2,g3,g4⟩ | ⟨n,τ,L,g1,rfl,g3,g4,g5⟩
  · exact (g4.resolve_left h0).trans_le (low_right _ _ (origin_le ha) hle ha)
  · rcases source_of h' s a rfl p hp (lt_of_le_of_lt (by exact_mod_cast le_fst' hle) ht) with ⟨r,k1,-⟩ | ⟨n',τ',L',k1,k2,-,k4,-⟩
    · exact (rim_own k1).elim
    · obtain rfl := kid_inj k2
      obtain ⟨rfl,-⟩ := kid_unique F g1 k1
      exact g5.trans_le (low_right _ _ k4 hle ha)

/-- A place keeps its height, if it is once on the rim. -/
theorem height (F : TreeFine v) {b p s a t H H₁ d c} (hp : nodeAt v b = some p) (h : Here v b (some (s,t)) H d c) (h' : Here v b (some (s,a)) H₁ d c) (ht : (t.1 : ℝ≥0∞) < lifeOf p)
    (ha : (a.1 : ℝ≥0∞) < lifeOf p) (hr : ∀ r r', Here v b none r d c → Here v b none r' d c → r = r') : H = H₁ := by
  rcases source_of h s t rfl p hp ht with ⟨r,g1,g2,g3,g4⟩ | ⟨n,τ,L,g1,rfl,g3,g4,g5⟩
  · rcases source_of h' s a rfl p hp ha with ⟨r',k1,k2,k3,-⟩ | ⟨n',τ',L',k1,rfl,-⟩
    · rw [g3,k3,hr r r' g1 k1]
    · exact (rim_own g1).elim
  · rcases source_of h' s a rfl p hp ha with ⟨r,k1,-⟩ | ⟨n',τ',L',k1,k2,k3,k4,-⟩
    · exact (rim_own k1).elim
    · obtain rfl := kid_inj k2
      obtain ⟨rfl,-,rfl⟩ := kid_unique F g1 k1
      rw [g3,k3]

end CriticalFK.P2191
