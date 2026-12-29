import CriticalFK.P2180Build
import CriticalFK.P2180Source

/-! P2180: the drawing of two sequences of interfaces (`drawn_of`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2180
open I01 P1645 P1647

variable {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)} {σ : Bool}

theorem Lim.neg' {y : ℕ → ℤ} {l : ℝ} (h : Lim P y l) : Lim P (fun n => - y n) (-l) := by
  refine (Tendsto.neg h).congr fun n => ?_
  push_cast; ring

/-- The drawing, with the long arcs which come near the number 0 and the single contacts as sequences. -/
theorem drawn_of (hP : Tendsto P atTop atTop) (H : Shape P S T σ) (h1 : NoShort P S T σ) (h2 : Straight P S T σ)
    (h3 : ∀ d' d b : ℕ → ℕ, (∀ᶠ n in atTop, Con (S n) (T n) (d' n) 0) → LongRun P S T σ d b →
      Lim P (fun n => (b n : ℤ) - sg σ * ((d n : ℤ) - d' n)) 0 ∨ Lim P (fun n => (d n : ℤ) - d' n) 0 → LongRun P S T σ d' fun _ => 0) :
    ∃ (A : Finset Arc) (X : Finset ℝ), Drawn P S T σ A X ∧
      (∀ a ∈ A, ∀ x, a.1 ≤ x → x ≤ a.2.1 → a.2.2 + (sg σ : ℝ) * x = 0 → ∃ d b : ℕ → ℕ, LongRun P S T σ d b ∧ Lim P (fun n => (b n : ℤ)) 0 ∧ Lim P (fun n => (d n : ℤ)) x) ∧
      ∀ x ∈ X, ∃ d : ℕ → ℕ, (∀ᶠ n in atTop, Con (S n) (T n) (d n) 0) ∧ Lim P (fun n => (d n : ℤ)) x ∧ ¬ LongRun P S T σ d fun _ => 0 := by
  have o1 := H.1
  have o2 := H.2.1
  obtain ⟨K,L,C,tm,q0,q1,q2,q3⟩ := H.fam
  have sc := sg_cases σ
  obtain ⟨lm,hl⟩ : ∃ lm : (ℕ → ℤ) → ℝ, ∀ y, K y → Lim P y (lm y) :=
    ⟨fun y => if h : ∃ l, Lim P y l then h.choose else 0,fun y hy => by have := Tame.lim hP (tm y hy); simp only [this, dite_true]; exact this.choose_spec⟩
  -- first and last contact of an arc
  let dn : Tri → ℕ → ℕ := fun a n => (a.1 n).toNat
  let bn : Tri → ℕ → ℕ := fun a n => (a.2.2 n + sg σ * a.1 n).toNat
  let un : Tri → ℕ → ℕ := fun a n => (a.2.1 n - 1).toNat
  let wn : Tri → ℕ → ℕ := fun a n => (a.2.2 n + sg σ * (a.2.1 n - 1)).toNat
  have q3' : ∀ a ∈ L, ∀ᶠ n in atTop, 0 ≤ a.1 n ∧ ∀ d : ℤ, a.1 n ≤ d → d < a.2.1 n → 0 ≤ a.2.2 n + sg σ * d := fun a ha => q3.mono fun n h => h a ha
  have q2' : ∀ a ∈ L, ∀ᶠ n in atTop, ∀ d b : ℕ, OnArc σ a n d b → Con (S n) (T n) d b := fun a ha => q2.mono fun n h d b k => (h d b).2 ⟨a,ha,k⟩
  have e0 : ∀ a ∈ L, ∀ᶠ n in atTop, (dn a n : ℤ) = a.1 n ∧ (bn a n : ℤ) = a.2.2 n + sg σ * a.1 n ∧ (un a n : ℤ) = a.2.1 n - 1 ∧ (wn a n : ℤ) = a.2.2 n + sg σ * (a.2.1 n - 1) ∧ a.1 n < a.2.1 n := by
    intro a ha
    filter_upwards [q1, q3' a ha] with n k1 ⟨k2,k3⟩
    have k1 := k1 a ha
    exact ⟨Int.toNat_of_nonneg k2,Int.toNat_of_nonneg (k3 _ le_rfl k1),Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (k3 _ (by omega) (by omega)),k1⟩
  have on0 : ∀ a ∈ L, ∀ᶠ n in atTop, OnArc σ a n (dn a n) (bn a n) := fun a ha => (e0 a ha).mono fun n ⟨k1,k2,k3,k4,k5⟩ => ⟨k1.ge,by omega,by rw [k2, k1]⟩
  have on1 : ∀ a ∈ L, ∀ᶠ n in atTop, OnArc σ a n (un a n) (wn a n) := fun a ha => (e0 a ha).mono fun n ⟨k1,k2,k3,k4,k5⟩ => ⟨by omega,by omega,by rw [k4, k3]⟩
  let good : Tri → Prop := fun a => LongRun P S T σ (dn a) (bn a)
  have last : ∀ a ∈ L, good a → LongRun P S T σ (un a) (wn a) := fun a ha g => arc_along (q3' a ha) (q2' a ha) g (on0 a ha) (on1 a ha)
  -- an arc is long or a single contact with the number 0
  have dich : ∀ a ∈ L, ¬ good a → ∀ᶠ n in atTop, a.2.1 n = a.1 n + 1 ∧ a.2.2 n + sg σ * a.1 n = 0 := by
    intro a ha hg
    obtain ⟨k1,k2,k3⟩ := q0 a ha
    have k4 : K fun n => a.2.2 n + sg σ * a.1 n := C.add k3 (C.sgn k1 sc)
    rcases C.le k4 (C.const 0) with c1 | c1
    · rcases C.le k2 (C.addc k1 1) with c2 | c2
      · filter_upwards [e0 a ha, c1, c2] with n h3 h4 h5
        exact ⟨by omega,le_antisymm h4 (by have := h3.2.1; omega)⟩
      · refine (hg ?_).elim
        have hone : ∀ᶠ n in atTop, OnArc σ a n ((a.1 n + 1).toNat) ((a.2.2 n + sg σ * (a.1 n + 1)).toNat) ∧ 0 < (a.2.2 n + sg σ * (a.1 n + 1)).toNat := by
          filter_upwards [e0 a ha, c1, c2, q3' a ha] with n h3 h4 h5 ⟨h6,h7⟩
          have h8 := h7 (a.1 n + 1) (by omega) h5
          have h9 := h7 (a.1 n) le_rfl h3.2.2.2.2
          have e1 : ((a.1 n + 1).toNat : ℤ) = a.1 n + 1 := Int.toNat_of_nonneg (by omega)
          refine ⟨⟨by omega,by omega,by rw [Int.toNat_of_nonneg h8, e1]⟩,?_⟩
          rcases sc with e | e <;> rw [e] at h8 h9 h4 ⊢ <;> omega
        exact arc_along (q3' a ha) (q2' a ha) (h1 _ _ (by filter_upwards [hone, q2' a ha] with n h3 h4 using ⟨h4 _ _ h3.1,h3.2⟩)) (hone.mono fun n h => h.1) (on0 a ha)
    · refine (hg (h1 _ _ ?_)).elim
      filter_upwards [on0 a ha, q2' a ha, c1, e0 a ha] with n h3 h4 h5 h6
      exact ⟨h4 _ _ h3,by have := h6.2.1; omega⟩
  -- offsets
  have eqc : ∀ a ∈ L, ∀ a' ∈ L, good a → good a' → lm a.2.2 = lm a'.2.2 → ∀ᶠ n in atTop, a.2.2 n = a'.2.2 n := by
    intro a ha a' ha' g g' e
    have key : ∀ a ∈ L, ∀ a' ∈ L, good a → good a' → lm a.2.2 = lm a'.2.2 → (∀ᶠ n in atTop, a.1 n ≤ a'.1 n) → ∀ᶠ n in atTop, a.2.2 n = a'.2.2 n := by
      intro a ha a' ha' g g' e h
      have l0 : Lim P (fun n => ((bn a n : ℤ) - sg σ * dn a n) - ((bn a' n : ℤ) - sg σ * dn a' n)) 0 := by
        have := (hl _ (q0 a ha).2.2).sub (hl _ (q0 a' ha').2.2)
        rw [e, sub_self] at this
        refine this.congr ?_
        filter_upwards [e0 a ha, e0 a' ha'] with n h3 h4
        rw [h3.2.1, h3.1, h4.2.1, h4.1]; ring
      filter_upwards [h2 _ _ _ _ g g' l0, h, e0 a ha, e0 a' ha', LongRun.con g', o1] with n h3 h4 h5 h6 h7 h8
      obtain ⟨f,h9,h10⟩ := h3 (dn a' n) (by omega) le_rfl
      obtain rfl := h8 _ _ _ h9 h7
      have k1 := h5.2.1; have k2 := h6.2.1
      rw [k1, h5.1, k2, h6.1] at h10
      linarith
    rcases C.le (q0 a ha).1 (q0 a' ha').1 with h | h
    · exact key a ha a' ha' g g' e h
    · exact (key a' ha' a ha g' g e.symm (h.mono fun n h => h.le)).mono fun n h => h.symm
  let G := L.filter good
  have hG : ∀ a, a ∈ G ↔ a ∈ L ∧ good a := fun a => Finset.mem_filter
  let I := G.image fun a => lm a.2.2
  have mn : ∀ g, ∃ a, g ∈ I → a ∈ G ∧ lm a.2.2 = g ∧ ∀ a' ∈ G, lm a'.2.2 = g → ∀ᶠ n in atTop, a.1 n ≤ a'.1 n := by
    intro g
    by_cases hg : g ∈ I
    · obtain ⟨a,ha,e⟩ := Finset.mem_image.1 hg
      obtain ⟨c,c1,c2⟩ := ext_min C (G.filter fun a => lm a.2.2 = g) ⟨a,Finset.mem_filter.2 ⟨ha,e⟩⟩ (fun a => a.1) fun a ha => (q0 a ((hG a).1 (Finset.mem_filter.1 ha).1).1).1
      exact ⟨c,fun _ => ⟨(Finset.mem_filter.1 c1).1,(Finset.mem_filter.1 c1).2,fun a' h h' => c2 a' (Finset.mem_filter.2 ⟨h,h'⟩)⟩⟩
    · exact ⟨default,fun h => (hg h).elim⟩
  have mx : ∀ g, ∃ a, g ∈ I → a ∈ G ∧ lm a.2.2 = g ∧ ∀ a' ∈ G, lm a'.2.2 = g → ∀ᶠ n in atTop, a'.2.1 n ≤ a.2.1 n := by
    intro g
    by_cases hg : g ∈ I
    · obtain ⟨a,ha,e⟩ := Finset.mem_image.1 hg
      obtain ⟨c,c1,c2⟩ := ext_min C (G.filter fun a => lm a.2.2 = g) ⟨a,Finset.mem_filter.2 ⟨ha,e⟩⟩ (fun a n => - a.2.1 n) fun a ha => C.neg (q0 a ((hG a).1 (Finset.mem_filter.1 ha).1).1).2.1
      exact ⟨c,fun _ => ⟨(Finset.mem_filter.1 c1).1,(Finset.mem_filter.1 c1).2,fun a' h h' => (c2 a' (Finset.mem_filter.2 ⟨h,h'⟩)).mono fun n h => by omega⟩⟩
    · exact ⟨default,fun h => (hg h).elim⟩
  choose a0 ha0 using mn
  choose a1 ha1 using mx
  have m0 : ∀ g ∈ I, a0 g ∈ L ∧ good (a0 g) := fun g hg => (hG _).1 (ha0 g hg).1
  have m1 : ∀ g ∈ I, a1 g ∈ L ∧ good (a1 g) := fun g hg => (hG _).1 (ha1 g hg).1
  -- one arc for each offset
  have fill : ∀ g ∈ I, ∀ᶠ n in atTop, ∀ d b : ℕ, (a0 g).1 n ≤ d → (d : ℤ) < (a1 g).2.1 n → (b : ℤ) = (a0 g).2.2 n + sg σ * d → Con (S n) (T n) d b := by
    intro g hg
    obtain ⟨l0,g0⟩ := m0 g hg
    obtain ⟨l1,g1⟩ := m1 g hg
    have ee : lm (a0 g).2.2 = lm (a1 g).2.2 := (ha0 g hg).2.1.trans (ha1 g hg).2.1.symm
    have lz : Lim P (fun n => ((bn (a0 g) n : ℤ) - sg σ * dn (a0 g) n) - ((wn (a1 g) n : ℤ) - sg σ * un (a1 g) n)) 0 := by
      have := (hl _ (q0 _ l0).2.2).sub (hl _ (q0 _ l1).2.2)
      rw [ee, sub_self] at this
      refine this.congr ?_
      filter_upwards [e0 _ l0, e0 _ l1] with n h3 h4
      rw [h3.2.1, h3.1, h4.2.2.2.1, h4.2.2.1]; ring
    filter_upwards [h2 _ _ _ _ g0 (last _ l1 g1) lz, e0 _ l0, e0 _ l1] with n h3 h4 h5 d b k1 k2 k3
    obtain ⟨f,h6,h7⟩ := h3 d (by omega) (by omega)
    have : f = b := by
      have : (f : ℤ) = b := by rw [h7, k3, h4.2.1, h4.1]; ring
      exact_mod_cast this
    exact this ▸ h6
  have cover : ∀ g ∈ I, ∀ a ∈ G, lm a.2.2 = g → ∀ᶠ n in atTop, (a0 g).1 n ≤ a.1 n ∧ a.2.1 n ≤ (a1 g).2.1 n ∧ a.2.2 n = (a0 g).2.2 n := by
    intro g hg a ha e
    filter_upwards [(ha0 g hg).2.2 a ha e, (ha1 g hg).2.2 a ha e, eqc a ((hG a).1 ha).1 _ (m0 g hg).1 ((hG a).1 ha).2 (m0 g hg).2 (e.trans (ha0 g hg).2.1.symm)] with n h3 h4 h5 using ⟨h3,h4,h5⟩
  have cover' : ∀ᶠ n in atTop, ∀ a ∈ G, (a0 (lm a.2.2)).1 n ≤ a.1 n ∧ a.2.1 n ≤ (a1 (lm a.2.2)).2.1 n ∧ a.2.2 n = (a0 (lm a.2.2)).2.2 n :=
    (Finset.eventually_all _).2 fun a ha => cover _ (Finset.mem_image_of_mem _ ha) a ha rfl
  have dich' : ∀ᶠ n in atTop, ∀ a ∈ L.filter fun a => ¬ good a, a.2.1 n = a.1 n + 1 ∧ a.2.2 n + sg σ * a.1 n = 0 := (Finset.eventually_all _).2 fun a ha => dich a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2
  let Z := L.filter fun a => ¬ good a
  have hZ : ∀ a, a ∈ Z ↔ a ∈ L ∧ ¬ good a := fun a => Finset.mem_filter
  let X := Z.image fun a => lm a.1
  have hz : ∀ x, ∃ a, x ∈ X → a ∈ Z ∧ lm a.1 = x := fun x => by
    by_cases hx : x ∈ X
    · obtain ⟨a,ha,e⟩ := Finset.mem_image.1 hx; exact ⟨a,fun _ => ⟨ha,e⟩⟩
    · exact ⟨default,fun h => (hx h).elim⟩
  choose zz hzz using hz
  have con0 : ∀ a ∈ Z, ∀ᶠ n in atTop, Con (S n) (T n) (dn a n) 0 ∧ bn a n = 0 := by
    intro a ha
    have l := (hZ a).1 ha
    filter_upwards [on0 a l.1, q2' a l.1, dich a l.1 l.2, e0 a l.1] with n h3 h4 h5 h6
    have h7 : bn a n = 0 := by have := h6.2.1; rw [h5.2] at this; exact_mod_cast this
    exact ⟨h7 ▸ h4 _ _ h3,h7⟩
  let A := I.image fun g => ((lm (a0 g).1,lm (a1 g).2.1,g) : Arc)
  have hA : ∀ a : Arc, a ∈ A → a.2.2 ∈ I ∧ a.1 = lm (a0 a.2.2).1 ∧ a.2.1 = lm (a1 a.2.2).2.1 := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.1 ha
    exact ⟨hg,rfl,rfl⟩
  have long : ∀ g ∈ I, lm (a0 g).1 < lm (a1 g).2.1 := by
    intro g hg
    obtain ⟨l0,g0⟩ := m0 g hg
    obtain ⟨l1,g1⟩ := m1 g hg
    obtain ⟨δ,hδ,R⟩ := g0
    have far : ∀ᶠ n in atTop, ∀ a ∈ G, a.2.2 n = (a0 g).2.2 n → lm a.2.2 = g := by
      refine (Finset.eventually_all _).2 fun a ha => ?_
      by_cases e : lm a.2.2 = g
      · exact .of_forall fun _ _ => e
      · have k1 := hl _ (q0 a ((hG a).1 ha).1).2.2
        have k2 := hl _ (q0 _ l0).2.2
        rw [(ha0 g hg).2.1] at k2
        rcases lt_or_gt_of_ne e with h | h
        · exact (k1.lt hP k2 h).mono fun n h h' => by omega
        · exact (k2.lt hP k1 h).mono fun n h h' => by omega
    have big : ∀ᶠ n in atTop, δ * P n ≤ ((a1 g).2.1 n - (a0 g).1 n : ℤ) + 3 := by
      filter_upwards [R, far, cover', q2, dich', e0 _ l0, e0 _ l1, hP.eventually_ge_atTop (4/δ), hP.eventually_gt_atTop 0] with n ⟨lo,hi,r1,r2,r3,r4⟩ h3 h4 h5 h6 h7 h8 h9 h9'
      have h10 : 4 ≤ δ * P n := by rw [div_le_iff₀ hδ] at h9; linarith
      have h11 : lo + 4 ≤ hi := by
        have : (lo : ℝ) + 4 ≤ hi := by linarith
        exact_mod_cast this
      have inner : ∀ e : ℕ, lo < e → e + 1 < hi → (a0 g).1 n ≤ e ∧ (e : ℤ) < (a1 g).2.1 n := by
        intro e e1 e2
        obtain ⟨f,f1,f2⟩ := r4 e e1.le (by omega)
        obtain ⟨f',-,f2'⟩ := r4 (e+1) (by omega) e2
        obtain ⟨f'',-,f2''⟩ := r4 (e-1) (by omega) (by omega)
        have f3 : 1 ≤ f := by
          push_cast [Nat.cast_sub (show 1 ≤ e by omega)] at f2 f2' f2''
          rcases sc with s | s <;> rw [s] at f2 f2' f2'' <;> omega
        obtain ⟨a,ha,k1,k2,k3⟩ := (h5 _ _).1 f1
        by_cases hg' : good a
        · have aG := (hG a).2 ⟨ha,hg'⟩
          have k4 : a.2.2 n = (a0 g).2.2 n := by
            rw [f2, h7.2.1, h7.1] at k3; linarith
          have k5 := h3 a aG k4
          have k6 := h4 a aG
          rw [k5] at k6
          exact ⟨k6.1.trans k1,k2.trans_le k6.2.1⟩
        · have k4 := h6 a (Finset.mem_filter.2 ⟨ha,hg'⟩)
          have k5 : (e : ℤ) = a.1 n := by omega
          rw [k5, k4.2] at k3
          omega
      have i1 := (inner (lo+1) (by omega) (by omega)).1
      have i2 := (inner (hi-2) (by omega) (by omega)).2
      have i3 : (hi : ℤ) - lo ≤ (a1 g).2.1 n - (a0 g).1 n + 3 := by push_cast [Nat.cast_sub (show 2 ≤ hi by omega)] at i1 i2; omega
      have i4 : (hi : ℝ) - lo ≤ ((a1 g).2.1 n - (a0 g).1 n : ℤ) + 3 := by exact_mod_cast i3
      linarith
    have ll := ((hl _ (q0 _ l1).2.1).sub (hl _ (q0 _ l0).1)).shift hP 3
    have : δ ≤ lm (a1 g).2.1 - lm (a0 g).1 := by
      refine ge_of_tendsto ll ?_
      filter_upwards [big, hP.eventually_gt_atTop 0] with n h3 h4
      rw [le_div_iff₀ h4]
      push_cast at h3 ⊢; exact h3
    linarith
  have eA : ∀ a ∈ A, ∀ a' ∈ A, a.2.2 = a'.2.2 → a = a' := fun a ha a' ha' e =>
    Prod.ext (by rw [(hA a ha).2.1, (hA a' ha').2.1, e]) (Prod.ext (by rw [(hA a ha).2.2, (hA a' ha').2.2, e]) e)
  have pos : ∀ᶠ n in atTop, ∀ g ∈ I, 0 ≤ (a0 g).1 n ∧ ∀ d : ℤ, (a0 g).1 n ≤ d → d < (a1 g).2.1 n → 0 ≤ (a0 g).2.2 n + sg σ * d := by
    refine (Finset.eventually_all _).2 fun g hg => ?_
    filter_upwards [q3' _ (m0 g hg).1, q3' _ (m1 g hg).1, e0 _ (m0 g hg).1, e0 _ (m1 g hg).1, cover g hg _ (ha1 g hg).1 (ha1 g hg).2.1] with n ⟨r1,r2⟩ ⟨_,r3⟩ r4 r5 ⟨_,_,r6⟩
    refine ⟨r1,fun d d1 d2 => ?_⟩
    have s1 := r2 _ le_rfl r4.2.2.2.2
    have s2 := r3 ((a1 g).2.1 n - 1) (by have := r5.2.2.2.2; omega) (by omega)
    rw [r6] at s2
    rcases sc with s | s <;> rw [s] at s1 s2 ⊢ <;> omega
  have fill' : ∀ᶠ n in atTop, ∀ g ∈ I, ∀ d b : ℕ, (a0 g).1 n ≤ d → (d : ℤ) < (a1 g).2.1 n → (b : ℤ) = (a0 g).2.2 n + sg σ * d → Con (S n) (T n) d b := (Finset.eventually_all _).2 fill
  have con0' : ∀ᶠ n in atTop, ∀ a ∈ Z, (Con (S n) (T n) (dn a n) 0 ∧ bn a n = 0) ∧ (dn a n : ℤ) = a.1 n := (Finset.eventually_all _).2 fun a ha => (con0 a ha).and ((e0 a ((hZ a).1 ha).1).mono fun n h => h.1)
  have hX : ∀ x ∈ X, zz x ∈ Z ∧ lm (zz x).1 = x := fun x hx => hzz x hx
  have limz : ∀ x ∈ X, Lim P (fun n => (dn (zz x) n : ℤ)) x := by
    intro x hx
    have := hl _ (q0 _ ((hZ _).1 (hX x hx).1).1).1
    rw [(hX x hx).2] at this
    exact this.congr (con0'.mono fun n h => (h _ (hX x hx).1).2.symm)
  have lonely : ∀ x ∈ X, ¬ LongRun P S T σ (dn (zz x)) fun _ => 0 := fun x hx h =>
    ((hZ _).1 (hX x hx).1).2 (LongRun.congr h ((con0 _ (hX x hx).1).mono fun n h => ⟨rfl,h.2.symm⟩))
  have lim0 : ∀ g ∈ I, Lim P (a0 g).1 (lm (a0 g).1) ∧ Lim P (a0 g).2.2 g ∧ Lim P (a1 g).2.1 (lm (a1 g).2.1) ∧ Lim P (a1 g).2.2 g := fun g hg =>
    ⟨hl _ (q0 _ (m0 g hg).1).1,by have := hl _ (q0 _ (m0 g hg).1).2.2; rwa [(ha0 g hg).2.1] at this,hl _ (q0 _ (m1 g hg).1).2.1,by have := hl _ (q0 _ (m1 g hg).1).2.2; rwa [(ha1 g hg).2.1] at this⟩
  have limA : ∀ a ∈ A, Lim P (a0 a.2.2).1 a.1 ∧ Lim P (a0 a.2.2).2.2 a.2.2 ∧ Lim P (a1 a.2.2).2.1 a.2.1 ∧ Lim P (a1 a.2.2).2.2 a.2.2 := fun a ha => by
    have := lim0 _ (hA a ha).1
    rw [(hA a ha).2.1, (hA a ha).2.2]; exact this
  refine ⟨A,X,⟨⟨fun a => (a0 a.2.2).1,fun a => (a1 a.2.2).2.1,fun a => (a0 a.2.2).2.2,fun x n => dn (zz x) n,fun a ha => ⟨(limA a ha).1,(limA a ha).2.2.1,(limA a ha).2.1⟩,limz,?_,?_⟩,o1,?_,eA,?_,?_⟩,?_,?_⟩
  · filter_upwards [pos] with n h
    exact ⟨fun a ha => h _ (hA a ha).1,fun x hx => Int.natCast_nonneg _⟩
  · filter_upwards [q2, fill', con0', cover', dich', o2] with n h3 h4 h5 h6 h7 h8 d b
    constructor
    · intro h
      obtain ⟨a,ha,k1,k2,k3⟩ := (h3 d b).1 h
      by_cases hg : good a
      · have aG := (hG a).2 ⟨ha,hg⟩
        obtain ⟨s1,s2,s3⟩ := h6 a aG
        refine .inl ⟨(lm (a0 (lm a.2.2)).1,lm (a1 (lm a.2.2)).2.1,lm a.2.2),Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ aG),s1.trans k1,k2.trans_le s2,?_⟩
        rw [k3, s3]
      · have aZ := (hZ a).2 ⟨ha,hg⟩
        have s1 := h7 a aZ
        have hx : lm a.1 ∈ X := Finset.mem_image_of_mem _ aZ
        have s2 := h5 _ (hX _ hx).1
        have s3 : (d : ℤ) = a.1 n := by omega
        have s4 : b = 0 := by rw [s3, s1.2] at k3; exact_mod_cast k3
        subst s4
        refine .inr ⟨_,hx,?_,rfl⟩
        rw [h8 _ _ _ h s2.1.1]
    · rintro (⟨a,ha,k1,k2,k3⟩ | ⟨x,hx,k1,rfl⟩)
      · exact h4 _ (hA a ha).1 d b k1 k2 k3
      · obtain rfl : d = dn (zz x) n := by exact_mod_cast k1
        exact (h5 _ (hX x hx).1).1.1
  · intro a ha
    rw [(hA a ha).2.1, (hA a ha).2.2]; exact long _ (hA a ha).1
  · intro a ha a' ha' e
    refine eA a ha a' ha' ?_
    have l1 := limA a ha; have l2 := limA a' ha'
    have r1 : a.1 < a.2.1 := by rw [(hA a ha).2.1, (hA a ha).2.2]; exact long _ (hA a ha).1
    have r2 : a'.1 < a'.2.1 := by rw [(hA a' ha').2.1, (hA a' ha').2.2]; exact long _ (hA a' ha').1
    refine Lim.eq hP l1.2.1 l2.2.1 (Eventually.frequently ?_)
    filter_upwards [l1.1.lt hP l1.2.2.1 r1, l2.1.lt hP l2.2.2.1 r2, l1.1.lt hP l2.2.2.1 (e ▸ r1), l2.1.lt hP l1.2.2.1 (e ▸ r2), pos, fill', o1] with n t1 t2 t3 t4 t5 t6 t7
    obtain ⟨u1,u2⟩ := t5 _ (hA a ha).1
    obtain ⟨v1,v2⟩ := t5 _ (hA a' ha').1
    obtain ⟨d,hd⟩ : ∃ d : ℕ, (d : ℤ) = max ((a0 a.2.2).1 n) ((a0 a'.2.2).1 n) := ⟨_,Int.toNat_of_nonneg (u1.trans (le_max_left _ _))⟩
    have w1 := u2 d (by omega) (by omega)
    have w2 := v2 d (by omega) (by omega)
    have x1 := t6 _ (hA a ha).1 d _ (by omega) (by omega) (Int.toNat_of_nonneg w1)
    have x2 := t6 _ (hA a' ha').1 d _ (by omega) (by omega) (Int.toNat_of_nonneg w2)
    have := t7 _ _ _ x1 x2
    omega
  · intro a ha x hx
    have hg := (hA a ha).1
    obtain ⟨k1,k2,k3,k4⟩ := limA a ha
    have kz := limz x hx
    constructor
    · intro e
      refine lonely x hx (h3 _ _ _ ((con0 _ (hX x hx).1).mono fun n h => h.1) (m0 _ hg).2 (.inl ?_))
      have := k2.add (kz.sgn σ)
      rw [show a.2.2 + (sg σ : ℝ) * x = 0 by rw [e]; ring] at this
      refine this.congr ((e0 _ (m0 _ hg).1).mono fun n h => ?_)
      rw [h.2.1, h.1]; ring
    · intro e
      refine lonely x hx (h3 _ _ _ ((con0 _ (hX x hx).1).mono fun n h => h.1) (last _ (m1 _ hg).1 (m1 _ hg).2) (.inr ?_))
      have := (k3.shift hP (-1)).sub kz
      rw [e, sub_self] at this
      refine this.congr ((e0 _ (m1 _ hg).1).mono fun n h => ?_)
      rw [h.2.2.1]; ring
  · intro a ha x x1 x2 x3
    have hg := (hA a ha).1
    obtain ⟨k1,k2,k3,k4⟩ := limA a ha
    have z0 : Lim P (fun _ => 0) 0 := hP.const_div_atTop _
    rcases sc with s | s
    · have l1 : Lim P (fun n => (bn (a0 a.2.2) n : ℤ)) (a.2.2 + a.1) := by
        have := k2.add (k1.sgn σ)
        rw [s] at this
        have h := this.congr (y' := fun n => (bn (a0 a.2.2) n : ℤ)) ((e0 _ (m0 _ hg).1).mono fun n h => by rw [h.2.1, s])
        simpa using h
      have l2 := Lim.le hP z0 l1 (Eventually.of_forall fun n => Int.natCast_nonneg _).frequently
      rw [s] at x3; push_cast at x3
      refine ⟨_,_,(m0 _ hg).2,?_,?_⟩
      · rwa [show a.2.2 + a.1 = 0 by linarith] at l1
      · rw [show x = a.1 by linarith]
        exact k1.congr ((e0 _ (m0 _ hg).1).mono fun n h => h.1.symm)
    · have l1 : Lim P (fun n => (wn (a1 a.2.2) n : ℤ)) (a.2.2 - a.2.1) := by
        have := k4.add ((k3.shift hP (-1)).sgn σ)
        rw [s] at this
        have h := this.congr (y' := fun n => (wn (a1 a.2.2) n : ℤ)) ((e0 _ (m1 _ hg).1).mono fun n h => by rw [h.2.2.2.1, s]; ring)
        simpa [sub_eq_add_neg] using h
      have l2 := Lim.le hP z0 l1 (Eventually.of_forall fun n => Int.natCast_nonneg _).frequently
      rw [s] at x3; push_cast at x3
      refine ⟨_,_,last _ (m1 _ hg).1 (m1 _ hg).2,?_,?_⟩
      · rwa [show a.2.2 - a.2.1 = 0 by linarith] at l1
      · rw [show x = a.2.1 by linarith]
        exact (k3.shift hP (-1)).congr ((e0 _ (m1 _ hg).1).mono fun n h => by rw [h.2.2.1]; ring)
  · exact fun x hx => ⟨_,(con0 _ (hX x hx).1).mono fun n h => h.1,limz x hx,lonely x hx⟩

/-- **The rule for the active slot**: the drawings of the two lists of a consumer. -/
theorem runs_of (hP : Tendsto P atTop atTop) {T : ℕ → ℕ → List (ℕ × ℕ)} {σ : ℕ → Bool} {lead : ℕ → Prop} (H : ∀ l < 2, Shape P S (T l) (σ l)) (h1 : ∀ l < 2, NoShort P S (T l) (σ l))
    (h2 : ∀ l < 2, Straight P S (T l) (σ l)) (h3 : Tip P S T σ lead) :
    ∃ (A : ℕ → Finset Arc) (X : ℕ → Finset ℝ), ∀ l < 2, Drawn P S (T l) (σ l) (A l) (X l) ∧ ∀ x, x ∈ X l ↔ ∃ ℓ < 2, ℓ ≠ l ∧ lead ℓ ∧ Touch (σ ℓ) (A ℓ) x ∧ ¬ Touch (σ l) (A l) x := by
  obtain ⟨ta,tb,tc⟩ := h3
  have key : ∀ l, ∃ (A : Finset Arc) (X : Finset ℝ), l < 2 → _ := fun l => by
    by_cases hl : l < 2
    · obtain ⟨A,X,h⟩ := drawn_of hP (H l hl) (h1 l hl) (h2 l hl) (tc l hl)
      exact ⟨A,X,fun _ => h⟩
    · exact ⟨∅,∅,fun h => (hl h).elim⟩
  choose A X hD using key
  have lim0 : ∀ {d : ℕ → ℕ} {x : ℝ}, Lim P (fun n => (d n : ℤ)) x → Lim P (fun n => (d n : ℤ)) x := id
  -- a contact with the number 0 is single or at the end of a long arc
  have seen : ∀ l < 2, ∀ (d : ℕ → ℕ) (x : ℝ), (∀ᶠ n in atTop, Con (S n) (T l n) (d n) 0) → Lim P (fun n => (d n : ℤ)) x → x ∈ X l ∨ Touch (σ l) (A l) x := by
    intro l hl d x h hx
    obtain ⟨lo,hi,c,z,r1,r2,r3,r4⟩ := (hD l hl).1.read
    have k : ∀ᶠ n in atTop, (∃ a ∈ A l, lo a n ≤ d n ∧ (d n : ℤ) < hi a n ∧ (0 : ℤ) = c a n + sg (σ l) * d n) ∨ ∃ x ∈ X l, (d n : ℤ) = z x n := by
      filter_upwards [h, r4] with n k1 k2
      rcases (k2 _ _).1 k1 with k | ⟨x,hx,k,-⟩
      · exact .inl k
      · exact .inr ⟨x,hx,k⟩
    rcases Filter.frequently_or_distrib.1 k.frequently with k | k
    · obtain ⟨a,ha,k⟩ := finite_freq k
      refine .inr ⟨a,ha,Lim.le hP (r1 a ha).1 hx (k.mono fun n h => h.1),Lim.le hP hx (r1 a ha).2.1 (k.mono fun n h => h.2.1.le),?_⟩
      have z0 : Lim P (fun _ => 0) 0 := hP.const_div_atTop _
      exact (Lim.eq hP z0 ((r1 a ha).2.2.add (hx.sgn (σ l))) (k.mono fun n h => h.2.2)).symm
    · obtain ⟨x',hx',k⟩ := finite_freq k
      rw [Lim.eq hP hx (r2 x' hx') k]; exact .inl hx'
  have no : ∀ l < 2, ∀ x ∈ X l, ¬ Touch (σ l) (A l) x := by
    rintro l hl x hx ⟨a,ha,-,-,h⟩
    exact ((hD l hl).1.lone a ha x hx).1 (by linarith)
  refine ⟨A,X,fun l hl => ⟨(hD l hl).1,fun x => ⟨fun hx => ?_,?_⟩⟩⟩
  · obtain ⟨d,d1,d2,d3⟩ := (hD l hl).2.2 x hx
    obtain ⟨ℓ,m1,m2,m3,R⟩ := (ta l hl d d1).resolve_left d3
    refine ⟨ℓ,m1,m2,m3,?_,no l hl x hx⟩
    refine (seen ℓ m1 d x R.con d2).resolve_left fun hx' => ?_
    obtain ⟨d',e1,-,e3⟩ := (hD ℓ m1).2.2 x hx'
    refine e3 (R.congr ?_)
    filter_upwards [R.con, e1, (H ℓ m1).2.1] with n f1 f2 f3 using ⟨f3 _ _ _ f1 f2,rfl⟩
  · rintro ⟨ℓ,m1,m2,m3,⟨a,ha,a1,a2,a3⟩,m5⟩
    obtain ⟨d,b,R,d1,d2⟩ := (hD ℓ m1).2.1 a ha x a1 a2 a3
    obtain ⟨d',e1,e2⟩ := tb ℓ m1 m3 d b R d1
    refine (seen l hl d' x (e2 l hl) ?_).resolve_right m5
    have := (d1.sgn (σ ℓ)).sub d2
    refine (Lim.congr (y' := fun n => -(d' n : ℤ)) this ?_).neg' |> fun h => by simpa using h
    filter_upwards [e1] with n f
    rcases sg_cases (σ ℓ) with s | s <;> rw [s] at f ⊢ <;> omega

end CriticalFK.P2180
