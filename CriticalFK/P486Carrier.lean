import CriticalFK.P486Sheet

/-! P486: the collar of a disk inside a decorated map which is cut along a loop. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n : ℕ+} {k : ℕ}

/-- `M` is a ring `G` with fillings, one of them is `D`; the letters `true` belong to `D`. -/
structure CutOn (s : Bool) (M : Decorated n) (D : Disk k) {R I : Type} (G : RingData R I) where
  e : TutteSide M ≃ R ⊕ (I × Bool)
  flip : ∀ y, e (tutteFlip M y) = G.gFlip (e y)
  next : ∀ y, e (tutteNext M y) = G.gNext (e y)
  emb : DiskDart D → R
  emb_inj : Function.Injective emb
  emb_a : ∀ d, G.a (emb d) = emb (dA D d)
  emb_p : ∀ d, G.p (emb d) = emb (dP D d)
  cross : ∀ d, (∃ t, e (.inl t) = .inl (emb d)) ↔ diskCrossed D d
  ring : ∀ y, ∃ t, e (.inl t) = .inr y
  bcross : ∀ i t, e (.inl t) ≠ .inl (G.base i)
  col : ∀ d y, e y = .inl (emb d) → (s ^^ P70.sideColor M y) = cD D d
  colr : ∀ i x y, e y = .inr (i, x) → (s ^^ P70.sideColor M y) = x
  base : ∀ i, G.w i = true ↔ ∃ d, G.base i = emb d
  bd : ∀ d, Bd D d ↔ ∃ i, G.base i = emb d

namespace CutOn
variable {s : Bool} {M : Decorated n} {D : Disk k} {R I : Type} {G : RingData R I} (C : CutOn s M D G)
include C

omit C in
theorem tri_eq {t t' : Flag n} (h : triangleOf M t = triangleOf M t') (h' : t.2 = t'.2) : t = t' := by
  rcases (P70.triangleOf_eq_iff M t t').1 h with h1 | h1
  · exact h1.symm
  · rw [h1, P70.seam_bit] at h'
    cases h2 : t.2 <;> rw [h2] at h' <;> cases h'

/-- The flags of the ring triangle `i`. -/
theorem ring_tri {t : Flag n} {i : I} {x : Bool} (h : C.e (.inl t) = .inr (i, x)) :
    C.e (.inl (seam M t)) = .inr (i, !x) ∧ C.e (.inr (triangleOf M t)) = .inl (G.base i) := by
  have e1 : C.e (tutteNext M (.inl t)) = G.gNext (.inr (i, x)) := by rw [C.next, h]
  have e2 : C.e (tutteNext M (tutteNext M (.inl t))) = G.gNext (G.gNext (.inr (i, x))) := by rw [C.next, e1]
  have hncr : ∀ q y, C.e (.inr q) ≠ .inr y := fun q y hq => by
    obtain ⟨t, ht⟩ := C.ring y
    cases C.e.injective (ht.trans hq.symm)
  have hb : x = G.w i ∨ x = !G.w i := by cases x <;> cases G.w i <;> simp
  rcases next_cases M t with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] at e1 e2 <;> rw [h3] at e2 <;> rcases hb with rfl | rfl
  · rw [G.gNext_same] at e1 e2; rw [G.gNext_diff] at e2; exact ⟨e1, e2⟩
  · rw [G.gNext_diff] at e1; exact (C.bcross i _ e1).elim
  · rw [G.gNext_same] at e1; exact (hncr _ _ e1).elim
  · rw [G.gNext_diff] at e1 e2; rw [G.gNext_base] at e2; exact ⟨by rw [Bool.not_not]; exact e2, e1⟩

theorem out {d : DiskDart D} (h : ¬ Bd D d) : G.gNext (.inl (C.emb d)) = .inl (C.emb (dP D d)) := by
  rw [G.gNext_out _ (fun i hi => h ((C.bd d).2 ⟨i, hi⟩)), C.emb_p]

/-- The flag with uncrossed side `d` and link colour `x`. -/
def IsFl (d : DiskDart D) (x : Bool) (t : Flag n) : Prop := C.e (.inr (triangleOf M t)) = .inl (C.emb d) ∧ (s ^^ !t.2) = x

theorem isFl_unique {d : DiskDart D} {x : Bool} {t t' : Flag n} (h : C.IsFl d x t) (h' : C.IsFl d x t') : t = t' := by
  refine tri_eq (M := M) (Sum.inr.inj (C.e.injective (h.1.trans h'.1.symm))) ?_
  have := h.2.trans h'.2.symm
  revert this
  cases s <;> cases t.2 <;> cases t'.2 <;> simp

theorem isFl_seam {d : DiskDart D} {x : Bool} {t : Flag n} (h : C.IsFl d x t) : C.IsFl d (!x) (seam M t) := by
  refine ⟨by rw [P70.triangleOf_seam]; exact h.1, ?_⟩
  rw [P70.seam_bit, ← h.2]; cases s <;> cases t.2 <;> rfl

theorem isFl_other {d : DiskDart D} {x : Bool} {t : Flag n} (h : C.IsFl d x t) : C.IsFl (dA D d) (!x) (P70.otherSeam M t) := by
  constructor
  · have h1 := C.flip (.inr (triangleOf M t))
    rw [P70.tutteFlip_triangleOf, h.1] at h1
    rw [h1, ← C.emb_a]; rfl
  · rw [P70.otherSeam_bit, ← h.2]; cases s <;> cases t.2 <;> rfl

theorem isFl_exists {d : DiskDart D} (hd : ¬ diskCrossed D d) (x : Bool) : ∃ t, C.IsFl d x t := by
  obtain ⟨y, hy⟩ := C.e.surjective (.inl (C.emb d))
  rcases y with t | q
  · exact (hd ((C.cross d).1 ⟨t, hy⟩)).elim
  · have h1 : C.IsFl d (s ^^ !(triangleFlag M q).2) (triangleFlag M q) := ⟨by rw [P70.triangleOf_triangleFlag]; exact hy, rfl⟩
    by_cases h2 : (s ^^ !(triangleFlag M q).2) = x
    · exact ⟨_, h2 ▸ h1⟩
    · refine ⟨seam M (triangleFlag M q), ?_⟩
      have h3 := C.isFl_seam h1
      have h4 : (!(s ^^ !(triangleFlag M q).2)) = x := by
        revert h2; cases (s ^^ !(triangleFlag M q).2) <;> cases x <;> simp
      rw [h4] at h3; exact h3

theorem isFl_oc {d : DiskDart D} {x : Bool} {t : Flag n} (h : C.IsFl d x t) : Oc s M t ↔ cD D d = true := by
  have h1 := C.col d _ h.1
  rw [base_color] at h1
  unfold Oc ocb; rw [h1]

/-- The link of a flag inside. -/
theorem isFl_link {d : DiskDart D} {x : Bool} {t : Flag n} (h : C.IsFl d x t) (hd : ¬ Bd D d) (hc : ¬ diskCrossed D d) :
    C.e (.inl t) = .inl (C.emb (lk D d x)) := by
  have hd1 : ¬ Bd D (dP D d) := fun h => hd ((bd_dP D).1 h)
  have key : ∀ t₁ : Flag n, tutteNext M (.inr (triangleOf M t)) = .inl t₁ → tutteNext M (.inl t₁) = .inl (seam M t₁) →
      t = t₁ ∨ t = seam M t₁ → C.e (.inl t) = .inl (C.emb (lk D d x)) := by
    intro t₁ h1 h2 h3
    have e1 := C.next (.inr (triangleOf M t))
    rw [h1, h.1, C.out hd] at e1
    have e2 := C.next (.inl t₁)
    rw [h2, e1, C.out hd1] at e2
    have c1 : (s ^^ !t₁.2) = cD D d := by rw [← cD_dP D hc]; exact C.col _ _ e1
    rcases h3 with rfl | rfl
    · have : x = cD D d := h.2.symm.trans c1
      unfold lk; rw [ite_eq_left this]; exact e1
    · have : x ≠ cD D d := by
        rw [← h.2, ← c1, P70.seam_bit]; cases s <;> cases t₁.2 <;> simp
      unfold lk; rw [ite_eq_right this]; exact e2
  rcases next_cases M t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine key t ?_ h1 (Or.inl rfl)
    have h3 := P70.tutteNext_cube M (.inl t)
    rw [h1, h2] at h3; exact h3
  · refine key (seam M t) h2 ?_ (Or.inr (P70.seam_involutive M t).symm)
    have h3 := P70.tutteNext_cube M (.inr (triangleOf M t))
    rw [h2] at h3
    rcases next_cases M (seam M t) with ⟨h4, -⟩ | ⟨h4, h5⟩
    · exact h4
    · rw [h4, P70.triangleOf_seam, h2] at h3; cases h3

/-- The uncrossed side of the triangle of a crossed side. -/
theorem link_isFl {a : DiskDart D} {t : Flag n} (h : C.e (.inl t) = .inl (C.emb a)) :
    C.IsFl (bas D a) (cD D a) t ∧ ¬ Bd D (bas D a) ∧ ¬ diskCrossed D (bas D a) := by
  have hc : diskCrossed D a := (C.cross a).1 ⟨t, h⟩
  have h0 : ¬ Bd D a := fun h => bd_un D h hc
  have h1 : ¬ Bd D (dP D a) := fun h => h0 ((bd_dP D).1 h)
  have h2 : ¬ Bd D (dP D (dP D a)) := fun h => h1 ((bd_dP D).1 h)
  have hx : (s ^^ !t.2) = cD D a := C.col _ _ h
  have un : ∀ d q, C.e (.inr q) = .inl (C.emb d) → ¬ diskCrossed D d := by
    intro d q hq hd
    obtain ⟨t', ht'⟩ := (C.cross d).2 hd
    cases C.e.injective (ht'.trans hq.symm)
  rcases next_cases M t with ⟨h3, h4⟩ | ⟨h3, -⟩
  · have e1 := C.next (.inl t)
    rw [h3, h, C.out h0] at e1
    have e2 := C.next (.inl (seam M t))
    rw [h4, e1, C.out h1] at e2
    have : bas D a = dP D (dP D a) := by unfold bas; exact ite_eq_left ((C.cross _).1 ⟨_, e1⟩)
    rw [this]; exact ⟨⟨e2, hx⟩, h2, un _ _ e2⟩
  · have e1 := C.next (.inl t)
    rw [h3, h, C.out h0] at e1
    have : bas D a = dP D a := by unfold bas; exact ite_eq_right (un _ _ e1)
    rw [this]; exact ⟨⟨e1, hx⟩, h1, un _ _ e1⟩

def fl (q : KD D ⊕ (BD D × Bool)) : Flag n := (C.isFl_exists (dq_un D q) (cq D q)).choose
theorem fl_spec (q : KD D ⊕ (BD D × Bool)) : C.IsFl (dq D q) (cq D q) (C.fl q) := (C.isFl_exists (dq_un D q) (cq D q)).choose_spec
theorem fl_eq {q : KD D ⊕ (BD D × Bool)} {t : Flag n} (h : C.IsFl (dq D q) (cq D q) t) : t = C.fl q := C.isFl_unique h (C.fl_spec q)

theorem fl_inj : Function.Injective C.fl := by
  intro q q' h
  have h1 := C.fl_spec q
  have h2 := C.fl_spec q'
  rw [← h] at h2
  exact dq_inj D (C.emb_inj (Sum.inl.inj (h1.1.symm.trans h2.1))) (h1.2.symm.trans h2.2)

theorem fl_step (i : Fin 3) (q : KD D ⊕ (BD D × Bool)) (hi : i = 1 → q.isLeft) :
    (sheet s M).acr i (C.fl q) = C.fl (stD D i q) := by
  have hq := C.fl_spec q
  by_cases h1 : i = 1
  · subst h1
    obtain ⟨a, rfl⟩ := Sum.isLeft_iff.1 (hi rfl)
    have h2 := C.isFl_link hq a.1.2.2 a.1.2.1
    have h3 := C.flip (.inl (C.fl (.inl a)))
    rw [h2] at h3
    have h4 : C.e (.inl (across M.1.val 1 (C.fl (.inl a)))) = .inl (C.emb (dA D (lk D (dq D (.inl a)) (cq D (.inl a))))) := by
      rw [← C.emb_a]; exact h3
    obtain ⟨h5, h6, h7⟩ := C.link_isFl h4
    rw [acr_one]
    apply C.fl_eq
    obtain ⟨e1, e2⟩ := dq_mk1 D (.inl a) ⟨h7, h6⟩ (!cq D (.inl a))
    change C.IsFl (dq D (mk1 D _ _ _)) (cq D (mk1 D _ _ _)) _
    rw [e1, e2]
    refine ⟨h5.1, ?_⟩
    rw [P70.across_bit, ← hq.2]; cases s <;> cases (C.fl (.inl a)).2 <;> rfl
  · have hoc := C.isFl_oc hq
    have h2 : (sheet s M).acr i (C.fl q) = if (i = 0 ↔ cD D (dq D q) = true) then seam M (C.fl q) else P70.otherSeam M (C.fl q) := by
      have h3 : i = 0 ∨ i = 2 := by omega
      rcases h3 with rfl | rfl
      · rw [acr_zero]; simp only [hoc, true_iff]
      · rw [acr_two]
        by_cases h : cD D (dq D q) = true
        · rw [ite_eq_left (hoc.2 h), ite_eq_right (by simp [h])]
        · rw [ite_eq_right (fun h' => h (hoc.1 h')), ite_eq_left (by simp [h])]
    rw [h2]
    unfold stD
    rw [ite_eq_right h1]
    split_ifs
    · apply C.fl_eq
      obtain ⟨e1, e2⟩ := dq_mk D q (dq_un D q) (!cq D q)
      rw [e1, e2]; exact C.isFl_seam hq
    · apply C.fl_eq
      obtain ⟨e1, e2⟩ := dq_mk D q (fun h => dq_un D q ((crossed_dA D _).1 h)) (!cq D q)
      rw [e1, e2]; exact C.isFl_other hq

end CutOn
end CriticalFK.P486
