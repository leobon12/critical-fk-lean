import CriticalFK.P486Level
import CriticalFK.P84Region
import CriticalFK.P84Disks
import CriticalFK.P70Colored

/-! P486: the flag sphere as a sheet, in the coordinates of either colour, and the common combinatorics of a disk with its collar. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84

/-! Coordinates of the red side: vertex and face are exchanged. -/

def sw (s : Bool) (p : Triangle) : Triangle := if s then ⟨(p.val.1, 1 - p.val.1 - p.val.2), by
  obtain ⟨h1, h2, h3⟩ := p.2
  exact ⟨h1, by change 0 ≤ 1 - p.val.1 - p.val.2; linarith, by change p.val.1 + (1 - p.val.1 - p.val.2) ≤ 1; linarith⟩⟩ else p
def ro (s : Bool) (i : Fin 3) : Fin 3 := if s then ![2, 1, 0] i else i

theorem sw_sw (s : Bool) (p : Triangle) : sw s (sw s p) = p := by
  cases s
  · rfl
  · exact Subtype.ext (Prod.ext rfl (by change 1 - p.val.1 - (1 - p.val.1 - p.val.2) = _; ring))
theorem sw_cont (s : Bool) : Continuous (sw s) := by
  cases s
  · exact continuous_id
  · exact Continuous.subtype_mk (by fun_prop) _
theorem bary_sw (s : Bool) (p : Triangle) (i : Fin 3) : barycentric (sw s p) (ro s i) = barycentric p i := by
  cases s
  · rfl
  · fin_cases i
    · change 1 - p.val.1 - p.val.2 = 1 - p.val.1 - p.val.2; rfl
    · rfl
    · change 1 - p.val.1 - (1 - p.val.1 - p.val.2) = p.val.2; ring

variable {n : ℕ+}

/-- Occupied in the coordinates of `s`. -/
def ocb (s : Bool) (M : Decorated n) (t : Flag n) : Bool := s ^^ decide (Occ M t)
def Oc (s : Bool) (M : Decorated n) (t : Flag n) : Prop := ocb s M t = true

theorem ro_ro (s : Bool) (i : Fin 3) : ro s (ro s i) = i := by cases s <;> fin_cases i <;> rfl

theorem ocb_across (s : Bool) (M : Decorated n) (t : Flag n) (i : Fin 3) (h : i ≠ 1) :
    ocb s M (across M.1.val (ro s i) t) = ocb s M t := by
  have h1 : ∀ j : Fin 3, j ≠ 1 → ocb s M (across M.1.val j t) = ocb s M t := by
    intro j hj
    unfold ocb
    have h2 : j = 0 ∨ j = 2 := by omega
    rcases h2 with rfl | rfl
    · rw [decide_eq_decide.2 (occ_across_zero M t)]
    · rw [decide_eq_decide.2 (occ_across_two M t)]
  apply h1
  cases s <;> fin_cases i <;> first | exact absurd rfl h | decide

theorem th_across (s : Bool) (M : Decorated n) (t : Flag n) (i : Fin 3) (p : Triangle) (h : barycentric p i = 0) :
    th s (ocb s M (across M.1.val (ro s i) t)) p = th s (ocb s M t) p := by
  by_cases hi : i = 1
  · subst hi; exact th_link s p h _ _
  · rw [ocb_across s M t i hi]
theorem thi_across (s : Bool) (M : Decorated n) (t : Flag n) (i : Fin 3) (p : Triangle) (h : barycentric p i = 0) :
    thi s (ocb s M (across M.1.val (ro s i) t)) p = thi s (ocb s M t) p := by
  by_cases hi : i = 1
  · subst hi; exact thi_link s p h _ _
  · rw [ocb_across s M t i hi]

/-- The coordinates of a flag for the colour `s`. -/
def co (s : Bool) (M : Decorated n) (t : Flag n) (p : Triangle) : Triangle := sw s (th s (ocb s M t) p)
def coi (s : Bool) (M : Decorated n) (t : Flag n) (p : Triangle) : Triangle := thi s (ocb s M t) (sw s p)
theorem co_coi (s : Bool) (M : Decorated n) (t : Flag n) (p : Triangle) : co s M t (coi s M t p) = p := by
  unfold co coi; rw [th_thi, sw_sw]
theorem coi_co (s : Bool) (M : Decorated n) (t : Flag n) (p : Triangle) : coi s M t (co s M t p) = p := by
  unfold co coi; rw [sw_sw, thi_th]
theorem co_cont (s : Bool) (M : Decorated n) (t : Flag n) : Continuous (co s M t) := (sw_cont s).comp (th_cont s _)

/-- The flag sphere in the coordinates of the colour `s` (`false` blue): the interfaces have height 1/3. -/
def sheet (s : Bool) (M : Decorated n) : Sheet (Flag n) (FlagSphere M.1.val) where
  acr i := across M.1.val (ro s i)
  inv i t := P70.across_involutive M.1.val _ t
  inc t p := flagInclusion M.1.val t (co s M t p)
  cont t := (continuous_quot_mk.comp (continuous_const.prodMk continuous_id)).comp (co_cont s M t)
  glue i t p h := by
    have h1 : co s M (across M.1.val (ro s i) t) p = co s M t p := congrArg (sw s) (th_across s M t i p h)
    rw [h1]
    exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨ro s i, by
      change barycentric (sw s _) _ = 0; rw [bary_sw]; exact th_side s _ p i h, rfl⟩)).symm
  lift := by
    intro Z f hf t p t' p' h
    have h1 : ∀ x y : Flag n × Triangle, Relation.EqvGen (FlagGluing M.1.val) x y →
        f x.1 (coi s M x.1 x.2) = f y.1 (coi s M y.1 y.2) := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        obtain ⟨i, hi, rfl⟩ := hr
        obtain ⟨j, rfl⟩ : ∃ j, i = ro s j := ⟨ro s i, (ro_ro s i).symm⟩
        have h3 : barycentric (sw s x.2) j = 0 := by rw [← bary_sw s, sw_sw]; exact hi
        have h4 : coi s M (across M.1.val (ro s j) x.1) x.2 = coi s M x.1 x.2 := thi_across s M x.1 j _ h3
        have h2 := hf j x.1 (coi s M x.1 x.2) (thi_side s _ _ j h3)
        change _ = f (across M.1.val (ro s j) x.1) (coi s M (across M.1.val (ro s j) x.1) x.2)
        rw [h4]; exact h2.symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have h2 := h1 (t, co s M t p) (t', co s M t' p') (Quotient.exact h)
    simpa only [coi_co] using h2

theorem inc_surj (s : Bool) (M : Decorated n) (x : FlagSphere M.1.val) : ∃ t p, (sheet s M).inc t p = x := by
  obtain ⟨⟨t, p⟩, rfl⟩ := Quotient.exists_rep x
  exact ⟨t, coi s M t p, congrArg (flagInclusion M.1.val t) (co_coi s M t p)⟩

theorem acr_zero (s : Bool) (M : Decorated n) (t : Flag n) : (sheet s M).acr 0 t = if Oc s M t then seam M t else P70.otherSeam M t := by
  cases s <;> by_cases h : t.1.1 ∈ M.2 <;> simp [Oc, ocb, sheet, ro, seam, P70.otherSeam, Occ, h]
theorem acr_two (s : Bool) (M : Decorated n) (t : Flag n) : (sheet s M).acr 2 t = if Oc s M t then P70.otherSeam M t else seam M t := by
  cases s <;> by_cases h : t.1.1 ∈ M.2 <;> simp [Oc, ocb, sheet, ro, seam, P70.otherSeam, Occ, h]
theorem acr_one (s : Bool) (M : Decorated n) (t : Flag n) : (sheet s M).acr 1 t = across M.1.val 1 t := by
  cases s <;> rfl

/-! The disk. -/
variable {k : ℕ} (D : Disk k)

def cD : DiskDart D → Bool := (disk_color D).choose
def Bd (d : DiskDart D) : Prop := ∃ i, boundaryDart D i = some d
theorem cD_col : Col (dA D) (dP D) (diskCrossed D) (cD D) := (disk_color D).choose_spec.1
theorem bd_col {d : DiskDart D} (h : Bd D d) : cD D d = true := (((disk_color D).choose_spec.2) _ _ h.choose_spec).1
theorem bd_un {d : DiskDart D} (h : Bd D d) : ¬ diskCrossed D d := (((disk_color D).choose_spec.2) _ _ h.choose_spec).2
theorem dA_dA (x : DiskDart D) : dA D (dA D x) = x := by
  rcases disk_cases D with ⟨-, h⟩ | ⟨r, c, h, -⟩
  · exact isEmptyElim x
  · exact h.invol x
theorem crossed_dA (x : DiskDart D) : diskCrossed D (dA D x) ↔ diskCrossed D x := by
  rw [(cD_col D).2, (cD_col D).2, dA_dA]; exact ne_comm
theorem cD_dA {x : DiskDart D} (h : ¬ diskCrossed D x) : cD D (dA D x) = cD D x := by
  rw [(cD_col D).2, not_not] at h; exact h.symm
theorem cD_dP {x : DiskDart D} (h : ¬ diskCrossed D x) : cD D (dP D x) = cD D x := by
  rw [← (cD_col D).1, cD_dA D h]

theorem bd_dP {d : DiskDart D} : Bd D (dP D d) ↔ Bd D d := by
  rcases disk_cases D with ⟨-, h⟩ | ⟨r, c, h, hb⟩
  · exact isEmptyElim d
  · constructor
    · rintro ⟨i, hi⟩
      rw [hb, Option.some.injEq] at hi
      have h1 : (dP D)^[i + k] r = dP D d := by
        have h2 := Function.iterate_minimalPeriod (f := dP D) (x := r)
        rw [h.per] at h2
        rw [Function.iterate_add_apply, h2, hi]
      obtain ⟨j, hj⟩ : ∃ j, i + k = j + 1 := ⟨i + k - 1, by have := h.pos; omega⟩
      rw [hj, Function.iterate_succ_apply'] at h1
      exact ⟨j, by rw [hb, (dP D).injective h1]⟩
    · rintro ⟨i, hi⟩
      rw [hb, Option.some.injEq] at hi
      exact ⟨i + 1, by rw [hb, Function.iterate_succ_apply', hi]⟩

/-- Flags of the triangles inside, given by the uncrossed side and the colour of the link. -/
abbrev KD := {d : DiskDart D // ¬ diskCrossed D d ∧ ¬ Bd D d} × Bool
abbrev BD := {d : DiskDart D // Bd D d}
def nxD (b : BD D) : BD D := ⟨dP D b.1, (bd_dP D).2 b.2⟩
def dq : KD D ⊕ (BD D × Bool) → DiskDart D := Sum.elim (fun a => a.1.1) (fun y => y.1.1)
def cq : KD D ⊕ (BD D × Bool) → Bool := Sum.elim (fun a => a.2) (fun y => y.2)
def mk1 (q : KD D ⊕ (BD D × Bool)) (d : DiskDart D) (x : Bool) : KD D ⊕ (BD D × Bool) :=
  if h : ¬ diskCrossed D d ∧ ¬ Bd D d then .inl (⟨d, h⟩, x) else q
def mk (q : KD D ⊕ (BD D × Bool)) (d : DiskDart D) (x : Bool) : KD D ⊕ (BD D × Bool) :=
  if h : Bd D d then .inr (⟨d, h⟩, x) else mk1 D q d x

/-- The crossed side with the colour of the flag, in the triangle on `u`. -/
def lk (u : DiskDart D) (x : Bool) : DiskDart D := if x = cD D u then dP D u else dP D (dP D u)
/-- The uncrossed side of the triangle of a crossed side. -/
def bas (a : DiskDart D) : DiskDart D := if diskCrossed D (dP D a) then dP D (dP D a) else dP D a

def stD (i : Fin 3) (q : KD D ⊕ (BD D × Bool)) : KD D ⊕ (BD D × Bool) :=
  if i = 1 then (if q.isLeft then mk1 D q (bas D (dA D (lk D (dq D q) (cq D q)))) (!cq D q) else q)
  else if (i = 0 ↔ cD D (dq D q) = true) then mk D q (dq D q) (!cq D q) else mk D q (dA D (dq D q)) (!cq D q)

theorem dq_un (q : KD D ⊕ (BD D × Bool)) : ¬ diskCrossed D (dq D q) := by
  rcases q with a | y
  · exact a.1.2.1
  · exact bd_un D y.1.2

theorem dq_mk1 (q) {d : DiskDart D} (h : ¬ diskCrossed D d ∧ ¬ Bd D d) (x : Bool) : dq D (mk1 D q d x) = d ∧ cq D (mk1 D q d x) = x := by
  unfold mk1; rw [dite_eq_left h]; exact ⟨rfl, rfl⟩
theorem dq_mk (q) {d : DiskDart D} (h : ¬ diskCrossed D d) (x : Bool) : dq D (mk D q d x) = d ∧ cq D (mk D q d x) = x := by
  by_cases hb : Bd D d
  · unfold mk; rw [dite_eq_left hb]; exact ⟨rfl, rfl⟩
  · unfold mk; rw [dite_eq_right hb]; exact dq_mk1 D q ⟨h, hb⟩ x
theorem dq_inj {q q' : KD D ⊕ (BD D × Bool)} (h : dq D q = dq D q') (h' : cq D q = cq D q') : q = q' := by
  rcases q with ⟨⟨a, h1⟩, x⟩ | ⟨⟨a, h1⟩, x⟩ <;> rcases q' with ⟨⟨a', h2⟩, x'⟩ | ⟨⟨a', h2⟩, x'⟩ <;>
    (change a = a' at h; change x = x' at h'; subst h h')
  · rfl
  · exact (h1.2 h2).elim
  · exact (h2.2 h1).elim
  · rfl

theorem core : Core (nxD D) (stD D) where
  nx_inj b b' h := Subtype.ext ((dP D).injective (congrArg Subtype.val h))
  nx_surj := by
    rintro ⟨d, hd⟩
    obtain ⟨d', rfl⟩ := (dP D).surjective d
    exact ⟨⟨d', (bd_dP D).1 hd⟩, rfl⟩
  zero b x := by
    have h1 : ((0 : Fin 3) = 0 ↔ cD D (dq D (.inr (b, x))) = true) := iff_of_true rfl (bd_col D b.2)
    unfold stD
    rw [ite_eq_right (by decide), ite_eq_left h1]
    exact dite_eq_left b.2
  base i a y h := by
    fin_cases i
    · exfalso
      unfold stD at h
      rw [ite_eq_right (by decide)] at h
      have hy : ∀ d x, mk D (.inl a) d x = .inr y → Bd D d := by
        intro d x h
        by_contra hb
        unfold mk at h
        rw [dite_eq_right hb] at h
        unfold mk1 at h
        split_ifs at h
      split_ifs at h with h1
      · exact a.1.2.2 (hy _ _ h)
      · have h2 := bd_col D (hy _ _ h)
        rw [cD_dA D (dq_un D _)] at h2
        exact h1 (iff_of_true rfl h2)
    · exfalso
      change mk1 D (.inl a) _ _ = _ at h
      unfold mk1 at h
      split_ifs at h
    · rfl

#print axioms core
#print axioms sheet
end CriticalFK.P486
