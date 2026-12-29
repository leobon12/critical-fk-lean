import CriticalFK.P486Arcs
import CriticalFK.P486Homeo
import CriticalFK.P191Disjoint

/-! P486: the collared disk as a subset of the flag sphere, its loop and its open part. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n : ℕ+} {k : ℕ}

/-- Predicates which respect the gluing. -/
theorem inv_iff {T X : Type} [TopologicalSpace X] (S : Sheet T X) {Q : T → Triangle → Prop}
    (h : ∀ i t p, barycentric p i = 0 → Q t p → Q (S.acr i t) p) {t p t' p'} (he : S.inc t p = S.inc t' p') : Q t p ↔ Q t' p' := by
  refine iff_of_eq (S.lift Q (fun i t p hi => propext ⟨fun h' => ?_, h i t p hi⟩) he)
  have := h i _ p hi h'
  rwa [S.inv] at this

theorem open_of_inv {T X : Type} [TopologicalSpace X] [T2Space X] [Finite T] (S : Sheet T X) (hs : ∀ x, ∃ t p, S.inc t p = x)
    {Q : T → Triangle → Prop} (h : ∀ i t p, barycentric p i = 0 → Q t p → Q (S.acr i t) p) (ho : ∀ t, IsOpen {p | Q t p}) :
    IsOpen {x | ∃ t p, Q t p ∧ S.inc t p = x} := by
  rw [← isClosed_compl_iff]
  have e : {x | ∃ t p, Q t p ∧ S.inc t p = x}ᶜ = ⋃ t, S.inc t '' {p | ¬ Q t p} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_image, not_exists, not_and]
    constructor
    · intro hx
      obtain ⟨t, p, rfl⟩ := hs x
      exact ⟨t, p, fun hq => hx t p hq rfl, rfl⟩
    · rintro ⟨t, p, hq, rfl⟩ t' p' hq' he
      exact hq ((inv_iff S h he).1 hq')
  rw [e]
  exact isClosed_iUnion_of_finite fun t => ((ho t).isClosed_compl.isCompact.image (S.cont t)).isClosed

/-- Points of the interfaces have height 1/3. -/
theorem onSeg_co (s : Bool) (M : Decorated n) (t : Flag n) (p : Triangle) :
    P191.OnSegment M t (co s M t p) ↔ ht (ocb s M t) p = 1/3 := by
  have h := ht_th s (ocb s M t) p
  have hp : ∀ u, ph u = 2/3 ↔ u = 1/3 := fun u => by
    rcases ph_cases u with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> constructor <;> intro h <;> linarith
  cases s
  · unfold P191.OnSegment co ocb ht
    by_cases ho : Occ M t <;> simp [ho, sw, th]
  · rw [ite_eq_left rfl] at h
    rw [← hp, ← h]
    unfold P191.OnSegment co
    by_cases ho : Occ M t
    · have h1 : ocb true M t = false := by simp [ocb, ho]
      rw [ite_eq_left ho, h1]
      change 1 - _ - _ = (1:ℝ)/3 ↔ _ + _ = (2:ℝ)/3
      constructor <;> intro h <;> linarith
    · have h1 : ocb true M t = true := by simp [ocb, ho]
      rw [ite_eq_right ho, h1]
      change (th true true p).val.1 + (1 - (th true true p).val.1 - (th true true p).val.2) = (1:ℝ)/3 ↔ (th true true p).val.2 = (2:ℝ)/3
      constructor <;> intro h <;> linarith

theorem ph_lt (u : ℝ) : ph u < 2/3 ↔ u < 1/3 := by
  rcases ph_cases u with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> constructor <;> intro h <;> linarith

/-- The blue part of a flag is low for `false` and high for `true`. -/
theorem blue_co (s : Bool) (M : Decorated n) (t : Flag n) (p : Triangle) :
    P84.BlueP M t (co s M t p) ↔ if s then 1/3 < ht (ocb s M t) p else ht (ocb s M t) p < 1/3 := by
  have h := ht_th s (ocb s M t) p
  cases s
  · unfold P84.BlueP co ocb ht
    by_cases ho : Occ M t <;> simp [ho, sw, th]
  · rw [ite_eq_left rfl] at h ⊢
    have h2 : 1/3 < ht (ocb true M t) p ↔ 2/3 < ph (ht (ocb true M t) p) := by
      rcases ph_cases (ht (ocb true M t) p) with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> constructor <;> intro h <;> linarith
    rw [h2, ← h]
    unfold P84.BlueP co
    by_cases ho : Occ M t
    · have h1 : ocb true M t = false := by simp [ocb, ho]
      rw [ite_eq_left ho, h1]
      change 1 - _ - _ < (1:ℝ)/3 ↔ (2:ℝ)/3 < _ + _
      constructor <;> intro h <;> linarith
    · have h1 : ocb true M t = true := by simp [ocb, ho]
      rw [ite_eq_right ho, h1]
      change (th true true p).val.1 + (1 - (th true true p).val.1 - (th true true p).val.2) < (1:ℝ)/3 ↔ (2:ℝ)/3 < (th true true p).val.2
      constructor <;> intro h <;> linarith

theorem ht_zero (o : Bool) {p : Triangle} (h : p.val.1 = 0) : ht o p = p.val.2 := by
  cases o
  · change p.val.1 + p.val.2 = _; rw [h, zero_add]
  · rfl
theorem ht_cont (o : Bool) : Continuous (ht o) := by
  cases o
  · change Continuous fun p : Triangle => p.val.1 + p.val.2; fun_prop
  · change Continuous fun p : Triangle => p.val.2; fun_prop

namespace CutOn
variable {s : Bool} {M : Decorated n} {D : Disk k} {R I : Type} {G : RingData R I} (C : CutOn s M D G)

def Ring (t : Flag n) : Prop := ∃ y, C.e (.inl t) = .inr y
def Inn (t : Flag n) : Prop := ∃ a, t = C.fl (.inl a)
def InO (t : Flag n) (p : Triangle) : Prop := C.Inn t ∨ C.Ring t ∧ ht (ocb s M t) p < 1/3
def OnL (t : Flag n) (p : Triangle) : Prop := C.Ring t ∧ ht (ocb s M t) p = 1/3
def InA (t : Flag n) (p : Triangle) : Prop := C.Inn t ∨ C.Ring t ∧ ht (ocb s M t) p ≤ 1/3
/-- The loop, the open and the closed collared disk. -/
def setL : Set (FlagSphere M.1.val) := {x | ∃ t p, C.OnL t p ∧ (sheet s M).inc t p = x}
def setO : Set (FlagSphere M.1.val) := {x | ∃ t p, C.InO t p ∧ (sheet s M).inc t p = x}
def setA : Set (FlagSphere M.1.val) := {x | ∃ t p, C.InA t p ∧ (sheet s M).inc t p = x}

theorem ring_rf (i : I) (x : Bool) : C.Ring (C.rf i x) := ⟨_, C.rf_spec i x⟩
theorem ring_iff {t : Flag n} : C.Ring t ↔ ∃ i x, t = C.rf i x :=
  ⟨fun ⟨y, h⟩ => ⟨y.1, y.2, C.rf_eq h⟩, fun ⟨i, x, h⟩ => h ▸ C.ring_rf i x⟩
theorem ring_one {t : Flag n} (h : C.Ring t) : C.Ring (across M.1.val 1 t) := by
  obtain ⟨⟨i, x⟩, h⟩ := h
  have h1 := C.flip (.inl t)
  rw [h] at h1
  cases x <;> exact ⟨_, h1⟩
theorem ring_seam {t : Flag n} (h : C.Ring t) : C.Ring (seam M t) := by
  obtain ⟨⟨i, x⟩, h⟩ := h; exact ⟨_, (C.ring_tri h).1⟩
theorem inn_not {t : Flag n} (h : C.Inn t) : ¬ C.Ring t := by
  rintro ⟨y, h1⟩
  obtain ⟨a, rfl⟩ := h
  rw [C.isFl_link (C.fl_spec (.inl a)) a.1.2.2 a.1.2.1] at h1
  cases h1
/-- An occupied ring flag lies on the disk. -/
theorem ring_oc {t : Flag n} (h : C.Ring t) (ho : Oc s M t) : ∃ y, t = C.fl (.inr y) := by
  obtain ⟨i, x, rfl⟩ := C.ring_iff.1 h
  obtain ⟨d, hd⟩ := (C.base i).1 ((C.rf_oc i x).1 ho)
  have hb : Bd D d := (C.bd d).2 ⟨i, hd⟩
  refine ⟨(⟨d, hb⟩, x), ?_⟩
  rw [← C.rf_fl ⟨d, hb⟩ x, ← C.ix_eq (b := ⟨d, hb⟩) hd]
theorem fl_ring (y : BD D × Bool) : C.Ring (C.fl (.inr y)) := by rw [← C.rf_fl]; exact C.ring_rf _ _
theorem fl_oc (y : BD D × Bool) : Oc s M (C.fl (.inr y)) := (C.isFl_oc (C.fl_spec _)).2 (bd_col D y.1.2)

theorem inA_iff {t : Flag n} {p : Triangle} : C.InA t p ↔ C.InO t p ∨ C.OnL t p := by
  unfold InA InO OnL
  constructor
  · rintro (h | ⟨h, h1⟩)
    · exact Or.inl (Or.inl h)
    · rcases h1.eq_or_lt with h2 | h2
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h2⟩)
  · rintro ((h | ⟨h, h1⟩) | ⟨h, h1⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, h1.le⟩
    · exact Or.inr ⟨h, h1.le⟩

/-- Crossing a side `i ≠ 1`. -/
theorem acr_cases (t : Flag n) (i : Fin 3) (hi : i ≠ 1) : ocb s M ((sheet s M).acr i t) = ocb s M t ∧
    ((sheet s M).acr i t = seam M t ∨ (i = 2 ∧ Oc s M t) ∨ (i = 0 ∧ ¬ Oc s M t)) := by
  refine ⟨ocb_across s M t i hi, ?_⟩
  have h : i = 0 ∨ i = 2 := by omega
  rcases h with rfl | rfl
  · rw [acr_zero]; by_cases ho : Oc s M t
    · exact Or.inl (ite_eq_left ho)
    · exact Or.inr (Or.inr ⟨rfl, ho⟩)
  · rw [acr_two]; by_cases ho : Oc s M t
    · exact Or.inr (Or.inl ⟨rfl, ho⟩)
    · exact Or.inl (ite_eq_right ho)

theorem ht_last {t : Flag n} {p : Triangle} {i : Fin 3} (h : barycentric p i = 0) (hc : (i = 2 ∧ Oc s M t) ∨ (i = 0 ∧ ¬ Oc s M t)) :
    ht (ocb s M t) p = if Oc s M t then 0 else 1 := by
  rcases hc with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · have ho' : ocb s M t = true := ho
    have h1 : p.val.2 = 0 := h
    rw [ite_eq_left ho, ho']; exact h1
  · have ho' : ocb s M t = false := by simpa [Oc] using ho
    have h1 : 1 - p.val.1 - p.val.2 = 0 := h
    rw [ite_eq_right ho, ho']; change p.val.1 + p.val.2 = 1; linarith

theorem onL_step (i : Fin 3) (t : Flag n) (p : Triangle) (h : barycentric p i = 0) (hq : C.OnL t p) : C.OnL ((sheet s M).acr i t) p := by
  obtain ⟨h1, h2⟩ := hq
  by_cases hi : i = 1
  · subst hi
    have h0 : p.val.1 = 0 := h
    rw [ht_zero _ h0] at h2
    rw [acr_one]
    exact ⟨C.ring_one h1, by rw [ht_zero _ h0, h2]⟩
  · obtain ⟨h3, h4 | h4⟩ := acr_cases (s := s) (M := M) t i hi
    · exact ⟨by rw [h4]; exact C.ring_seam h1, by rw [h3]; exact h2⟩
    · rw [ht_last h h4] at h2
      split_ifs at h2 <;> norm_num at h2

theorem inO_step (i : Fin 3) (t : Flag n) (p : Triangle) (h : barycentric p i = 0) (hq : C.InO t p) : C.InO ((sheet s M).acr i t) p := by
  have hfl : ∀ q, (∀ y, stD D i q = .inr y → i = 2) → (i = 1 → q.isLeft) → C.InO ((sheet s M).acr i (C.fl q)) p := by
    intro q h1 h2
    rw [C.fl_step i q h2]
    rcases h3 : stD D i q with a | y
    · exact Or.inl ⟨a, rfl⟩
    · refine Or.inr ⟨C.fl_ring y, ?_⟩
      obtain rfl := h1 y h3
      have h4 : ocb s M (C.fl (.inr y)) = true := C.fl_oc y
      have h5 : p.val.2 = 0 := h
      rw [h4]; change p.val.2 < 1/3; rw [h5]; norm_num
  rcases hq with ⟨a, rfl⟩ | ⟨h1, h2⟩
  · exact hfl _ (fun y hy => (core D).base i a y hy) (fun _ => rfl)
  · by_cases hi : i = 1
    · subst hi
      have h0 : p.val.1 = 0 := h
      rw [ht_zero _ h0] at h2
      rw [acr_one]
      exact Or.inr ⟨C.ring_one h1, by rw [ht_zero _ h0]; exact h2⟩
    · obtain ⟨h3, h4 | h4⟩ := acr_cases (s := s) (M := M) t i hi
      · exact Or.inr ⟨by rw [h4]; exact C.ring_seam h1, by rw [h3]; exact h2⟩
      · rcases h4 with ⟨rfl, ho⟩ | h4
        · obtain ⟨y, rfl⟩ := C.ring_oc h1 ho
          exact hfl _ (fun _ _ => rfl) (fun h => (hi h).elim)
        · rw [ht_last h (Or.inr h4), ite_eq_right h4.2] at h2; norm_num at h2

theorem mem_L {t : Flag n} {p : Triangle} : (sheet s M).inc t p ∈ C.setL ↔ C.OnL t p :=
  ⟨fun ⟨_, _, h, he⟩ => (inv_iff (sheet s M) C.onL_step he).1 h, fun h => ⟨t, p, h, rfl⟩⟩
theorem mem_O {t : Flag n} {p : Triangle} : (sheet s M).inc t p ∈ C.setO ↔ C.InO t p :=
  ⟨fun ⟨_, _, h, he⟩ => (inv_iff (sheet s M) C.inO_step he).1 h, fun h => ⟨t, p, h, rfl⟩⟩
theorem setA_eq : C.setA = C.setO ∪ C.setL := by
  ext x; constructor
  · rintro ⟨t, p, h, rfl⟩
    rcases C.inA_iff.1 h with h | h
    · exact Or.inl ⟨t, p, h, rfl⟩
    · exact Or.inr ⟨t, p, h, rfl⟩
  · rintro (⟨t, p, h, rfl⟩ | ⟨t, p, h, rfl⟩)
    · exact ⟨t, p, C.inA_iff.2 (Or.inl h), rfl⟩
    · exact ⟨t, p, C.inA_iff.2 (Or.inr h), rfl⟩
theorem mem_A {t : Flag n} {p : Triangle} : (sheet s M).inc t p ∈ C.setA ↔ C.InA t p := by
  rw [setA_eq, mem_union, C.mem_L, C.mem_O, C.inA_iff]
theorem disj_OL : Disjoint C.setO C.setL := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, p, h, rfl⟩ h'
  obtain ⟨h1, h2⟩ := C.mem_L.1 h'
  rcases h with h | ⟨-, h⟩
  · exact C.inn_not h h1
  · linarith
theorem setA_diff : C.setA \ C.setL = C.setO := by
  rw [setA_eq, union_sdiff_right]; exact C.disj_OL.sdiff_eq_left
theorem open_O : IsOpen C.setO := by
  have := P70.flagSphere_t2 M.1.val
  refine open_of_inv (sheet s M) (inc_surj s M) C.inO_step fun t => ?_
  have e : {p | C.InO t p} = {_p | C.Inn t} ∪ ({_p | C.Ring t} ∩ {p | ht (ocb s M t) p < 1/3}) := rfl
  rw [e]
  exact isOpen_const.union (isOpen_const.inter (isOpen_lt (ht_cont _) continuous_const))

theorem closed_A : IsClosed C.setA := by
  have := P70.flagSphere_t2 M.1.val
  have e : C.setA = ⋃ t, (sheet s M).inc t '' {p | C.InA t p} := by
    ext x; simp only [setA, mem_ofPred_eq, mem_iUnion, mem_image]
  rw [e]
  refine isClosed_iUnion_of_finite fun t => (IsClosed.isCompact ?_).image ((sheet s M).cont t) |>.isClosed
  have e : {p | C.InA t p} = {_p | C.Inn t} ∪ ({_p | C.Ring t} ∩ {p | ht (ocb s M t) p ≤ 1/3}) := rfl
  rw [e]
  exact isClosed_const.union (isClosed_const.inter (isClosed_le (ht_cont _) continuous_const))

end CutOn
end CriticalFK.P486
