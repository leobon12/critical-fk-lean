import CriticalFK.P70

/-! P489: which flags contain a given point of the flag sphere. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P489
open ST1 S03

variable {n : ℕ+}

/-- A function on flags which does not change across the sides through `p` is a function of the point. -/
theorem fiber {X : Type*} {σ : Rotation n} {p p' : Triangle} (w : Flag n → X)
    (hw : ∀ i, barycentric p i = 0 → ∀ t, w (across σ i t) = w t) {t t' : Flag n}
    (h : flagInclusion σ t p = flagInclusion σ t' p') : p' = p ∧ w t' = w t := by
  have h' : Relation.EqvGen (FlagGluing σ) (t, p) (t', p') := Quotient.exact h
  have key : ∀ x y : Flag n × Triangle, Relation.EqvGen (FlagGluing σ) x y → x.2 = y.2 ∧ (x.2 = p → w x.1 = w y.1) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨rfl, fun hx => (hw i (hx ▸ hi) _).symm⟩
    | refl x => exact ⟨rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.trans hy)).symm⟩
    | trans x y z _ _ ih ih' => exact ⟨ih.1.trans ih'.1, fun hx => (ih.2 hx).trans (ih'.2 (ih.1 ▸ hx))⟩
  exact ⟨(key _ _ h').1.symm, ((key _ _ h').2 rfl).symm⟩

theorem spot_injective (σ : Rotation n) (t : Flag n) : Function.Injective (flagInclusion σ t) := fun _ _ h =>
  ((fiber (fun _ => ()) (fun _ _ _ => rfl) h).1).symm

theorem spot_continuous (σ : Rotation n) (t : Flag n) : Continuous (flagInclusion σ t) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem spot_across (σ : Rotation n) (t : Flag n) {i : Fin 3} {p : Triangle} (h : barycentric p i = 0) :
    flagInclusion σ (across σ i t) p = flagInclusion σ t p :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, h, rfl⟩)).symm

theorem bary_sum (p : Triangle) : barycentric p 0 + barycentric p 1 + barycentric p 2 = 1 := by
  simp only [barycentric, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem bary_nonneg (p : Triangle) (i : Fin 3) : 0 ≤ barycentric p i := by
  obtain ⟨⟨x, y⟩, h0, h1, h2⟩ := p
  fin_cases i <;> simp only [barycentric] <;> simp at h0 h1 h2 ⊢ <;> linarith

theorem corner_of_bary {p : Triangle} {i : Fin 3} (h : ∀ j, j ≠ i → barycentric p j = 0) : p = triangleCorner i := by
  have h3 := bary_sum p
  have a0 := h 0; have a1 := h 1; have a2 := h 2
  apply Subtype.ext; apply Prod.ext <;> fin_cases i <;>
    simp [barycentric, triangleCorner] at a0 a1 a2 h3 ⊢ <;> linarith

theorem bary_corner (i j : Fin 3) : barycentric (triangleCorner i) j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [barycentric, triangleCorner]

/-! Sides of a flag: the seam to the other half of its triangle, the base, and the link (side 1). -/

/-- The edge under the flag belongs to the open set. -/
def occ (M : Decorated n) (t : Flag n) : Prop := t.1.1 ∈ M.2

/-- Index of the seam and of the base side. -/
def si (M : Decorated n) (t : Flag n) : Fin 3 := if occ M t then 0 else 2
def bi (M : Decorated n) (t : Flag n) : Fin 3 := if occ M t then 2 else 0
/-- The flag beyond the base. -/
def base (M : Decorated n) (t : Flag n) : Flag n := across M.1.val (bi M t) t

theorem edge_flip (d : Dart n) : (edgeFlip n d).1 = d.1 := rfl
theorem edge_flip_flip (d : Dart n) : edgeFlip n (edgeFlip n d) = d := by rcases d with ⟨i, _ | _⟩ <;> rfl

variable (M : Decorated n) (t : Flag n)

theorem across_zero : across M.1.val 0 t = (edgeFlip n t.1, !t.2) := rfl
theorem across_two : across M.1.val 2 t = (t.1, !t.2) := rfl
theorem seam_eq : seam M t = across M.1.val (si M t) t := by
  unfold seam si occ; split_ifs <;> rfl

theorem occ_zero : occ M (across M.1.val 0 t) ↔ occ M t := Iff.rfl
theorem occ_two : occ M (across M.1.val 2 t) ↔ occ M t := Iff.rfl
theorem occ_seam : occ M (seam M t) ↔ occ M t := by
  rw [seam_eq]; unfold si; split_ifs
  · exact occ_zero M t
  · exact occ_two M t
theorem occ_base : occ M (base M t) ↔ occ M t := by
  unfold base bi; split_ifs
  · exact occ_two M t
  · exact occ_zero M t
theorem si_seam : si M (seam M t) = si M t := by unfold si; simp only [occ_seam]
theorem bi_seam : bi M (seam M t) = bi M t := by unfold bi; simp only [occ_seam]
theorem si_base : si M (base M t) = si M t := by unfold si; simp only [occ_base]
theorem bi_base : bi M (base M t) = bi M t := by unfold bi; simp only [occ_base]

theorem zero_zero : across M.1.val 0 (across M.1.val 0 t) = t := by
  simp only [across_zero, edge_flip_flip, Bool.not_not]
theorem two_two : across M.1.val 2 (across M.1.val 2 t) = t := by simp only [across_two, Bool.not_not]
theorem zero_two : across M.1.val 0 (across M.1.val 2 t) = across M.1.val 2 (across M.1.val 0 t) := rfl
theorem one_one : across M.1.val 1 (across M.1.val 1 t) = t := by
  obtain ⟨d, _ | _⟩ := t <;> simp [across]

theorem seam_seam : seam M (seam M t) = t := by
  rw [seam_eq M (seam M t), si_seam, seam_eq]; unfold si; split_ifs
  · exact zero_zero M t
  · exact two_two M t
theorem base_base : base M (base M t) = t := by
  rw [base, bi_base, base]; unfold bi; split_ifs
  · exact two_two M t
  · exact zero_zero M t
theorem seam_base : seam M (base M t) = base M (seam M t) := by
  rw [seam_eq, si_base, base, base, bi_seam, seam_eq]; unfold si bi; split_ifs <;> rfl

theorem seam_bit : (seam M t).2 = !t.2 := by rw [seam_eq]; unfold si; split_ifs <;> rfl
theorem base_bit : (base M t).2 = !t.2 := by unfold base bi; split_ifs <;> rfl
theorem link_bit : (across M.1.val 1 t).2 = !t.2 := by obtain ⟨d, _ | _⟩ := t <;> simp [across]

theorem si_bi (p : Triangle) (h1 : barycentric p (si M t) = 0) (h2 : barycentric p (bi M t) = 0) :
    p = triangleCorner 1 := by
  refine corner_of_bary fun j hj => ?_
  unfold si at h1; unfold bi at h2
  split_ifs at h1 h2 <;> fin_cases j <;> first | exact h1 | exact h2 | exact absurd rfl hj

/-- The flags at a point which is not on the link side. -/
theorem fiber_inner {t t' : Flag n} {p p' : Triangle} (hp : barycentric p 1 ≠ 0)
    (h : flagInclusion M.1.val t p = flagInclusion M.1.val t' p') : p' = p ∧
      (t' = t ∨ (barycentric p (si M t) = 0 ∧ t' = seam M t) ∨ (barycentric p (bi M t) = 0 ∧ t' = base M t) ∨
        (barycentric p (si M t) = 0 ∧ barycentric p (bi M t) = 0 ∧ t' = seam M (base M t))) := by
  let w : Flag n → Prop := fun u => (occ M u ↔ occ M t) ∧
    (u = t ∨ (barycentric p (si M t) = 0 ∧ u = seam M t) ∨ (barycentric p (bi M t) = 0 ∧ u = base M t) ∨
        (barycentric p (si M t) = 0 ∧ barycentric p (bi M t) = 0 ∧ u = seam M (base M t)))
  have step : ∀ i, barycentric p i = 0 → ∀ u, w u → w (across M.1.val i u) := by
    rintro i hi u ⟨ho, hu⟩
    have hi1 : i ≠ 1 := fun h => hp (h ▸ hi)
    have hsb : i = si M u ∨ i = bi M u := by
      unfold si bi; fin_cases i <;> split_ifs <;> simp at hi1 ⊢
    have hs' : si M u = si M t := by unfold si; simp only [ho]
    have hb' : bi M u = bi M t := by unfold bi; simp only [ho]
    rcases hsb with rfl | rfl
    · rw [← seam_eq]
      refine ⟨(occ_seam M u).trans ho, ?_⟩
      rw [hs'] at hi
      rcases hu with rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
      · exact .inr (.inl ⟨hi, rfl⟩)
      · exact .inl (seam_seam M t)
      · exact .inr (.inr (.inr ⟨hi, h1, rfl⟩))
      · exact .inr (.inr (.inl ⟨h2, seam_seam M _⟩))
    · refine ⟨(occ_base M u).trans ho, ?_⟩
      change (base M u = t ∨ _ ∨ _ ∨ _)
      rw [hb'] at hi
      rcases hu with rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
      · exact .inr (.inr (.inl ⟨hi, rfl⟩))
      · exact .inr (.inr (.inr ⟨h1, hi, (seam_base M t).symm⟩))
      · exact .inl (base_base M t)
      · exact .inr (.inl ⟨h1, by rw [seam_base]; exact base_base M _⟩)
  have inv : ∀ i, barycentric p i = 0 → ∀ u, across M.1.val i (across M.1.val i u) = u := by
    intro i hi u
    fin_cases i
    · exact zero_zero M u
    · exact one_one M u
    · exact two_two M u
  have h1 := fiber w (fun i hi u => propext ⟨fun hu => inv i hi u ▸ step i hi _ hu, step i hi u⟩) h
  exact ⟨h1.1, (h1.2.symm ▸ (⟨Iff.rfl, .inl rfl⟩ : w t) : w t').2⟩

/-- The flags at a point inside of the link side. -/
theorem fiber_link {t t' : Flag n} {p p' : Triangle} (h0 : barycentric p 0 ≠ 0) (h2 : barycentric p 2 ≠ 0)
    (h : flagInclusion M.1.val t p = flagInclusion M.1.val t' p') :
    p' = p ∧ (t' = t ∨ t' = across M.1.val 1 t) := by
  let w : Flag n → Prop := fun u => u = t ∨ u = across M.1.val 1 t
  have step : ∀ u, w u → w (across M.1.val 1 u) := by
    rintro u (rfl | rfl)
    · exact .inr rfl
    · exact .inl (one_one M t)
  have h1 := fiber w (fun i hi u => by
    fin_cases i
    · exact absurd hi h0
    · exact propext ⟨fun hu => one_one M u ▸ step _ hu, step u⟩
    · exact absurd hi h2) h
  exact ⟨h1.1, (h1.2.symm ▸ (.inl rfl : w t) : w t')⟩

end CriticalFK.P489
