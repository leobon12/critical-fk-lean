import CriticalFK.P580Shape

/-! P580: the omitted-data inequalities of a record with a protected half (p. 186). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P580
open I01 S20

/-- The states of the omitted protected interval, both states of the crossing included. -/
def Range (forward : Bool) (A : Aperture) (u₁ u : ℕ) : Prop :=
  if forward then u₁ ≤ u ∧ u ≤ A.step+1 else A.step ≤ u ∧ u ≤ u₁

/-- Data on the aperture seen from the outer cut `u₁`. -/
structure Cleared (T : SegmentTrace) (H : ℤ) (forward : Bool) (A : Aperture) (u₁ : ℕ) (B : ℝ) :
    Prop where
  far : ∀ u ≤ T.steps.length, Range forward A u₁ u →
    B < |((T.height u - H : ℤ) : ℝ)| ∧ B < |((H - T.floor u : ℤ) : ℝ)|
  inside : ∀ u, (if forward then u₁ ≤ u ∧ u ≤ A.step else
    (if A.kind = .initialWall then 0 else A.step+1) ≤ u ∧ u ≤ u₁) → T.Inside H u
  future : forward = true → u₁ ≤ A.step ∧ A.step ≤ T.steps.length ∧
    (A.kind ≠ .survivor → A.step+1 ≤ T.steps.length) ∧ A.kind ≠ .initialWall
  past : forward = false → u₁ ≤ T.steps.length ∧ (A.kind ≠ .initialWall → A.step+1 ≤ u₁) ∧
    (A.kind = .initialWall → A.step = 0) ∧ A.kind ≠ .survivor

theorem Cleared.signed {T : SegmentTrace} {H : ℤ} {f : Bool} {A : Aperture} {u₁ : ℕ} {B : ℝ}
    (h : Cleared T H f A u₁ B) {u : ℕ} (hu : u ≤ T.steps.length) (hr : Range f A u₁ u)
    (hi : T.Inside H u) : B < ((T.height u - H : ℤ) : ℝ) ∧ B < ((H - T.floor u : ℤ) : ℝ) := by
  obtain ⟨h1,h2⟩ := h.far u hu hr
  obtain ⟨h3,h4⟩ := hi
  rw [abs_of_pos (by exact_mod_cast sub_pos.2 h4)] at h1
  rw [abs_of_pos (by exact_mod_cast sub_pos.2 h3)] at h2
  exact ⟨h1,h2⟩

theorem Cleared.wide {T : SegmentTrace} {H : ℤ} {f : Bool} {A : Aperture} {u₁ : ℕ} {B : ℝ}
    (h : Cleared T H f A u₁ B) (u : ℕ) (hu : if f then u₁ ≤ u ∧ u ≤ A.step else
      (if A.kind = .initialWall then 0 else A.step+1) ≤ u ∧ u ≤ u₁) :
    B < ((T.height u - H : ℤ) : ℝ) ∧ B < ((H - T.floor u : ℤ) : ℝ) := by
  have hi := h.inside u hu
  cases f with
  | true =>
    simp only [ite_true] at hu
    exact h.signed (hu.2.trans (h.future rfl).2.1)
      (by simp only [Range, ite_true]; omega) hi
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hu
    obtain ⟨h1,h2,h3,-⟩ := h.past rfl
    refine h.signed (hu.2.trans h1) ?_ hi
    simp only [Range, Bool.false_eq_true, ite_false]
    refine ⟨?_,hu.2⟩
    split_ifs at hu with hw
    · rw [h3 hw]; omega
    · omega

theorem toNat_gt {B : ℝ} {x : ℤ} (h : B < x) : B < (x.toNat : ℝ) :=
  h.trans_le (by exact_mod_cast Int.self_le_toNat x)

section Record
variable {e : PassageCase} {D : ℚ} {j : ℕ} (he : e.regime = reg D j) {r P : ℝ}
  {z : FiniteBalancedSample} {w : PassageView} (hT : w.trace = balancedTrace z.code)
  {dips : S21.Bit → Prop} (hS : Shape j D e.bound dips (labelPath z) w.base r P)
  {K : ℝ} (hP : Placed z w.base j r P K)
include he hT hS hP

theorem half_buffered (hD : 0 < D) (hM : 0 < e.bound) (hK : K = 24*D + 4*e.bound + 20) {grid : ℕ}
    (hg : (grid:ℝ) < windowInner j * r) (hk : e.kind ≠ .none) (hfit : w.Fits e)
    (hc : Cleared w.trace (w.label e) e.half.forward w.aperture
      (if e.half.forward then w.base + outerCut e r true else w.base - outerCut e r false)
      (12*D*P))
    (hwall : e.kind = .initialWall ↔ w.aperture.kind = .initialWall)
    (hhelp : e.hasHelper = true → ∃ q, w.charge = some q ∧
      (((Finset.range (helperInner e r + 1)).sup fun i =>
        (Finset.univ : Finset (Fin 2)).sup fun a => (q.run.path q.tail i a).natAbs : ℕ) : ℝ) <
          (e.regime.v : ℝ)/5 * P ∧
      |(q.offset : ℝ)| < (e.regime.v : ℝ)/10 * P ∧
      (e.regime.D : ℝ) * P < q.before.margin (w.trace.fillingAt w.aperture.step) q.slot false ∧
      (e.regime.D : ℝ) * P < q.before.margin (w.trace.fillingAt w.aperture.step) q.slot true ∧
      ¬ q.run.trace.steps.length < helperOuterCut e r ∧
      (e.regime.separation : ℝ) * P < ((leastOn 0 (helperOuterCut e r)
        (fun u => q.run.trace.height u - q.run.trace.floor u) 0 - 2 * recordBound e P : ℤ) : ℝ))
    (hhk : e.hasHelper = false → e.kind = .initialWall) :
    S20.Buffered e.regime r P (buffersOf e r P grid w) e.hasHelper (decide (e.kind ≠ .none)) false := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP.unit
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨h1,h2⟩ := main_buffers he hT hS hP hD hM hK
  obtain ⟨hio,ho,hl1,hl2⟩ := cuts he hT hS hP
  have hl : w.trace.steps.length = z.word.length := by rw [hT, main_length]
  have hx : (e.regime.exterior : ℝ) = 11*D ∧ (e.regime.inset : ℝ) = D/300 ∧ (e.regime.D : ℝ) = D ∧
      (e.regime.separation : ℝ) = 3*D := by
    rw [he]; simp [reg]
  have hoj : (e.regime.outerBefore : ℝ) = windowOuter j ∧
      (e.regime.outerAfter : ℝ) = windowOuter j ∧ (e.regime.eta : ℝ) = windowInner j := by
    rw [he]; simp only [reg, windowOuter, windowInner]; push_cast; exact ⟨rfl,rfl,rfl⟩
  have hDP : 0 < D*P := mul_pos hD' hP0
  have hbig : (e.regime.exterior : ℝ) * P <
      ((⌈((e.regime.exterior : ℝ) + e.regime.inset + 1) * P⌉ + 1 : ℤ) : ℝ) := by
    have := Int.le_ceil (((e.regime.exterior : ℝ) + e.regime.inset + 1) * P)
    push_cast
    rw [hx.1, hx.2.1] at this ⊢
    nlinarith
  have hE : (e.regime.exterior : ℝ) * P < 12*D*P := by rw [hx.1]; nlinarith
  have hw := hc.wide
  have hends : ∀ u ≤ w.trace.steps.length, Range e.half.forward w.aperture
      (if e.half.forward then w.base + outerCut e r true else w.base - outerCut e r false) u →
      (e.regime.exterior : ℝ) * P < ((min |w.label e - w.trace.height u|
        |w.label e - w.trace.floor u| : ℤ) : ℝ) := by
    intro u hu hr
    obtain ⟨h3,h4⟩ := hc.far u hu hr
    rw [Int.cast_min, Int.cast_abs, Int.cast_abs, ← neg_sub (w.trace.height u), Int.cast_neg, abs_neg]
    exact lt_min (hE.trans h3) (hE.trans h4)
  unfold buffersOf
  rw [ite_eq_right (not_not.2 hfit)]
  refine ⟨zero_lt_one.trans_le hP.time, hP0, by simpa using h1, ?_, ?_, ?_, by rw [hoj.2.2]; exact hg,
    ?_, ?_⟩
  · intro hh
    obtain ⟨q,hq,h3,h4,-⟩ := hhelp hh
    simp only [hh, hq, ite_true, Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false,
      sub_zero]
    exact ⟨h3,h4⟩
  · intro i
    dsimp only
    rw [ite_eq_right (by simp), add_zero]
    by_cases hi3 : i = 3
    · rw [ite_eq_left hi3]; exact h2
    rw [ite_eq_right hi3, ite_eq_right hk]
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0]
      refine lt_leastOn (fun u h5 h6 => hE.trans (hw u ?_).1) (Or.inr hbig)
      cases hf : e.half.forward <;> simp only [hf, ite_true, Bool.false_eq_true, ite_false] at h5 h6 ⊢ <;>
        exact ⟨h5,h6⟩
    rw [ite_eq_right hi0]
    by_cases hi1 : i = 1
    · rw [ite_eq_left hi1]
      refine lt_leastOn (fun u h5 h6 => hE.trans (hw u ?_).2) (Or.inr hbig)
      cases hf : e.half.forward <;> simp only [hf, ite_true, Bool.false_eq_true, ite_false] at h5 h6 ⊢ <;>
        exact ⟨h5,h6⟩
    rw [ite_eq_right hi1]
    cases hf : e.half.forward with
    | true =>
      obtain ⟨h5,h6,h7,h8⟩ := hc.future hf
      rw [hf, ite_eq_left rfl] at h5
      by_cases hs : w.aperture.kind = .survivor
      · rw [ite_eq_left (Or.inr hs)]
        exact hends _ h6 (by simp only [Range, hf, ite_true]; omega)
      · rw [ite_eq_right (by tauto), Int.cast_min]
        exact lt_min (hends _ h6 (by simp only [Range, hf, ite_true]; omega))
          (hends _ (h7 hs) (by simp only [Range, hf, ite_true]; omega))
    | false =>
      obtain ⟨h5,h6,h7,h8⟩ := hc.past hf
      rw [hf, ite_eq_right (by simp)] at h5 h6
      by_cases hs : w.aperture.kind = .initialWall
      · rw [ite_eq_left (Or.inl hs)]
        have := h7 hs
        exact hends _ (by omega) (by
          simp only [Range, hf, ite_false, Bool.false_eq_true]; omega)
      · rw [ite_eq_right (by tauto), Int.cast_min]
        have := h6 hs
        exact lt_min (hends _ (by omega) (by
            simp only [Range, hf, ite_false, Bool.false_eq_true]; omega))
          (hends _ (by omega) (by simp only [Range, hf, ite_false, Bool.false_eq_true]; omega))
  · intro _
    simp only [Bool.false_eq_true, ite_false, add_zero]
    cases hh : e.hasHelper with
    | true =>
      obtain ⟨q,hq,-,-,h5,h6,h7,h8⟩ := hhelp hh
      have hnw : e.kind ≠ .initialWall := by
        intro hw; simp [PassageCase.hasHelper, hw] at hh
      simp only [hq, hnw, ite_true, ite_false, Option.map_some, Option.getD_some, h7]
      exact ⟨h5,h6,toNat_gt h8⟩
    | false =>
      have hw' := hhk hh
      have hA := hwall.1 hw'
      simp only [hw', ite_true, Bool.false_eq_true, ite_false]
      have hf : e.half.forward = false := by
        by_contra hf
        exact (hc.future (by simpa using hf)).2.2.2 hA
      obtain ⟨h5,h6⟩ := hw 0 (by simp [hf, hA])
      refine ⟨toNat_gt (lt_trans ?_ h5), toNat_gt (lt_trans ?_ h6), ?_⟩
      · rw [hx.2.2.1]; nlinarith
      · rw [hx.2.2.1]; nlinarith
      · have h7 := Nat.le_ceil (((e.regime.separation : ℝ) + e.regime.inset) * P)
        push_cast
        have h8 : (0:ℝ) ≤ ((⌈((e.regime.exterior : ℝ) + e.regime.inset + 1) * P⌉ + 1).toNat : ℝ) :=
          Nat.cast_nonneg _
        rw [hx.2.1, hx.2.2.2] at h7 ⊢
        rw [hx.2.1] at h8
        nlinarith
  · rw [hoj.1]
    have := hP.left
    simp only [Nat.cast_zero, zero_add, Int.cast_natCast] at this ⊢
    exact this
  · rw [hoj.2.1]
    have := hP.right
    dsimp only
    rw [hl]
    simp only [Nat.cast_zero, add_zero, Int.cast_natCast] at this ⊢
    exact this

/-- The outer value on the protected half is large. -/
theorem half_large (hD : 0 < D) 
    (hl : w.label e = w.trace.label w.base e.half.coordinate)
    (hc : Cleared w.trace (w.label e) e.half.forward w.aperture
      (if e.half.forward then w.base + outerCut e r true else w.base - outerCut e r false)
      (12*D*P)) :
    ((e.regime.exterior : ℝ) + 2*e.regime.inset) * P <
      cutValue (passageRecord e r P w) e.half (cutLength e r e.half.forward) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP.unit
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hDP : 0 < D*P := mul_pos hD' hP0
  obtain ⟨hio,ho,hl1,hl2⟩ := cuts he hT hS hP
  have hlen : w.trace.steps.length = z.word.length := by rw [hT, main_length]
  rw [value_record he hT hS hP _ le_rfl]
  have hx : ((e.regime.exterior : ℝ) + 2*e.regime.inset) * P < 12*D*P := by
    rw [he]; simp only [reg]; push_cast; nlinarith
  refine hx.trans ?_
  have hsum : innerCut e r + cutLength e r e.half.forward = outerCut e r e.half.forward := by
    unfold cutLength; have := hio e.half.forward; omega
  rw [hsum]
  have key : ∀ u : ℕ, u ≤ z.word.length → (u:ℤ) = w.base + directionSign e.half.forward *
      (outerCut e r e.half.forward : ℕ) →
      12*D*P < ((w.trace.height u - w.label e : ℤ) : ℝ) ∧
        12*D*P < ((w.label e - w.trace.floor u : ℤ) : ℝ) →
      12*D*P < (incr (labelPath z) w.base e.half (outerCut e r e.half.forward) : ℝ) := by
    intro u hu h3 h4
    have h5 : (incr (labelPath z) w.base e.half (outerCut e r e.half.forward)) =
        if e.half.coordinate = 0 then w.trace.height u - w.label e else w.label e - w.trace.floor u := by
      unfold incr
      rw [← h3, labelPath_difference, ← main_path z (by exact_mod_cast hu),
        ← main_path z (by exact_mod_cast (by omega)), hl, hT]
      by_cases hb : e.half.coordinate = 0
      · simp only [hb, ite_true, SegmentTrace.label, SegmentTrace.height]
      · have hb' : e.half.coordinate = 1 := by omega
        simp only [hb', one_ne_zero, ite_false, SegmentTrace.label, SegmentTrace.floor]
        ring
    rw [h5]
    split_ifs
    · exact h4.1
    · exact h4.2
  cases hf : e.half.forward with
  | true =>
    have h3 := hc.wide (w.base + outerCut e r true) (by
      have := (hc.future hf).1
      rw [hf, ite_eq_left rfl] at this
      simp only [hf, ite_true]; exact ⟨le_rfl,this⟩)
    rw [hf] at key
    exact key (w.base + outerCut e r true) hl2.le (by simp [directionSign]) h3
  | false =>
    have h3 := hc.wide (w.base - outerCut e r false) (by
      obtain ⟨-,h5,h6,-⟩ := hc.past hf
      rw [hf, ite_eq_right (by simp)] at h5
      simp only [hf, ite_false, Bool.false_eq_true]
      refine ⟨?_,le_rfl⟩
      split_ifs with hw
      · omega
      · exact h5 hw)
    rw [hf] at key
    exact key (w.base - outerCut e r false) (by omega) (by
      simp only [directionSign, Bool.false_eq_true, ite_false]; omega) h3

end Record

end CriticalFK.P580
