import CriticalFK.P1503Read

/-! All strict buffers of the sample. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1503
open CriticalFK.I01 CriticalFK.P578

theorem least_gt {lo hi : ℕ} {f : ℕ → ℤ} {z : ℤ} {c : ℝ} (h : lo ≤ hi)
    (hf : ∀ s, lo ≤ s → s ≤ hi → c < f s) : c < leastOn lo hi f z := by
  have hn : (Finset.Icc lo hi).Nonempty := ⟨lo, Finset.mem_Icc.2 ⟨le_rfl,h⟩⟩
  unfold leastOn
  rw [dite_eq_left hn]
  obtain ⟨s,hs,h1⟩ := Finset.exists_mem_eq_inf' hn f
  rw [h1]
  obtain ⟨h2,h3⟩ := Finset.mem_Icc.1 hs
  exact hf s h2 h3

theorem sup_le_real {ι : Type*} {s : Finset ι} {f : ι → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, (f i : ℝ) ≤ c) : ((s.sup f : ℕ) : ℝ) ≤ c := by
  have h1 : s.sup f ≤ ⌊c⌋₊ := Finset.sup_le fun i hi => Nat.le_floor (h i hi)
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le hc)

theorem natAbs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

variable {e : PassageCase} {r P : ℝ} {R : PassageRecord} {T S : SegmentTrace}
  {t u n w s : ℕ} {runs : List ℕ} {J : S08.Filling} {a₁ : ℤ}

/-- The distances of the label to both ends, on both sides of the ring. -/
theorem ends_gt (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false)
    (Z : Sizes e P (protectedCut e r R) T.perimeter runs.length a₁) {v : ℕ}
    (hv : v = u ∨ (u < v ∧ v ≤ n)) :
    ((e.regime.exterior : ℝ) + e.regime.inset) * P <
      (min |T.label t e.half.coordinate - T.height v| |T.label t e.half.coordinate - T.floor v| : ℤ)
    := by
  have hnw : n ≤ w := by have := F.tw; have := F.base; omega
  have hu := F.un
  have h1 : ((e.regime.exterior : ℝ) + e.regime.inset) * P <
      |(side T e.half.coordinate (T.label t e.half.coordinate) v : ℝ)| := by
    rcases hv with rfl | ⟨h1,h2⟩
    · rw [lt_abs]; right; linarith [side_before F hf Z]
    · exact (side_mid F hf Z h1 h2).trans_le (le_abs_self _)
  have h2 : ((e.regime.exterior : ℝ) + e.regime.inset) * P <
      |(opposite T e.half.coordinate (T.label t e.half.coordinate) v : ℝ)| :=
    (opposite_big F Z (by omega)).trans_le (le_abs_self _)
  unfold side at h1
  unfold opposite at h2
  rw [Int.cast_min, Int.cast_abs, Int.cast_abs, lt_min_iff]
  by_cases h : e.half.coordinate = 0
  · rw [ite_eq_left h] at h1 h2
    exact ⟨by rwa [← abs_neg, ← Int.cast_neg, neg_sub], h2⟩
  · rw [ite_eq_right h] at h1 h2
    exact ⟨by rwa [← abs_neg, ← Int.cast_neg, neg_sub], h1⟩

theorem buffered {d : ℕ} (he : e.Valid d) (hr : 2 ≤ r) (hk : e.kind = .positive)
    (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false) (hJ : J.1 = runs.sum)
    (ht : t = centre e r)
    (Z : Sizes e P (protectedCut e r R) T.perimeter runs.length a₁)
    (hsum : (runs.length : ℝ) / 2 ≤ runs.sum)
    {y d₀ d₁ : ℤ} (C : Corners e P runs (ringIndex e r R a₁ runs.length) s y d₀ d₁)
    (hs : |((s : ℤ) - y : ℝ)| ≤ (sourceWidth e : ℝ) * P)
    {B : S20.RawBlock S20.DiskPayload} {G : List Move} (K : Run e r P B S G)
    (hS : S.perimeter = J.1) {tail : List S08.RawMove} :
    S20.Buffered e.regime r P (buffersOf e r P 0 ⟨T, t, ⟨.positive,u⟩, some (wholeCharge u
      (innerSlot runs (ringIndex e r R a₁ runs.length)) J s S tail)⟩) e.hasHelper
      (decide (e.kind ≠ .none)) true := by
  have hh : e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
  have hP0 : 0 < P := by linarith [Z.P1]
  have hvP := Z.v0
  have hiv := Z.iv
  have hnw : n ≤ w := by have := F.tw; have := F.base; omega
  have hnt := F.base
  have hun := F.un
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8⟩ := C.order
  obtain ⟨i1,-,-⟩ := C.slots
  have hx : innerSlot runs (ringIndex e r R a₁ runs.length) < J.1 := by rw [hJ]; omega
  have hsJ : s < J.1 := by rw [hJ]; omega
  have hrec : (recordBound e P : ℝ) < e.bound * P + 1 :=
    Nat.ceil_lt_add_one (by linarith [Z.q1, Z.q2, Z.i0, Z.xD, Z.Dv])
  have hbig := jump_big Z
  have hkl := Z.k1
  push_cast at hkl
  have hsw : (sourceWidth e : ℝ) * P < ((e.regime.v : ℝ)/10 - e.regime.inset) * P := by
    have : (sourceWidth e : ℝ) = ((e.regime.v : ℝ)/10 - e.regime.inset)/100 := by
      simp [sourceWidth]
    rw [this]; nlinarith
  have hlabel : ∀ q : Option Charge, (PassageView.mk T t ⟨.positive,u⟩ q).label e =
    T.label t e.half.coordinate := fun _ => rfl
  have hfits : (PassageView.mk T t ⟨.positive,u⟩ (some (wholeCharge u
      (innerSlot runs (ringIndex e r R a₁ runs.length)) J s S tail))).Fits e := by
    refine ⟨?_, fun _ => rfl⟩
    rw [ite_eq_right (by simp)]; exact hk.symm
  have hfill : T.fillingAt u = J := by unfold SegmentTrace.fillingAt; rw [F.step]; rfl
  have hc0 : (0 : ℝ) ≤ e.regime.outerBefore * r := by
    have : (0 : ℝ) < e.regime.outerBefore := by
      exact_mod_cast he.1.1.trans (he.1.2.1.trans_le (min_le_left _ _))
    nlinarith
  have hjB : ((e.regime.D : ℝ) + e.regime.inset) * P < J.1 := by
    rw [hJ, add_mul]
    linarith [Z.jmp, Z.S0, Z.xD, Z.q1, Z.q2, Z.i0, Z.P1, Z.Dv]
  unfold buffersOf
  rw [ite_eq_right (not_not.2 hfits)]
  simp only [hlabel, hh, hf, ite_true, Bool.false_eq_true, ite_false, hk, reduceCtorEq,
    Option.map_some, Option.getD_some, or_self]
  refine ⟨by linarith, hP0, ?_, fun _ => ⟨?_, ?_⟩, ?_, fun _ => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [ite_true]
    refine lt_of_le_of_lt (sup_le_real (c := (e.regime.v : ℝ)/10 * P) (by linarith) fun j hj =>
      sup_le_real (by linarith) fun a _ => ?_) (by linarith)
    rw [natAbs_real, Int.cast_sub]
    exact F.central j (abs_le.2 (Finset.mem_Icc.1 hj)) a
  · simp only [ite_true]
    refine lt_of_le_of_lt (sup_le_real (c := (e.regime.v : ℝ)/20 * P) (by linarith) fun j hj =>
      sup_le_real (by linarith) fun a _ => ?_) (by linarith)
    have hj' : j ≤ helperInner e r := by have := Finset.mem_range.1 hj; omega
    rw [natAbs_real, run_path _ _ _ _ (hj'.trans (K.le.trans K.long)), ← path_take]
    exact K.small j hj' a
  · simp only [ite_true]
    have h1 := offset_le (u := u) (S := S) (tail := tail) hx hsJ
    rw [i1] at h1
    have h2 : |((wholeCharge u (innerSlot runs (ringIndex e r R a₁ runs.length)) J s S tail).offset
        : ℝ)| ≤ |((s : ℤ) - y : ℝ)| := by exact_mod_cast h1
    exact h2.trans_lt (hs.trans_lt hsw)
  · intro j
    simp only [ite_true]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ite_false, ite_true]
      refine least_gt (by omega) fun v h1 h2 => ?_
      by_cases h : e.half.coordinate = 0
      · have := side_mid F hf Z (s := v) (by omega) (by omega)
        unfold side at this; rwa [ite_eq_left h] at this
      · have := opposite_big F Z (s := v) (by omega)
        unfold opposite at this; rwa [ite_eq_right h] at this
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_false, ite_true, one_ne_zero]
      refine least_gt (by omega) fun v h1 h2 => ?_
      by_cases h : e.half.coordinate = 0
      · have := opposite_big F Z (s := v) (by omega)
        unfold opposite at this; rwa [ite_eq_left h] at this
      · have := side_mid F hf Z (s := v) (by omega) (by omega)
        unfold side at this; rwa [ite_eq_right h] at this
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false]
      rw [Int.cast_min, lt_min_iff]
      exact ⟨ends_gt F hf Z (Or.inl rfl), ends_gt F hf Z (Or.inr ⟨by omega,by omega⟩)⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, ite_true]
      have h1 : 80 * ((jump e : ℝ) * P) < leastOn (t - outerCut e r false) (t + outerCut e r true)
          (fun u => T.height u - T.floor u) 0 := by
        refine least_gt (by omega) fun v h1 h2 => ?_
        have := width_big F Z (s := v) (by have := F.tw; omega)
        linarith [ext_pos Z, Z.q1, Z.q2, Z.P1, Z.i0, Z.xD, Z.Dv]
      push_cast at h1 ⊢
      linarith [ext_pos Z, Z.q1, Z.q2, Z.P1, Z.i0, Z.xD, Z.Dv]
  · rw [hfill]
    exact lt_of_lt_of_eq hjB (congrArg Nat.cast (margin_eq hx false).symm)
  · rw [hfill]
    exact lt_of_lt_of_eq hjB (congrArg Nat.cast (margin_eq hx true).symm)
  · have h0 : ¬ (wholeCharge u (innerSlot runs (ringIndex e r R a₁ runs.length)) J s S
        tail).run.trace.steps.length < helperOuterCut e r := not_lt.2 K.long
    simp only [ite_true]
    rw [ite_eq_right h0]
    have h1 : (jump e : ℝ) * P / 2 - 1 - 2 * (((e.bound : ℝ) + e.regime.v) * P) - 1 <
        leastOn 0 (helperOuterCut e r) (fun u => S.height u - S.floor u) 0 := by
      refine least_gt (Nat.zero_le _) fun v _ h2 => ?_
      have g1 := abs_le.1 (K.box v h2 0)
      have g2 := abs_le.1 (K.box v h2 1)
      rw [width_eq, hS, hJ]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    refine lt_of_lt_of_le (b := ((leastOn 0 (helperOuterCut e r) (fun u => S.height u - S.floor u) 0
      - 2 * recordBound e P : ℤ) : ℝ)) ?_ (by exact_mod_cast Int.self_le_toNat _)
    push_cast
    rw [add_mul] at h1 ⊢
    linarith [Z.jmp, Z.S0, Z.xD, Z.Dv, Z.q1, Z.q2, Z.i0, Z.P1]
  · have : (0 : ℝ) < e.regime.eta := by exact_mod_cast he.1.1
    simp only [Nat.cast_zero]; nlinarith
  · have h1 := Nat.lt_floor_add_one (((design e).time : ℝ) * r)
    have e1 : ((design e).time : ℝ) = e.regime.outerBefore + 1 := by simp [design]
    have h2 : (t : ℝ) = ⌊((design e).time : ℝ) * r⌋₊ := by rw [ht]; rfl
    rw [← h2, e1] at h1
    simp only [Nat.cast_zero, Int.cast_natCast]
    linarith
  · have h1 := Nat.lt_floor_add_one ((e.regime.outerAfter : ℝ) * r)
    have h2 : (outerCut e r true : ℝ) = ⌊(e.regime.outerAfter : ℝ) * r⌋₊ := by simp [outerCut]
    have h3 : r ≤ tailLength r := Nat.le_ceil r
    have h4 : (w : ℝ) = t + outerCut e r true + tailLength r := by exact_mod_cast F.tw
    have h5 : (w : ℝ) ≤ T.steps.length := by exact_mod_cast F.wT
    rw [← h2] at h1
    simp only [Nat.cast_zero, Int.cast_natCast]
    linarith

end CriticalFK.P1503
