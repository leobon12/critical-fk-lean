import CriticalFK.P482Unpinch
import CriticalFK.P482Flags
import CriticalFK.P84Region
import CriticalFK.P70SegmentFibers

/-! The half of the ring next to the disk as a strip: slot `l`, position `y` along the slot, height `s`, where height 1 is
the interface and height 0 the boundary of the disk. Which points of the strip agree on the flag sphere. -/
noncomputable section
open Set Topology
namespace CriticalFK.P482
open ST1 S03

/-- Cells in a row. -/
theorem glue_cont {X : Type*} [TopologicalSpace X] {M : ℝ} (F : ℤ → ℝ → ℝ → X)
    (hF : ∀ l, Continuous fun p : ℝ × ℝ => F l p.1 p.2) (hg : ∀ l s, F l 1 s = F (l + 1) 0 s) :
    Continuous fun p : ℝ × ℝ => F ⌊p.1 * M⌋ (Int.fract (p.1 * M)) p.2 := by
  let S : ℤ → Set (ℝ × ℝ) := fun l => {p | (l : ℝ) ≤ p.1 * M ∧ p.1 * M ≤ l + 1}
  have hS : LocallyFinite S := by
    intro p
    refine ⟨{q | p.1 * M - 1 < q.1 * M ∧ q.1 * M < p.1 * M + 1}, ?_, ?_⟩
    · have o1 : IsOpen {q : ℝ × ℝ | p.1 * M - 1 < q.1 * M} := isOpen_lt (by fun_prop) (by fun_prop)
      have o2 : IsOpen {q : ℝ × ℝ | q.1 * M < p.1 * M + 1} := isOpen_lt (by fun_prop) (by fun_prop)
      exact (o1.inter o2).mem_nhds ⟨by simp, by simp⟩
    · refine (Set.finite_Icc (⌊p.1 * M⌋ - 3) (⌊p.1 * M⌋ + 3)).subset ?_
      rintro l ⟨q, ⟨a, b⟩, a', b'⟩
      have h1 := Int.floor_le (p.1 * M); have h2 := Int.lt_floor_add_one (p.1 * M)
      constructor
      · have : ((⌊p.1 * M⌋ - 3 : ℤ) : ℝ) < l := by push_cast; linarith
        exact_mod_cast this.le
      · have : (l : ℝ) < ((⌊p.1 * M⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this.le
  refine hS.continuous ?_ (fun l => ?_) fun l => ?_
  · refine eq_univ_of_forall fun p => mem_iUnion.2 ⟨⌊p.1 * M⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · have o1 : IsClosed {p : ℝ × ℝ | (l : ℝ) ≤ p.1 * M} := isClosed_le (by fun_prop) (by fun_prop)
    have o2 : IsClosed {p : ℝ × ℝ | p.1 * M ≤ (l : ℝ) + 1} := isClosed_le (by fun_prop) (by fun_prop)
    exact o1.inter o2
  · have h1 : Continuous fun p : ℝ × ℝ => F l (p.1 * M - l) p.2 :=
      (hF l).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 * M - l, p.2))
    refine h1.continuousOn.congr fun p hp => ?_
    dsimp only
    rcases hp.2.eq_or_lt with h2 | h2
    · rw [h2, show (l : ℝ) + 1 = ((l + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast, Int.fract_intCast]
      push_cast; rw [add_sub_cancel_left, hg]
    · have : ⌊p.1 * M⌋ = l := Int.floor_eq_iff.2 ⟨hp.1, h2⟩
      rw [Int.fract, this]

/-- The point of a flag at the fraction `τ` from the vertex to the edge, at height `s`. -/
def pt (τ s : ℝ) : Triangle := ⟨((1 - cl s / 3) * cl τ, cl s / 3), by
  have h1 := cl_mem s; have h2 := cl_mem τ
  refine ⟨mul_nonneg (by linarith [h1.2]) h2.1, by have := h1.1; positivity, ?_⟩
  dsimp only
  nlinarith [h1.1, h1.2, h2.1, h2.2]⟩

theorem pt_cont : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h1 := cl_cont.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have h2 := cl_cont.comp (continuous_snd (X := ℝ) (Y := ℝ))
  exact ((continuous_const.sub (h2.div_const 3)).mul h1).prodMk (h2.div_const 3)

theorem pt_inj {τ τ' s s' : ℝ} (h1 : τ ∈ Icc (0:ℝ) 1) (h2 : τ' ∈ Icc (0:ℝ) 1) (h3 : s ∈ Icc (0:ℝ) 1)
    (h4 : s' ∈ Icc (0:ℝ) 1) (e : pt τ s = pt τ' s') : s = s' ∧ τ = τ' := by
  have a := congrArg (fun p : Triangle => p.val.1) e
  have b := congrArg (fun p : Triangle => p.val.2) e
  simp only [pt, cl_eq h1, cl_eq h2, cl_eq h3, cl_eq h4] at a b
  have c : s = s' := by linarith
  subst c
  exact ⟨rfl, mul_left_cancel₀ (by linarith [h3.2] : 1 - s / 3 ≠ 0) a⟩

theorem pt_bary {τ s : ℝ} (h1 : τ ∈ Icc (0:ℝ) 1) (h3 : s ∈ Icc (0:ℝ) 1) :
    barycentric (pt τ s) 0 = (1 - s / 3) * (1 - τ) ∧ barycentric (pt τ s) 1 = (1 - s / 3) * τ ∧
      barycentric (pt τ s) 2 = s / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · change 1 - (pt τ s).val.1 - (pt τ s).val.2 = _
    simp only [pt, cl_eq h1, cl_eq h3]; ring
  · change (pt τ s).val.1 = _
    simp only [pt, cl_eq h1, cl_eq h3]
  · change (pt τ s).val.2 = _
    simp only [pt, cl_eq h3]

theorem inc_cont {n : ℕ+} (σ : Rotation n) (t : Flag n) : Continuous (flagInclusion σ t) :=
  continuous_quotient_mk'.comp (Continuous.prodMk_right t)

variable {n : ℕ+} {M : Decorated n} {k : ℕ} {t₀ : Flag n} {f : ℤ → Bool → Flag n}

/-- The strip. -/
def strip (M : Decorated n) (f : ℤ → Bool → Flag n) (l : ℤ) (y s : ℝ) : FlagSphere M.1.val :=
  if y ≤ 1/2 then flagInclusion M.1.val (f l false) (pt (2 * y) s)
  else flagInclusion M.1.val (f l true) (pt (2 * (1 - y)) s)

/-- The initial vertex of a slot. -/
def vert (M : Decorated n) (f : ℤ → Bool → Flag n) (l : ℤ) : FlagSphere M.1.val :=
  flagInclusion M.1.val (f l false) (triangleCorner 0)

theorem pt_zero : pt 0 0 = triangleCorner 0 := by
  apply Subtype.ext; simp [pt, cl, triangleCorner]

theorem strip_zero (l : ℤ) : strip M f l 0 0 = vert M f l := by
  simp [strip, vert, pt_zero]

theorem glued {n : ℕ+} (σ : Rotation n) (t : Flag n) {p : Triangle} {i : Fin 3} (h : barycentric p i = 0) :
    flagInclusion σ (across σ i t) p = flagInclusion σ t p :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, h, rfl⟩)).symm

variable (R : RingFlags M k t₀ f)
include R

theorem RingFlags.zero' (i : ℤ) : across M.1.val 0 (f i false) = f i true := by
  rw [← R.zero, P70.across_involutive]
theorem RingFlags.one' (i : ℤ) : across M.1.val 1 (f i false) = f (i - 1) true := by
  have := R.one (i - 1); rw [sub_add_cancel] at this; rw [← this, P70.across_involutive]
theorem RingFlags.per (i : ℤ) (b : Bool) (n : ℤ) : f (i + n * k) b = f i b :=
  (R.inj _ _ _ _).2 ⟨⟨n, by ring⟩, rfl⟩

theorem RingFlags.strip_true (l : ℤ) {y : ℝ} (hy : 1/2 ≤ y) (s : ℝ) :
    strip M f l y s = flagInclusion M.1.val (f l true) (pt (2 * (1 - y)) s) := by
  unfold strip
  split_ifs with h
  · have : y = 1/2 := le_antisymm h hy
    rw [this, ← R.zero, show (2 : ℝ) * (1/2) = 1 by norm_num, show (2 : ℝ) * (1 - 1/2) = 1 by norm_num]
    refine glued _ _ ?_
    change 1 - (pt 1 s).val.1 - (pt 1 s).val.2 = 0
    simp only [pt, cl_eq (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)]; ring
  · rfl

theorem RingFlags.strip_glue (l : ℤ) (s : ℝ) : strip M f l 1 s = strip M f (l + 1) 0 s := by
  rw [R.strip_true l (by norm_num), strip, ite_eq_left (by norm_num), ← R.one]
  rw [show (2:ℝ) * (1 - 1) = 0 by norm_num, show (2:ℝ) * 0 = 0 by norm_num]
  refine (glued _ _ ?_).symm
  change (pt 0 s).val.1 = 0
  simp only [pt, cl_eq (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp), mul_zero]

theorem RingFlags.strip_cont (l : ℤ) : Continuous fun p : ℝ × ℝ => strip M f l p.1 p.2 := by
  unfold strip
  refine Continuous.if_le ?_ ?_ continuous_fst continuous_const fun p hp => ?_
  · exact (inc_cont _ _).comp (pt_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 * p.1, p.2)))
  · exact (inc_cont _ _).comp (pt_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 * (1 - p.1), p.2)))
  · rw [← R.strip_true l hp.ge, strip, ite_eq_left hp.le]

omit R in
/-- Every point of the strip in one flag. -/
theorem strip_rep (l : ℤ) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) : ∃ b, ∃ τ ∈ Icc (0:ℝ) 1,
    (∀ s, strip M f l y s = flagInclusion M.1.val (f l b) (pt τ s)) ∧
      ((b = false ∧ y = τ / 2) ∨ (b = true ∧ y = 1 - τ / 2 ∧ 0 < τ ∧ τ < 1)) := by
  rcases le_or_gt y (1/2) with h | h
  · exact ⟨false, 2 * y, ⟨by linarith [hy.1], by linarith⟩, fun s => ite_eq_left h, Or.inl ⟨rfl, by ring⟩⟩
  · exact ⟨true, 2 * (1 - y), ⟨by linarith [hy.2], by linarith⟩, fun s => ite_eq_right h.not_ge,
      Or.inr ⟨rfl, by ring, by linarith [hy.2], by linarith⟩⟩

/-- Above height 0 the strip is injective. -/
theorem RingFlags.strip_inj {l j : ℤ} {y y' s s' : ℝ} (hy : y ∈ Ico (0:ℝ) 1) (hy' : y' ∈ Ico (0:ℝ) 1)
    (hs : s ∈ Ioc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1) (e : strip M f l y s = strip M f j y' s') :
    s = s' ∧ y = y' ∧ (k : ℤ) ∣ l - j := by
  obtain ⟨b, τ, hτ, e1, h1⟩ := strip_rep l hy
  obtain ⟨b', τ', hτ', e2, h2⟩ := strip_rep j hy'
  rw [e1, e2] at e
  obtain ⟨rfl, rfl⟩ := pt_inj hτ hτ' ⟨hs.1.le, hs.2⟩ hs' (congrArg (barycentricProjection M.1.val) e)
  obtain ⟨b0, b1, b2⟩ := pt_bary hτ hs'
  have h3 : 0 < 1 - s / 3 := by linarith [hs.2]
  have hx := Quotient.exact e
  have fin : f l b = f j b' → s = s ∧ y = y' ∧ (k : ℤ) ∣ l - j := by
    intro h4
    obtain ⟨h5, rfl⟩ := (R.inj _ _ _ _).1 h4
    refine ⟨rfl, ?_, h5⟩
    rcases h1 with ⟨a, h1⟩ | ⟨a, h1, -⟩ <;> rcases h2 with ⟨a', h2⟩ | ⟨a', h2, -⟩
    · rw [h1, h2]
    · rw [a] at a'; exact absurd a' (by decide)
    · rw [a] at a'; exact absurd a' (by decide)
    · rw [h1, h2]
  by_cases ht : τ = 1
  · obtain rfl : b = false := by
      rcases h1 with ⟨a, -⟩ | ⟨-, -, -, a⟩
      · exact a
      · linarith
    obtain rfl : b' = false := by
      rcases h2 with ⟨a, -⟩ | ⟨-, -, -, a⟩
      · exact a
      · linarith
    rcases (P70.gluing_single_side M.1.val 0 (pt τ s) (fun i hi => by
      fin_cases i
      · rfl
      · change barycentric (pt τ s) 1 = 0 at hi; rw [b1, ht] at hi; linarith
      · change barycentric (pt τ s) 2 = 0 at hi; rw [b2] at hi; linarith [hs.1]) hx rfl).2 with h4 | h4
    · exact fin h4
    · change across M.1.val 0 (f l false) = f j false at h4
      rw [R.zero'] at h4
      exact absurd ((R.inj _ _ _ _).1 h4).2 (by decide)
  have ht' : 0 < 1 - τ := by have := lt_of_le_of_ne hτ.2 ht; linarith
  by_cases h0 : τ = 0
  · obtain rfl : b = false := by
      rcases h1 with ⟨a, -⟩ | ⟨-, -, a, -⟩
      · exact a
      · linarith
    obtain rfl : b' = false := by
      rcases h2 with ⟨a, -⟩ | ⟨-, -, a, -⟩
      · exact a
      · linarith
    rcases (P70.gluing_single_side M.1.val 1 (pt τ s) (fun i hi => by
      fin_cases i
      · change barycentric (pt τ s) 0 = 0 at hi; rw [b0] at hi
        exact absurd hi (mul_pos h3 ht').ne'
      · rfl
      · change barycentric (pt τ s) 2 = 0 at hi; rw [b2] at hi; linarith [hs.1]) hx rfl).2 with h4 | h4
    · exact fin h4
    · change across M.1.val 1 (f l false) = f j false at h4
      rw [R.one'] at h4
      exact absurd ((R.inj _ _ _ _).1 h4).2 (by decide)
  · have h5 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm h0)
    refine fin (congrArg Prod.fst (P70.gluing_interior M.1.val (pt τ s) (fun i hi => ?_) hx rfl))
    fin_cases i
    · change barycentric (pt τ s) 0 = 0 at hi; rw [b0] at hi
      exact absurd hi (mul_pos h3 ht').ne'
    · change barycentric (pt τ s) 1 = 0 at hi; rw [b1] at hi
      exact absurd hi (mul_pos h3 h5).ne'
    · change barycentric (pt τ s) 2 = 0 at hi; rw [b2] at hi; linarith [hs.1]

omit R in
theorem v_false (i : ℤ) : flagInclusion M.1.val (f i false) (triangleCorner 0) = vert M f i := rfl
theorem RingFlags.v_true (i : ℤ) : flagInclusion M.1.val (f i true) (triangleCorner 0) = vert M f (i + 1) := by
  unfold vert; rw [← R.one]; exact (P266.glue_step _ _ 0 1 (by decide)).symm

/-- Two half edges on the two sides of one edge. -/
theorem RingFlags.opposite {l j : ℤ} {b : Bool} (h : across M.1.val 2 (f l b) = f j (!b)) :
    vert M f l = vert M f (j + 1) ∧ vert M f (l + 1) = vert M f j := by
  have h1 : flagInclusion M.1.val (f j (!b)) (triangleCorner 0) = flagInclusion M.1.val (f l b) (triangleCorner 0) := by
    rw [← h]; exact P266.glue_step _ _ 0 2 (by decide)
  have h2 : flagInclusion M.1.val (across M.1.val 0 (f j (!b))) (triangleCorner 0) =
      flagInclusion M.1.val (across M.1.val 0 (f l b)) (triangleCorner 0) := by
    rw [← h, show across M.1.val 0 (across M.1.val 2 (f l b)) = across M.1.val 2 (across M.1.val 0 (f l b)) from rfl]
    exact P266.glue_step _ _ 0 2 (by decide)
  cases b
  · simp only [Bool.not_false] at h1 h2
    rw [R.v_true, v_false] at h1
    rw [R.zero, R.zero', R.v_true, v_false] at h2
    exact ⟨h1.symm, h2.symm⟩
  · simp only [Bool.not_true] at h1 h2
    rw [R.v_true, v_false] at h1
    rw [R.zero, R.zero', R.v_true, v_false] at h2
    exact ⟨h2.symm, h1.symm⟩

/-- **Coincidences on the boundary of the disk.** -/
theorem RingFlags.strip_coin {l j : ℤ} {y y' : ℝ} (hy : y ∈ Ico (0:ℝ) 1) (hy' : y' ∈ Ico (0:ℝ) 1)
    (e : strip M f l y 0 = strip M f j y' 0) :
    (y = y' ∧ ((k : ℤ) ∣ l - j ∨ y = 0)) ∨ (vert M f l = vert M f (j + 1) ∧ vert M f (l + 1) = vert M f j) := by
  obtain ⟨b, τ, hτ, e1, h1⟩ := strip_rep l hy
  obtain ⟨b', τ', hτ', e2, h2⟩ := strip_rep j hy'
  rw [e1, e2] at e
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  obtain ⟨-, rfl⟩ := pt_inj hτ hτ' h0 h0 (congrArg (barycentricProjection M.1.val) e)
  obtain ⟨b0, b1, b2⟩ := pt_bary hτ h0
  have hx := Quotient.exact e
  have fin : f l b = f j b' → y = y' ∧ ((k : ℤ) ∣ l - j ∨ y = 0) := by
    intro h4
    obtain ⟨h5, rfl⟩ := (R.inj _ _ _ _).1 h4
    refine ⟨?_, Or.inl h5⟩
    rcases h1 with ⟨a, h1⟩ | ⟨a, h1, -⟩ <;> rcases h2 with ⟨a', h2⟩ | ⟨a', h2, -⟩
    · rw [h1, h2]
    · rw [a] at a'; exact absurd a' (by decide)
    · rw [a] at a'; exact absurd a' (by decide)
    · rw [h1, h2]
  by_cases ht0 : τ = 0
  · left
    have g1 : y = 0 := by rcases h1 with ⟨-, a⟩ | ⟨-, -, a, -⟩ <;> linarith
    have g2 : y' = 0 := by rcases h2 with ⟨-, a⟩ | ⟨-, -, a, -⟩ <;> linarith
    exact ⟨g1.trans g2.symm, Or.inr g1⟩
  have ht0' : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm ht0)
  by_cases ht : τ = 1
  · obtain rfl : b = false := by
      rcases h1 with ⟨a, -⟩ | ⟨-, -, -, a⟩
      · exact a
      · linarith
    obtain rfl : b' = false := by
      rcases h2 with ⟨a, -⟩ | ⟨-, -, -, a⟩
      · exact a
      · linarith
    have h3 := P84.glue_lift M (Q := fun q => q.2 = pt τ 0 ∧ (q.1 = f l false ∨ q.1 = across M.1.val 0 (f l false) ∨
        q.1 = across M.1.val 2 (f l false) ∨ q.1 = across M.1.val 2 (across M.1.val 0 (f l false)))) (by
      rintro u p i hi ⟨hp, hu⟩
      simp only at hp hu
      refine ⟨hp, ?_⟩
      simp only
      rw [hp] at hi
      have hc : ∀ t, across M.1.val 0 (across M.1.val 2 t) = across M.1.val 2 (across M.1.val 0 t) := fun _ => rfl
      fin_cases i
      · change u = _ ∨ _ at hu
        change across M.1.val 0 u = _ ∨ across M.1.val 0 u = _ ∨ across M.1.val 0 u = _ ∨ across M.1.val 0 u = _
        rcases hu with rfl | rfl | rfl | rfl
        · simp
        · simp [P70.across_involutive _ _ _]
        · simp [hc]
        · rw [hc, P70.across_involutive]; simp
      · change barycentric (pt τ 0) 1 = 0 at hi; rw [b1] at hi; norm_num at hi; exact (ht0 hi).elim
      · change across M.1.val 2 u = _ ∨ across M.1.val 2 u = _ ∨ across M.1.val 2 u = _ ∨ across M.1.val 2 u = _
        rcases hu with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp [P70.across_involutive _ _ _]
        · rw [P70.across_involutive]; simp) hx
    have h4 := (h3.mp ⟨rfl, Or.inl rfl⟩).2
    simp only at h4
    rcases h4 with h4 | h4 | h4 | h4
    · exact Or.inl (fin h4.symm)
    · rw [R.zero'] at h4
      exact absurd ((R.inj _ _ _ _).1 h4).2 (by decide)
    · have := congrArg Prod.snd h4
      rw [P70.across_bit, R.bit, R.bit] at this
      exact absurd this (by decide)
    · right
      rw [R.zero'] at h4
      exact R.opposite (b := true) h4.symm
  · have ht' : 0 < 1 - τ := by have := lt_of_le_of_ne hτ.2 ht; linarith
    rcases (P70.gluing_single_side M.1.val 2 (pt τ 0) (fun i hi => by
      fin_cases i
      · change barycentric (pt τ 0) 0 = 0 at hi; rw [b0] at hi; norm_num at hi; linarith
      · change barycentric (pt τ 0) 1 = 0 at hi; rw [b1] at hi; norm_num at hi; exact (ht0 hi).elim
      · rfl) hx rfl).2 with h4 | h4
    · exact Or.inl (fin h4)
    · right
      change across M.1.val 2 (f l b) = f j b' at h4
      have h5 := congrArg Prod.snd h4
      rw [P70.across_bit, R.bit, R.bit] at h5
      have h6 : b' = !b := by cases b <;> cases b' <;> simp_all
      exact R.opposite (h6 ▸ h4)

#print axioms RingFlags.strip_inj
#print axioms RingFlags.strip_coin
end CriticalFK.P482
