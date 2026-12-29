import CriticalFK.P580Near
import CriticalFK.P580Words

/-! P580: from the shape of the main path near a base to the main part of a regular buffered record
(pp. 185--186). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P580
open I01 S20

/-- One system of cutoffs for each size `D` of the dips and each window `j`. -/
def reg (D : ℚ) (j : ℕ) : RecordRegime :=
  ⟨1/(j+1), j+1, j+1, 1/(j+1), j+1, D/21, D, 11*D, 3*D, D/300⟩

theorem reg_valid {D : ℚ} (hD : 0 < D) {j : ℕ} (hj : 1 ≤ j) : (reg D j).Valid := by
  have h1 : (1:ℚ) ≤ j := by exact_mod_cast hj
  have h2 : 1/((j:ℚ)+1) < j+1 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  refine ⟨?_, ?_, ?_, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [reg]
  · positivity
  · exact lt_min h2 h2
  · positivity
  all_goals linarith

/-- Small centre, bounds, and dips in the window `j`. -/
def Shape (j : ℕ) (D M : ℝ) (dips : S21.Bit → Prop) (X : IntegerPath) (t : ℤ) (r P : ℝ) : Prop :=
  (∀ k : ℤ, |k| ≤ ⌈windowInner j * r⌉ → ∀ a, |((X (t+k) a - X t a : ℤ) : ℝ)| < D/21000 * P) ∧
  (∀ (b : S21.Bit) (m : ℕ), ⌊windowInner j * r⌋₊ ≤ m → (m:ℝ) ≤ windowOuter j * r →
    |(incr X t b m : ℝ)| < M * P) ∧
  ∀ b, dips b → ∃ m : ℕ, ⌊windowInner j * r⌋₊ ≤ m ∧ (m:ℝ) ≤ windowOuter j * r ∧
    (incr X t b m : ℝ) < -(10*D) * P

theorem near_shape {w : TangentRecord} (hF : FiniteCore w) {dips : S21.Bit → Prop}
    (h : ∀ b, dips b → TangentDip w b) : ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, 0 < D → D ≤ D₀ →
      ∃ j₀, ∀ j ≥ j₀, ∃ M : ℝ, 0 < M ∧ ∀ M' ≥ M, Near w (Shape j D M' dips) := by
  have hb : ∀ b, ∃ c : ℝ, 0 < c ∧ ∃ i : ℕ, dips b → ∀ j ≥ i, Near w fun X t r P => ∃ m : ℕ,
      ⌊windowInner j * r⌋₊ ≤ m ∧ (m:ℝ) ≤ windowOuter j * r ∧ (incr X t b m : ℝ) < -c * P := by
    intro b
    by_cases hd : dips b
    · obtain ⟨c,hc,i,hi⟩ := near_dip hF.1 (h b hd)
      exact ⟨c,hc,i,fun _ => hi⟩
    · exact ⟨1,one_pos,0,fun h => absurd h hd⟩
  choose c hc i hi using hb
  obtain ⟨b₀,hb₀⟩ := Finite.exists_min c
  obtain ⟨i₀,hi₀⟩ := Finite.exists_le i
  refine ⟨c b₀ / 10, by linarith [hc b₀], fun D hD hD' => ?_⟩
  have ho : ∀ᶠ j in atTop, w.oscillation j < ENNReal.ofReal (D/21000) :=
    hF.2.eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨j₁,hj₁⟩ := eventually_atTop.1 ho
  refine ⟨max i₀ j₁, fun j hj => ?_⟩
  obtain ⟨M,hM,hN⟩ := near_bound (hF.1 j)
  refine ⟨M, hM, fun M' hM' => ?_⟩
  have hdip : Near w fun X t r P => ∀ b, dips b → ∃ m : ℕ,
      ⌊windowInner j * r⌋₊ ≤ m ∧ (m:ℝ) ≤ windowOuter j * r ∧ (incr X t b m : ℝ) < -(10*D) * P := by
    refine Near.all fun b => ?_
    by_cases hd : dips b
    · refine (hi b hd j ((hi₀ b).trans ((le_max_left _ _).trans hj))).mono ?_
      rintro X t r P - hP ⟨m,h1,h2,h3⟩ -
      exact ⟨m,h1,h2,h3.trans_le (mul_le_mul_of_nonneg_right (by linarith [hb₀ b]) hP.le)⟩
    · exact (near_large w 0).mono fun _ _ _ _ _ _ _ h => absurd h hd
  refine ((near_osc (hj₁ j ((le_max_right _ _).trans hj))).and (hN.and hdip)).mono ?_
  rintro X t r P - hP ⟨h1,h2,h3⟩
  exact ⟨h1, fun b m hm hm' => (h2 b m hm hm').trans_le (mul_le_mul_of_nonneg_right hM' hP.le), h3⟩

section Cuts
variable {e : PassageCase} {D : ℚ} {j : ℕ} (he : e.regime = reg D j) {r P : ℝ}
include he

theorem inner_eq : innerCut e r = ⌊windowInner j * r⌋₊ := by
  simp only [innerCut, he, reg, windowInner]; push_cast; rfl
theorem outer_eq (b : Bool) : outerCut e r b = ⌊windowOuter j * r⌋₊ := by
  simp only [outerCut, he, reg, windowOuter]; cases b <;> simp
theorem helperInner_eq : helperInner e r = ⌊windowInner j * r⌋₊ := by
  simp only [helperInner, he, reg, windowInner]; push_cast; rfl
theorem helperOuter_eq : helperOuterCut e r = ⌊windowOuter j * r⌋₊ := by
  simp only [helperOuterCut, he, reg, windowOuter]; push_cast; rfl
end Cuts

theorem inner_le_outer {r : ℝ} (hr : 0 < r) (j : ℕ) : ⌊windowInner j * r⌋₊ ≤ ⌊windowOuter j * r⌋₊ :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_right ((inner_le_one j).trans (outer_ge_one j)) hr.le)

theorem bit_cases (b : S21.Bit) : b = ⟨b.coordinate, true⟩ ∨ b = ⟨b.coordinate, false⟩ := by
  rcases b with ⟨c,f⟩; cases f <;> simp

/-- The word of a regular record is the path of the sample. -/
theorem cutValue_record {e : PassageCase} {r P : ℝ} {w : PassageView} {z : FiniteBalancedSample}
    (hT : w.trace = balancedTrace z.code) (hi : ∀ b, innerCut e r ≤ outerCut e r b)
    (h1 : outerCut e r false ≤ w.base) (h2 : w.base + outerCut e r true ≤ z.word.length)
    (b : S21.Bit) {i : ℕ} (hb : i ≤ cutLength e r b.forward) :
    cutValue (passageRecord e r P w) b i = incr (labelPath z) w.base b (innerCut e r + i) := by
  have h3 := hi true
  have h4 := hi false
  have hl := main_length z
  have key : ∀ (u : ℕ) (a : Fin 2), u ≤ z.word.length →
      (balancedTrace z.code).path u a - (balancedTrace z.code).path w.base a =
        labelPath z u a - labelPath z w.base a := fun u a hu => by
    rw [labelPath_difference, main_path z (by exact_mod_cast hu), main_path z (by exact_mod_cast (by omega))]
  rcases bit_cases b with hb' | hb' <;> rw [hb'] at hb ⊢ <;> unfold cutLength at hb <;> dsimp only at hb
  · simp only [cutValue, passageRecord, hT, ite_true, incr, directionSign]
    rw [movesSum_take _ hb]
    simp only [Fin.isValue, one_ne_zero, ite_false]
    have := key (w.base + innerCut e r + i) b.coordinate (by omega)
    push_cast at this ⊢
    rw [show (w.base:ℤ) + 1 * ((innerCut e r:ℤ) + i) = w.base + innerCut e r + i by ring, ← this]
    ring
  · simp only [cutValue, passageRecord, hT, incr, directionSign, Bool.false_eq_true, ite_false]
    rw [movesSum_last _ hb _ _ (by omega)]
    simp only [ite_true]
    have e1 : ((w.base - outerCut e r false + (outerCut e r false - innerCut e r) : ℕ) : ℤ) =
        w.base + -(innerCut e r : ℤ) := by omega
    have e2 : w.base - outerCut e r false + (outerCut e r false - innerCut e r) - i =
        w.base - (innerCut e r + i) := by omega
    have := key (w.base - (innerCut e r + i)) b.coordinate (by omega)
    have e3 : ((w.base - (innerCut e r + i) : ℕ) : ℤ) = w.base + -1 * ((innerCut e r + i : ℕ) : ℤ) := by
      omega
    rw [e1, e2]
    rw [e3] at this ⊢
    rw [← this]
    ring

theorem sup_lt {ι : Type*} (S : Finset ι) (f : ι → ℕ) {B : ℝ} (hB : 0 < B)
    (h : ∀ i ∈ S, (f i : ℝ) < B) : ((S.sup f : ℕ) : ℝ) < B := by
  rw [← Nat.lt_ceil, Finset.sup_lt_iff (by simpa using Nat.ceil_pos.2 hB)]
  exact fun i hi => Nat.lt_ceil.2 (h i hi)

theorem lt_leastOn {lo hi : ℕ} {f : ℕ → ℤ} {d : ℤ} {B : ℝ} (h : ∀ u, lo ≤ u → u ≤ hi → B < f u)
    (hd : lo ≤ hi ∨ B < d) : B < leastOn lo hi f d := by
  unfold leastOn
  split_ifs with hn
  · obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_inf' hn f
    rw [he]
    exact h u (Finset.mem_Icc.1 hu).1 (Finset.mem_Icc.1 hu).2
  · rcases hd with hd | hd
    · exact absurd (Finset.nonempty_Icc.2 hd) hn
    · exact hd

theorem natAbs_real (x : ℤ) : (x.natAbs : ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Everything about the position of one base which holds for all late sizes. -/
structure Placed (z : FiniteBalancedSample) (t : ℤ) (j : ℕ) (r P K : ℝ) : Prop where
  time : 1 ≤ r
  unit : 1 ≤ P
  left : windowOuter j * r < t
  right : t + windowOuter j * r < z.word.length
  width : K * P ≤ z.1

section Record
variable {e : PassageCase} {D : ℚ} {j : ℕ} (he : e.regime = reg D j) {r P : ℝ}
  {z : FiniteBalancedSample} {w : PassageView} (hT : w.trace = balancedTrace z.code)
  {dips : S21.Bit → Prop} (hS : Shape j D e.bound dips (labelPath z) w.base r P)
  {K : ℝ} (hP : Placed z w.base j r P K)
include he hT hS hP

theorem cuts : (∀ b, innerCut e r ≤ outerCut e r b) ∧ (∀ b, (outerCut e r b : ℝ) ≤ windowOuter j * r) ∧
    outerCut e r false < w.base ∧ w.base + outerCut e r true < z.word.length := by
  have hr : 0 < r := zero_lt_one.trans_le hP.time
  have ho : ∀ b, (outerCut e r b : ℝ) ≤ windowOuter j * r := fun b => by
    rw [outer_eq he]; exact Nat.floor_le (mul_nonneg (zero_le_one.trans (outer_ge_one j)) hr.le)
  have h1 := hP.left
  have h2 := hP.right
  refine ⟨fun b => by rw [inner_eq he, outer_eq he]; exact inner_le_outer hr j, ho, ?_, ?_⟩
  · have : (outerCut e r false : ℝ) < w.base := (ho _).trans_lt (by exact_mod_cast h1)
    exact_mod_cast this
  · have : ((w.base + outerCut e r true : ℕ) : ℝ) < z.word.length := by
      push_cast at h2 ⊢; linarith [ho true]
    exact_mod_cast this

/-- Values of the record in terms of the path. -/
theorem value_record (b : S21.Bit) {i : ℕ} (hi : i ≤ cutLength e r b.forward) :
    cutValue (passageRecord e r P w) b i = incr (labelPath z) w.base b (innerCut e r + i) := by
  obtain ⟨h1,-,h2,h3⟩ := cuts he hT hS hP
  exact cutValue_record hT h1 h2.le h3.le b hi

theorem main_regular (hd : ∀ b, e.kind = .none ∨ b ≠ e.half → dips b)
    (h10 : e.kind ≠ .none → ((e.regime.exterior : ℝ) + 2*e.regime.inset) * P <
      cutValue (passageRecord e r P w) e.half (cutLength e r e.half.forward))
    (h11 : if e.kind = .positive then ∃ x y, (passageRecord e r P w).seam = some (x,y) ∧
      ∀ g ∈ [x,y], g = seamChunk g.runs 0 (seamFar e P - seamNear e P + 1)
          (if g = x then -(seamFar e P : ℤ) else seamNear e P) ∧
        g.runs.length = seamFar e P - seamNear e P + 1 ∧
        ∀ i ≤ g.runs.length, |((g.runs.take i).sum : ℝ) - i| < (e.regime.v : ℝ)/1000 * P
      else (passageRecord e r P w).seam = none)
    (h12 : if e.hasHelper then ∃ B, (passageRecord e r P w).helper = some B ∧ B.first = helperInner e r ∧
      B.moves.length = helperOuterCut e r - helperInner e r ∧
      (∀ a, |((passageRecord e r P w).helperOffsets a : ℝ) - seamNear e P| < (e.regime.v : ℝ)/200 * P) ∧
      ∀ a, (∀ i ≤ B.moves.length,
          |(((passageRecord e r P w).helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ)| <
            (e.bound : ℝ) * P) ∧
        ∃ i ≤ B.moves.length,
          (((passageRecord e r P w).helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ) <
            -10 * (e.regime.D : ℝ) * P
      else (passageRecord e r P w).helper = none ∧ (passageRecord e r P w).helperOffsets = fun _ => 0) :
    RegularRecord e r P (passageRecord e r P w) := by
  obtain ⟨h1,ho,h2,h3⟩ := cuts he hT hS hP
  have hl : w.trace.steps.length = z.word.length := by rw [hT, main_length]
  have hr : 0 < r := zero_lt_one.trans_le hP.time
  have hc : ∀ (b : S21.Bit) (i : ℕ), i ≤ cutLength e r b.forward →
      ⌊windowInner j * r⌋₊ ≤ innerCut e r + i ∧ ((innerCut e r + i : ℕ) : ℝ) ≤ windowOuter j * r := by
    intro b i hi
    refine ⟨by rw [inner_eq he]; omega, le_trans ?_ (ho b.forward)⟩
    have := h1 b.forward
    unfold cutLength at hi
    exact_mod_cast (by omega : innerCut e r + i ≤ outerCut e r b.forward)
  refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, ?_, ?_, ?_, h10, h11, h12⟩
  · exact block_length _ (by have := h1 false; omega) _
  · exact block_length _ (by have := h1 true; omega) _
  · intro i a
    have hv : (e.regime.v : ℝ)/1000 = D/21000 := by rw [he]; simp only [reg]; push_cast; ring
    rw [hv]
    have hin : (innerCut e r : ℤ) ≤ ⌈windowInner j * r⌉ := by
      rw [inner_eq he, Int.natCast_floor_eq_floor (mul_nonneg (inner_pos j).le hr.le)]
      exact Int.floor_le_ceil _
    have key : ∀ k : ℤ, |k| ≤ innerCut e r →
        |((w.trace.path (w.base+k) a - w.trace.path w.base a : ℤ) : ℝ)| < D/21000 * P := by
      intro k hk
      have h4 := h1 true
      have h5 := abs_le.1 hk
      rw [hT, main_path z (by omega), main_path z (by omega), ← labelPath_difference]
      exact hS.1 k (hk.trans hin) a
    have := key (if i = 0 then -(innerCut e r : ℤ) else innerCut e r) (by split_ifs <;> simp)
    exact this
  · intro b i hi
    rw [value_record he hT hS hP b hi]
    exact hS.2.1 b _ (hc b i hi).1 (hc b i hi).2
  · intro b hb
    obtain ⟨m,hm1,hm2,hm3⟩ := hS.2.2 b (hd b hb)
    rw [← inner_eq he] at hm1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm1
    have hi : i ≤ cutLength e r b.forward := by
      unfold cutLength
      rw [outer_eq he]
      have := Nat.le_floor hm2
      omega
    refine ⟨i,hi,?_⟩
    rw [value_record he hT hS hP b hi]
    refine hm3.trans_eq ?_
    rw [he]; simp only [reg]; ring

/-- Clearance 3 and the centre. -/
theorem main_buffers (hD : 0 < D) (hM : 0 < e.bound) (hK : K = 24*D + 4*e.bound + 20) :
    (((Finset.Icc (-(innerCut e r : ℤ)) (innerCut e r)).sup fun j =>
      (Finset.univ : Finset (Fin 2)).sup fun a =>
        (w.trace.path (w.base+j) a - w.trace.path w.base a).natAbs : ℕ) : ℝ) <
        ((e.regime.v : ℝ)/5) * P ∧
    ((e.regime.exterior : ℝ)) * P < ((leastOn (w.base - outerCut e r false) (w.base + outerCut e r true)
        (fun u => w.trace.height u - w.trace.floor u) 0 - 2 * recordBound e P : ℤ) : ℝ) := by
  obtain ⟨h1,ho,h2,h3⟩ := cuts he hT hS hP
  have hr : 0 < r := zero_lt_one.trans_le hP.time
  have hP0 : 0 < P := zero_lt_one.trans_le hP.unit
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hM' : (0:ℝ) < e.bound := by exact_mod_cast hM
  have hv : (e.regime.v : ℝ) = D/21 := by rw [he]; simp only [reg]; push_cast; ring
  have hx : (e.regime.exterior : ℝ) = 11*D := by rw [he]; simp only [reg]; push_cast; ring
  constructor
  · rw [hv]
    refine sup_lt _ _ (by positivity) fun k hk => sup_lt _ _ (by positivity) fun a _ => ?_
    have hin : (innerCut e r : ℤ) ≤ ⌈windowInner j * r⌉ := by
      rw [inner_eq he, Int.natCast_floor_eq_floor (mul_nonneg (inner_pos j).le hr.le)]
      exact Int.floor_le_ceil _
    have h4 := h1 true
    have h5 := Finset.mem_Icc.1 hk
    rw [natAbs_real, hT, main_path z (by omega), main_path z (by omega), ← labelPath_difference]
    refine (hS.1 k ((abs_le.2 h5).trans hin) a).trans_le (mul_le_mul_of_nonneg_right ?_ hP0.le)
    linarith
  · have hB : (recordBound e P : ℝ) < e.bound * P + 1 := Nat.ceil_lt_add_one (by positivity)
    have hw := hP.width
    rw [hK] at hw
    have hL : (z.1 : ℝ)/2 - 2 < (leastOn (w.base - outerCut e r false) (w.base + outerCut e r true)
        (fun u => w.trace.height u - w.trace.floor u) 0 : ℝ) := by
      refine lt_leastOn (fun u _ hu => ?_) (Or.inl (by omega))
      have h6 := main_width z (u := u) (by rw [main_length]; omega)
      rw [hT]
      have h7 : (z.1 : ℝ) ≤ 2 * (((balancedTrace z.code).height u - (balancedTrace z.code).floor u : ℤ) + 1) := by
        exact_mod_cast h6
      linarith
    rw [hx]
    have h8 := hP.unit
    push_cast
    nlinarith

end Record

end CriticalFK.P580
