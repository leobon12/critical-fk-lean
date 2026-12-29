import CriticalFK.P1507Walk

/-! P1507. A word with a prescribed end point far away has one large jump, or it is a deviation of a
walk with truncated jumps. Bounds for both parts. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P1507
open P33

variable {w : ℤ → ℝ}

def oth : F14.Side → F14.Side
  | .left => .right
  | .right => .left

/-- One step as a displacement in the lattice. -/
def vz (a : S08.RawMove) : ℤ × ℤ :=
  match a.1 with
  | .left => (a.2, 0)
  | .right => (0, a.2)

lemma end_eq {n : ℕ} (v : Fin n → S08.RawMove) : S12.integerEndpoint v = ∑ i, vz (v i) := rfl

lemma co_add (s : F14.Side) (x y : ℤ × ℤ) : co s (x + y) = co s x + co s y := by cases s <;> rfl

lemma co_vz (s : F14.Side) (a : S08.RawMove) : co s (vz a) = if a.1 = s then a.2 else 0 := by
  rcases a with ⟨r, d⟩; cases s <;> cases r <;> simp [co, vz]

lemma co_sum {ι : Type*} (t : Finset ι) (s : F14.Side) (f : ι → ℤ × ℤ) :
    co s (∑ i ∈ t, f i) = ∑ i ∈ t, co s (f i) := by
  induction t using Finset.induction_on with
  | empty => cases s <;> rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, co_add, ih]

/-- Atoms beyond the level K. -/
lemma weight_le (h : LogTail w) : ∃ C K₀ : ℝ, 0 < C ∧ ∀ K ≥ K₀, ∀ d : ℤ, K < |(d : ℝ)| →
    w d ≤ C * (Real.log K / K ^ 2) := by
  obtain ⟨N₁, h1⟩ := tail_close h.right one_pos
  obtain ⟨N₂, h2⟩ := tail_close h.left one_pos
  refine ⟨2, max (max N₁ N₂) (Real.exp 1), two_pos, fun K hK d hd => ?_⟩
  have hKe : Real.exp 1 ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := (Real.exp_pos 1).trans_le hKe
  have hN : ((max N₁ N₂ : ℕ) : ℝ) ≤ K := by push_cast; exact (le_max_left _ _).trans hK
  set k := d.natAbs with hk
  have hkd : ((k : ℕ) : ℝ) = |(d : ℝ)| := by rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hkK : K < k := by rw [hkd]; exact hd
  have hkN : max N₁ N₂ ≤ k := by exact_mod_cast hN.trans hkK.le
  have hell : ell k ≤ Real.log K / K ^ 2 := by
    have e : ∀ y : ℝ, Real.log y / y ^ 2 = Real.log y / y / y := fun y => by
      rw [div_div, sq]
    unfold ell
    rw [e, e]
    have h3 := Real.log_div_self_antitoneOn hKe (hKe.trans hkK.le) hkK.le
    have h4 : 0 ≤ Real.log K / K := div_nonneg
      (Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hKe)) hK0.le
    exact div_le_div₀ h4 h3 hK0 hkK.le
  have hpi : ell k / Real.pi ^ 2 ≤ ell k :=
    div_le_self (ell_nonneg k) (by nlinarith [Real.pi_gt_three])
  have hw : w d ≤ 2 * ell k := by
    rcases Int.natAbs_eq d with e | e
    · have := (abs_le.1 (h1 k ((le_max_left _ _).trans hkN))).2
      rw [e]; linarith
    · have := (abs_le.1 (h2 k ((le_max_right _ _).trans hkN))).2
      rw [e]; linarith
  linarith

lemma jump_section {K m : ℝ} (hm : ∀ d : ℤ, K < |(d : ℝ)| → w d ≤ m)
    (s : F14.Side) (x y : ℤ × ℤ) :
    moveLaw w {a | vz a + y = x ∧ a.1 = s ∧ K < |(a.2 : ℝ)|} ≤
      {y | co (oth s) y = co (oth s) x}.indicator (fun _ => ENNReal.ofReal m) y := by
  rcases eq_empty_or_nonempty {a | vz a + y = x ∧ a.1 = s ∧ K < |(a.2 : ℝ)|} with he | ⟨a, ha⟩
  · rw [he, measure_empty]; exact zero_le
  obtain ⟨h1, h2, h3⟩ := ha
  have h4 : co (oth s) y = co (oth s) x := by
    rw [← h1, co_add, co_vz, ite_eq_right, zero_add]
    rw [h2]; cases s <;> simp [oth]
  rw [indicator_of_mem (show y ∈ {y | co (oth s) y = co (oth s) x} from h4)]
  have hsub : {a | vz a + y = x ∧ a.1 = s ∧ K < |(a.2 : ℝ)|} ⊆ {a} := by
    rintro b ⟨g1, g2, _⟩
    have g4 := congrArg (co s) (g1.trans h1.symm)
    rw [co_add, co_add, co_vz, co_vz, ite_eq_left g2, ite_eq_left h2] at g4
    exact Prod.ext (g2.trans h2.symm) (by simpa using g4)
  refine (measure_mono hsub).trans ?_
  rw [moveLaw_singleton]
  exact ENNReal.ofReal_le_ofReal (hm _ h3)

/-- One jump above K on the side s, with prescribed end point. -/
lemma jump_le (h : LogTail w) {K m b : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ d : ℤ, K < |(d : ℝ)| → w d ≤ m) (n : ℕ) (s : F14.Side)
    (hb : ∀ k, coMass w n (oth s) k ≤ b) (x : ℤ × ℤ) :
    wordLaw w (n + 1) {v | S12.integerEndpoint v = x ∧ ∃ i, (v i).1 = s ∧ K < |((v i).2 : ℝ)|} ≤
      ENNReal.ofReal ((n + 1) * (m * b)) := by
  have := h.isProbabilityMeasure_move
  have := h.isProbabilityMeasure_word n
  have hone : ∀ i : Fin (n + 1), wordLaw w (n + 1)
      {v | S12.integerEndpoint v = x ∧ (v i).1 = s ∧ K < |((v i).2 : ℝ)|} ≤
        ENNReal.ofReal (m * b) := by
    intro i
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => moveLaw w) i
    let S : Set (S08.RawMove × (Fin n → S08.RawMove)) :=
      {p | vz p.1 + S12.integerEndpoint p.2 = x ∧ p.1.1 = s ∧ K < |(p.1.2 : ℝ)|}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : {v : Fin (n + 1) → S08.RawMove |
        S12.integerEndpoint v = x ∧ (v i).1 = s ∧ K < |((v i).2 : ℝ)|} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S08.RawMove) i) ⁻¹' S := by
      ext v
      simp only [mem_ofPred_eq, mem_preimage, S, end_eq, Fin.sum_univ_succAbove _ i]
      rfl
    change (Measure.pi fun _ : Fin (n + 1) => moveLaw w) _ ≤ _
    rw [e, hp.measure_preimage hS.nullMeasurableSet]
    change ((moveLaw w).prod (wordLaw w n)) S ≤ _
    rw [Measure.prod_apply_symm hS]
    refine (lintegral_mono fun u => jump_section hm s x (S12.integerEndpoint u)).trans ?_
    have e2 : (fun u : Fin n → S08.RawMove => {y | co (oth s) y = co (oth s) x}.indicator
        (fun _ => ENNReal.ofReal m) (S12.integerEndpoint u)) =
        {u | co (oth s) (S12.integerEndpoint u) = co (oth s) x}.indicator
          (fun _ => ENNReal.ofReal m) := rfl
    rw [e2, lintegral_indicator_const (Set.to_countable _).measurableSet, ENNReal.ofReal_mul hm0]
    gcongr
    rw [← ENNReal.ofReal_toReal (measure_ne_top (wordLaw w n) _)]
    exact ENNReal.ofReal_le_ofReal (hb _)
  have hsub : {v : Fin (n + 1) → S08.RawMove | S12.integerEndpoint v = x ∧
      ∃ i, (v i).1 = s ∧ K < |((v i).2 : ℝ)|} ⊆
      ⋃ i, {v | S12.integerEndpoint v = x ∧ (v i).1 = s ∧ K < |((v i).2 : ℝ)|} := by
    rintro v ⟨h1, i, h2⟩
    exact mem_iUnion.2 ⟨i, h1, h2⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun i _ => hone i).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (p := (n : ℝ) + 1) (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_natCast]; push_cast; exact le_rfl

/-- All jumps on the side s are at most K. -/
def Tame (K : ℝ) (s : F14.Side) {n : ℕ} (v : Fin n → S08.RawMove) : Prop :=
  ∀ i, (v i).1 = s → |((v i).2 : ℝ)| ≤ K

/-- Deviation of the walk with truncated jumps. -/
lemma dev_le (h : LogTail w) : ∃ C K₀ : ℝ, 0 < C ∧ ∀ K ≥ K₀, 1 < K → ∀ R : ℝ, 0 < R → ∀ n : ℕ,
    n * C ≤ R / 2 → ∀ s, wordLaw w n {v | R ≤ |(co s (S12.integerEndpoint v) : ℝ)| ∧ Tame K s v} ≤
      ENNReal.ofReal (320 * (n * (K * Real.log K) / R ^ 2)) := by
  obtain ⟨P₁, H1⟩ := h.integral_cap_le
  obtain ⟨C, hC, H2⟩ := h.trunc_mean
  refine ⟨C + 1, P₁, by linarith, fun K hK h1 R hR n hn s => ?_⟩
  have hK0 : 0 < K := by linarith
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb : n * |∫ a, trunc K s a ∂moveLaw w| ≤ R / 2 := by
    refine (mul_le_mul_of_nonneg_left (H2 K hK0 s) hn0).trans (le_trans ?_ hn)
    gcongr; linarith
  refine (measure_mono ?_).trans ((trunc_max h hK0 s n (half_pos hR) hb).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · rintro v ⟨h2, h3⟩
    refine ⟨n, le_rfl, ?_⟩
    have e : ∑ i : Fin n, (if i.val < n then trunc K s (v i) else 0) =
        (co s (S12.integerEndpoint v) : ℝ) := by
      rw [end_eq, co_sum]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left i.isLt, co_vz, trunc]
      by_cases hi : (v i).1 = s
      · rw [ite_eq_left ⟨hi, h3 i hi⟩, ite_eq_left hi]
      · rw [ite_eq_right (fun g => hi g.1), ite_eq_right hi, Int.cast_zero]
    rw [e]; linarith
  · have h4 := H1 K hK h1
    calc _ ≤ n * (K ^ 2 * (80 * (Real.log K / K))) / (R / 2) ^ 2 := by gcongr
      _ = _ := by field_simp; ring

/-- Two halves: one of them carries half of the displacement. -/
lemma halves_le (h : LogTail w) {K R B D : ℝ} (hB : 0 ≤ B) (s : F14.Side)
    {x : ℤ × ℤ} (hx : 2 * R ≤ |(co s x : ℝ)|) (m r : ℕ)
    (h1 : ∀ z, endMass w m z ≤ B) (h2 : ∀ z, endMass w r z ≤ B)
    (h3 : wordLaw w m {v | R ≤ |(co s (S12.integerEndpoint v) : ℝ)| ∧ Tame K s v} ≤ ENNReal.ofReal D)
    (h4 : wordLaw w r {v | R ≤ |(co s (S12.integerEndpoint v) : ℝ)| ∧ Tame K s v} ≤
      ENNReal.ofReal D) (hD : 0 ≤ D) :
    wordLaw w (m + r) {v | S12.integerEndpoint v = x ∧ Tame K s v} ≤ ENNReal.ofReal (2 * (D * B)) := by
  have := h.isProbabilityMeasure_word m
  have := h.isProbabilityMeasure_word r
  let E₁ : Set (Fin m → S08.RawMove) :=
    {v | R ≤ |(co s (S12.integerEndpoint v) : ℝ)| ∧ Tame K s v}
  let E₂ : Set (Fin r → S08.RawMove) :=
    {v | R ≤ |(co s (S12.integerEndpoint v) : ℝ)| ∧ Tame K s v}
  let A₁ : Set ((Fin m → S08.RawMove) × (Fin r → S08.RawMove)) :=
    {p | p.1 ∈ E₁ ∧ S12.integerEndpoint p.2 = x - S12.integerEndpoint p.1}
  let A₂ : Set ((Fin m → S08.RawMove) × (Fin r → S08.RawMove)) :=
    {p | p.2 ∈ E₂ ∧ S12.integerEndpoint p.1 = x - S12.integerEndpoint p.2}
  have mA : ∀ A : Set ((Fin m → S08.RawMove) × (Fin r → S08.RawMove)), MeasurableSet A :=
    fun A => (Set.to_countable _).measurableSet
  rw [← word_append h, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  have hsub : (fun p : (Fin m → S08.RawMove) × (Fin r → S08.RawMove) => Fin.append p.1 p.2) ⁻¹'
      {v | S12.integerEndpoint v = x ∧ Tame K s v} ⊆ A₁ ∪ A₂ := by
    rintro ⟨u, v⟩ ⟨g1, g2⟩
    simp only [endpoint_append] at g1
    have t1 : Tame K s u := fun i hi => by simpa using g2 (Fin.castAdd r i) (by simpa using hi)
    have t2 : Tame K s v := fun i hi => by simpa using g2 (Fin.natAdd m i) (by simpa using hi)
    by_cases hu : R ≤ |(co s (S12.integerEndpoint u) : ℝ)|
    · exact Or.inl ⟨⟨hu, t1⟩, by rw [← g1]; abel⟩
    · refine Or.inr ⟨⟨?_, t2⟩, by rw [← g1]; abel⟩
      rw [← g1, co_add, Int.cast_add] at hx
      have := abs_add_le (co s (S12.integerEndpoint u) : ℝ) (co s (S12.integerEndpoint v) : ℝ)
      rw [not_le] at hu
      linarith
  have hA1 : ((wordLaw w m).prod (wordLaw w r)) A₁ ≤ ENNReal.ofReal (D * B) := by
    rw [Measure.prod_apply (mA _)]
    calc _ ≤ ∫⁻ u, E₁.indicator (fun _ => ENNReal.ofReal B) u ∂wordLaw w m := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ E₁
          · rw [indicator_of_mem hu]
            refine le_trans (b := wordLaw w r
              {v | S12.integerEndpoint v = x - S12.integerEndpoint u})
              (measure_mono fun v hv => hv.2) ?_
            rw [← ofReal_endMass h]
            exact ENNReal.ofReal_le_ofReal (h2 _)
          · have : Prod.mk u ⁻¹' A₁ = ∅ := by ext v; simp [A₁, hu]
            simp [this]
      _ = ENNReal.ofReal B * wordLaw w m E₁ :=
          lintegral_indicator_const (Set.to_countable _).measurableSet _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal D := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hB, mul_comm]
  have hA2 : ((wordLaw w m).prod (wordLaw w r)) A₂ ≤ ENNReal.ofReal (D * B) := by
    rw [Measure.prod_apply_symm (mA _)]
    calc _ ≤ ∫⁻ u, E₂.indicator (fun _ => ENNReal.ofReal B) u ∂wordLaw w r := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ E₂
          · rw [indicator_of_mem hu]
            refine le_trans (b := wordLaw w m
              {v | S12.integerEndpoint v = x - S12.integerEndpoint u})
              (measure_mono fun v hv => hv.2) ?_
            rw [← ofReal_endMass h]
            exact ENNReal.ofReal_le_ofReal (h1 _)
          · have : (fun v => (v, u)) ⁻¹' A₂ = ∅ := by ext v; simp [A₂, hu]
            simp [this]
      _ = ENNReal.ofReal B * wordLaw w r E₂ :=
          lintegral_indicator_const (Set.to_countable _).measurableSet _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal D := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hB, mul_comm]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA1 hA2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

end CriticalFK.P1507
