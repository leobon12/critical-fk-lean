import CriticalFK.P192Area
import CriticalFK.P192SmallLoops
import CriticalFK.P192Assembly

/-! P192: stability of the whole qualifying count (page 85). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

theorem sides_disjoint (η : Loop) (s : Bool) :
    Disjoint (S08.sideDomain η s) (S08.sideDomain η (!s)) := by
  have h : Disjoint (S08.sideDomain η false) (S08.sideDomain η true) :=
    Set.disjoint_left.2 fun x h0 h1 => h0 (Or.inr h1)
  cases s
  · exact h
  · exact h.symm

theorem sides_cover (η : Loop) (s : Bool) :
    (S08.sideDomain η s ∪ S08.sideDomain η (!s))ᶜ ⊆ η.trace := by
  intro x hx
  by_contra ht
  have h : x ∈ S08.sideDomain η false ∪ S08.sideDomain η true := by
    by_cases ho : x ∈ connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere)
    · exact Or.inr ho
    · exact Or.inl fun h => h.elim ht ho
  cases s
  · exact hx h
  · exact hx (union_comm _ _ ▸ h)

/-- Near a limiting loop, qualification of the areas is decided by the limit. -/
theorem side_stable {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : FiniteWeakly μ ν) (η : JordanLoop) (hη : ν η.val.trace = 0) (s : Bool)
    {δ : ℝ} (hδ1 : δ < 1 / 2) (hne : ν (S08.sideDomain η.val s) ≠ ENNReal.ofReal δ) :
    ∃ ε > 0, ∀ᶠ n in atTop, ∀ ζ : JordanLoop, dist ζ η < ε →
      (ENNReal.ofReal δ < μ n (S08.sideDomain ζ.val s) ↔
        ENNReal.ofReal δ < ν (S08.sideDomain η.val s)) := by
  have hop (ζ : JordanLoop) (t : Bool) : IsOpen (S08.sideDomain ζ.val t) :=
    (isOpen_jordan_side t).preimage (continuous_const.prodMk continuous_id)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsum : ν (S08.sideDomain η.val s) + ν (S08.sideDomain η.val (!s)) = 1 := by
      rw [← measure_union (sides_disjoint _ s) (hop η _).measurableSet]
      exact (prob_compl_eq_zero_iff ((hop η _).union (hop η _)).measurableSet).1
        (measure_mono_null (sides_cover _ s) hη)
    have hbig : 1 - ENNReal.ofReal δ < ν (S08.sideDomain η.val (!s)) := by
      by_contra hc
      have hle := not_lt.1 hc
      have hd1 : ENNReal.ofReal δ ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      have : ν (S08.sideDomain η.val s) + ν (S08.sideDomain η.val (!s)) <
          ENNReal.ofReal δ + (1 - ENNReal.ofReal δ) :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by finiteness) hle) hlt hle
      rw [hsum, add_tsub_cancel_of_le hd1] at this
      exact lt_irrefl _ this
    obtain ⟨ε, hε, he⟩ := open_mass_lower hw (fun ζ : JordanLoop => S08.sideDomain ζ.val (!s))
      (isOpen_jordan_side (!s)) η hbig
    refine ⟨ε, hε, he.mono fun n hn ζ hζ => iff_of_false (fun h => ?_) (lt_asymm hlt)⟩
    have h2 := hn ζ hζ
    have hu : μ n (S08.sideDomain ζ.val s) + μ n (S08.sideDomain ζ.val (!s)) ≤ 1 := by
      rw [← measure_union (sides_disjoint _ s) (hop ζ _).measurableSet]
      exact prob_le_one
    have h3 := ENNReal.add_lt_add h h2
    exact absurd (le_add_tsub.trans_lt h3) (not_lt.2 hu)
  · obtain ⟨ε, hε, he⟩ := open_mass_lower hw (fun ζ : JordanLoop => S08.sideDomain ζ.val s)
      (isOpen_jordan_side s) η hgt
    exact ⟨ε, hε, he.mono fun n hn ζ hζ => iff_of_true (hn ζ hζ) hgt⟩

theorem window_stable {k a b : ℝ} (ha : k ≠ a) (hb : k ≠ b) :
    ∃ ε > 0, ∀ l : ℝ, |l - k| < ε → ((a ≤ l ∧ l ≤ b) ↔ (a ≤ k ∧ k ≤ b)) := by
  refine ⟨min |k - a| |k - b|, lt_min (abs_pos.2 (sub_ne_zero.2 ha))
    (abs_pos.2 (sub_ne_zero.2 hb)), fun l hl => ?_⟩
  have h1 := hl.trans_le (min_le_left _ _)
  have h2 := hl.trans_le (min_le_right _ _)
  rw [abs_lt] at h1 h2
  refine and_congr ?_ ?_
  · rcases lt_or_gt_of_ne ha with h | h
    · rw [abs_of_neg (sub_neg.2 h)] at h1
      exact iff_of_false (by linarith [h1.2]) (by linarith)
    · rw [abs_of_pos (sub_pos.2 h)] at h1
      exact iff_of_true (by linarith [h1.1]) h.le
  · rcases lt_or_gt_of_ne hb with h | h
    · rw [abs_of_neg (sub_neg.2 h)] at h2
      exact iff_of_true (by linarith [h2.2]) h.le
    · rw [abs_of_pos (sub_pos.2 h)] at h2
      exact iff_of_false (by linarith [h2.1]) (by linarith)

/-- Qualification for a family of loops with arbitrary labels. -/
def Qual {I : Type*} (μ : Measure ST3.Sphere) (g : I → Loop) (l : I → ℝ) (a b δ : ℝ) : Set I :=
  {i | a ≤ l i ∧ l i ≤ b ∧ ENNReal.ofReal δ < μ (S08.sideDomain (g i) false) ∧
    ENNReal.ofReal δ < μ (S08.sideDomain (g i) true)}

abbrev Jordan (η : Loop) : Prop := η.IsSimple ∧ OnePoint.infty ∉ η.trace

/-- One limiting loop: near it, qualification is decided by the limit. -/
theorem one_stable {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : FiniteWeakly μ ν) {η : Loop} (hj : Jordan η) (h0 : ν η.trace = 0) {k a b δ : ℝ}
    (hδ1 : δ < 1 / 2) (ha : k ≠ a) (hb : k ≠ b)
    (hs : ∀ s, ν (S08.sideDomain η s) ≠ ENNReal.ofReal δ) :
    ∃ ε > 0, ∀ᶠ n in atTop, ∀ ζ : Loop, Jordan ζ → dLoop ζ η < ε → ∀ l : ℝ, |l - k| < ε →
      ((a ≤ l ∧ l ≤ b ∧ ENNReal.ofReal δ < μ n (S08.sideDomain ζ false) ∧
          ENNReal.ofReal δ < μ n (S08.sideDomain ζ true)) ↔
        (a ≤ k ∧ k ≤ b ∧ ENNReal.ofReal δ < ν (S08.sideDomain η false) ∧
          ENNReal.ofReal δ < ν (S08.sideDomain η true))) := by
  obtain ⟨e0, he0, h0'⟩ := side_stable hμ hν hw ⟨η, hj⟩ h0 false hδ1 (hs false)
  obtain ⟨e1, he1, h1'⟩ := side_stable hμ hν hw ⟨η, hj⟩ h0 true hδ1 (hs true)
  obtain ⟨e2, he2, h2⟩ := window_stable ha hb
  refine ⟨min (min e0 e1) e2, lt_min (lt_min he0 he1) he2, ?_⟩
  filter_upwards [h0', h1'] with n h0 h1 ζ hζ hd l hl
  have q0 := h0 ⟨ζ, hζ⟩ (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have q1 := h1 ⟨ζ, hζ⟩ (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have q2 := h2 l (hl.trans_le (min_le_right _ _))
  rw [← and_assoc, ← and_assoc (a := a ≤ k)]
  exact and_congr q2 (and_congr q0 q1)

/-- **Count stability** for families of loops with arbitrary labels. -/
theorem count_core {I : ℕ → Type*} {J : Type*} {μ : ℕ → Measure ST3.Sphere}
    {ν : Measure ST3.Sphere} (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : FiniteWeakly μ ν) (hat : ∀ z, ν {z} = 0) (g : ∀ n, I n → Loop) (f : J → Loop)
    (l : ∀ n, I n → ℝ) (k : J → ℝ) (hfin : ∀ ε > 0, {j | ε < (f j).diameter}.Finite)
    (hsn : ∀ᶠ n in atTop, ∀ i, Jordan (g n i)) (hsl : ∀ j, Jordan (f j) ∧ ν (f j).trace = 0)
    (hm : ∀ ε > 0, ∀ᶠ n in atTop, ∃ (A : Set (I n)) (B : Set J) (e : A ≃ B),
      (∀ i : A, dLoop (g n i.val) (f (e i).val) ≤ ε ∧ |l n i.val - k (e i).val| < ε) ∧
      (∀ i, i ∉ A → (g n i).diameter ≤ ε) ∧ (∀ j, j ∉ B → (f j).diameter ≤ ε))
    {a b δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hcut : ∀ j, k j ≠ a ∧ k j ≠ b ∧ ν (S08.sideDomain (f j) false) ≠ ENNReal.ofReal δ ∧
      ν (S08.sideDomain (f j) true) ≠ ENNReal.ofReal δ) :
    (Qual ν f k a b δ).Finite ∧ ∀ᶠ n in atTop,
      (Qual (μ n) (g n) (l n) a b δ).ncard = (Qual ν f k a b δ).ncard := by
  obtain ⟨ε₀, hε₀, hlν, hlμ⟩ := qualifying_large μ ν hw hat hδ
  refine ⟨(hfin ε₀ hε₀).subset fun j hj => hlν _ hj.2.2.1 hj.2.2.2, ?_⟩
  have hB := hfin (ε₀ / 2) (by positivity)
  have hloc (j : J) : ∃ ε > 0, ∀ᶠ n in atTop, ∀ i : I n, dLoop (g n i) (f j) < ε →
      |l n i - k j| < ε → (i ∈ Qual (μ n) (g n) (l n) a b δ ↔ j ∈ Qual ν f k a b δ) := by
    obtain ⟨ε, hε, he⟩ := one_stable hμ hν hw (hsl j).1 (hsl j).2 hδ1 (hcut j).1 (hcut j).2.1
      (Bool.rec (hcut j).2.2.1 (hcut j).2.2.2)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [he, hsn] with n hn hs i hd hl using hn _ (hs i) hd _ hl
  choose e he hloc using hloc
  obtain ⟨ε₁, hε₁, hle⟩ : ∃ ε₁ > 0, ∀ j ∈ hB.toFinset, ε₁ ≤ e j := by
    rcases hB.toFinset.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨j, hj, hmin⟩ := hB.toFinset.exists_min_image e h
      exact ⟨e j, he j, hmin⟩
  let ε := min (ε₀ / 4) (ε₁ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεa : ε ≤ ε₀ / 4 := min_le_left _ _
  have hεb : ε ≤ ε₁ / 2 := min_le_right _ _
  have hall : ∀ᶠ n in atTop, ∀ j ∈ hB.toFinset, ∀ i : I n, dLoop (g n i) (f j) < e j →
      |l n i - k j| < e j → (i ∈ Qual (μ n) (g n) (l n) a b δ ↔ j ∈ Qual ν f k a b δ) :=
    (Filter.eventually_all_finset _).2 fun j _ => hloc j
  filter_upwards [hlμ, hall, hm ε hε] with n hln hn hM
  obtain ⟨A, B, M, hMd, hMs, hMt⟩ := hM
  have key (i : A) (hbig : ε₀ / 2 < (f (M i).val).diameter) :
      (i.val ∈ Qual (μ n) (g n) (l n) a b δ ↔ (M i).val ∈ Qual ν f k a b δ) := by
    have hj : (M i).val ∈ hB.toFinset := hB.mem_toFinset.2 hbig
    have h1 := hle _ hj
    exact hn _ hj i.val ((hMd i).1.trans_lt (by linarith)) ((hMd i).2.trans_le (by linarith))
  have hlarge (i : A) (hq : i.val ∈ Qual (μ n) (g n) (l n) a b δ) :
      ε₀ / 2 < (f (M i).val).diameter := by
    have h1 := hln _ hq.2.2.1 hq.2.2.2
    have h2 := (abs_le.1 (diameter_lipschitz (g n i.val) (f (M i).val))).2
    have h3 := (hMd i).1
    linarith
  have hsrc : ∀ i ∈ Qual (μ n) (g n) (l n) a b δ, i ∈ A := by
    intro i hi
    by_contra h
    have := hMs i h
    have := hln _ hi.2.2.1 hi.2.2.2
    linarith
  have htgt : ∀ j ∈ Qual ν f k a b δ, j ∈ B := by
    intro j hj
    by_contra h
    have := hMt j h
    have := hlν _ hj.2.2.1 hj.2.2.2
    linarith
  refine Set.ncard_congr (fun i hi => (M ⟨i, hsrc i hi⟩).val) ?_ ?_ ?_
  · intro i hi
    exact (key ⟨i, hsrc i hi⟩ (hlarge ⟨i, hsrc i hi⟩ hi)).1 hi
  · intro i i' hi hi' h
    exact congrArg Subtype.val (M.injective (Subtype.ext h))
  · intro j hj
    let i := M.symm ⟨j, htgt j hj⟩
    have hij : (M i).val = j := by simp [i]
    have hbig : ε₀ / 2 < (f (M i).val).diameter := by
      rw [hij]
      have := hlν _ hj.2.2.1 hj.2.2.2
      linarith
    exact ⟨i.val, (key i hbig).2 (hij.symm ▸ hj), hij⟩

theorem QualifyingCountConvergence_of : CriticalFK.S09.QualifyingCountConvergence := by
  intro μ ν Γ Δ l k hμ hν hw hat hm hsn hsl a b δ _ _ hδ hδ1 hcut
  obtain ⟨-, hfinn⟩ := qualifying_finite μ ν hw hat Γ Δ l k a b hδ
  obtain ⟨h1, h2⟩ := count_core hμ hν hw hat (fun n => occurrenceLoop (Γ := Γ n))
    (occurrenceLoop (Γ := Δ)) (fun n i => l n (occurrenceLoop i)) (fun j => k (occurrenceLoop j))
    (finite_large_occurrences Δ) (Eventually.of_forall hsn)
    (fun j => ⟨⟨(hsl j).1, (hsl j).2.1⟩, (hsl j).2.2⟩)
    (fun ε hε => (hm ε hε).mono fun n ⟨M, ⟨h1, h2, h3⟩, h4⟩ =>
      ⟨M.source, M.target, M.equiv, fun i => ⟨h1 i, h4 i⟩, h2, h3⟩) hδ hδ1 hcut
  exact ⟨h1, hfinn.and h2⟩

theorem U5_19a_of : CriticalFK.S09.U5_19a := U5_19a_from QualifyingCountConvergence_of

#print axioms QualifyingCountConvergence_of
end CriticalFK.P192
