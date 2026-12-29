import CriticalFK.P364Chain

/-! P364. Records with finitely many essential marks and finite chains of walks are the same. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P364
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- Eventually there are `n` successive walks: number `i` goes from near `P i` to near `P (i+1)`
inside any given neighborhood of `R i` with cost at most `c i` plus a loss. -/
def ChainRealized (E : PassageData Ω O W) (ω : Ω) (n : ℕ) (P : ℕ → O) (R : ℕ → Set O)
    (c : ℕ → ℝ≥0) : Prop :=
  ∀ V : ℕ → Set O, (∀ i < n, IsOpen (V i) ∧ R i ⊆ V i) → ∀ ε η : ℝ≥0, 0 < ε → 0 < η →
    ∀ᶠ j in atTop, ∃ v : ℕ → W j,
      (∀ i < n, E.available ω j (v i) ∧ dist (E.draw ω j (v i) 0) (P i) < ε ∧
        dist (E.draw ω j (v i) 1) (P (i + 1)) < ε ∧ range (E.draw ω j (v i)) ⊆ V i ∧
        E.cost ω j (v i) ≤ (c i : ℝ≥0∞) + η) ∧
      ∀ i, i + 1 < n → E.draw ω j (v i) 1 = E.draw ω j (v (i + 1)) 0

/-- Marks as a sequence, constant after the last one. -/
def ext {n : ℕ} (s : Fin (n + 1) → MarkTime) (i : ℕ) : MarkTime := s ⟨min i n, by omega⟩

theorem ext_eq {n : ℕ} (s : Fin (n + 1) → MarkTime) (i : Fin (n + 1)) : ext s i.val = s i := by
  unfold ext; congr 1; ext; simp; omega

theorem chain_of_record {E : PassageData Ω O W} (hE : E.WalkLaws) {ω : Ω}
    {r : CertificateRecord O} (hr : RealizesRecord E ω r) {n : ℕ} {s : Fin (n + 1) → MarkTime}
    (hs : Monotone s) (h0 : s 0 = 0) (h1 : s (Fin.last n) = 1) :
    ChainRealized E ω n (fun i => r.point (ext s i))
      (fun i => r.subrange (ext s i) (ext s (i + 1)))
      (fun i => r.spent (ext s (i + 1)) - r.spent (ext s i)) := by
  classical
  intro V hV ε η hε hη
  have h := hr n s hs h0 h1 (fun a b => if a.val + 1 = b.val then V a.val else univ) (by
    intro a b _
    by_cases h : a.val + 1 = b.val
    · have := hV a.val (by omega)
      simp only [h, ext_eq] at this
      simpa only [h, ite_true] using this
    · simp [h]) ε η hε hη
  filter_upwards [h] with j ⟨w, k, hw, hk, _, hkn, hd, hp⟩
  have hkw : ∀ a, k a ≤ E.edges ω j w := fun a => hkn ▸ hk (Fin.le_last a)
  let k' : ℕ → ℕ := fun i => k ⟨min i n, by omega⟩
  have key : ∀ i < n, ∃ a b : Fin (n + 1), a.val = i ∧ b.val = i + 1 ∧ a ≤ b ∧
      k' i = k a ∧ k' (i + 1) = k b := by
    intro i hi
    refine ⟨⟨i, by omega⟩, ⟨i + 1, by omega⟩, rfl, rfl, by simp, ?_, ?_⟩ <;>
      (simp only [k']; congr 1; ext; simp; omega)
  refine ⟨fun i => E.part j w (k' i) (k' (i + 1)), ?_, ?_⟩
  · intro i hi
    obtain ⟨a, b, rfl, hb, hab, ha', hb'⟩ := key i hi
    obtain ⟨q1, q2, q3⟩ := hp a b hab
    obtain ⟨-, -, e0, e1, -⟩ := (hE ω j w hw).2.2.1 _ _ (hk hab) (hkw b)
    simp only [ha', hb']
    rw [← hb, ext_eq, ext_eq]
    rw [e0, e1]
    refine ⟨q1, hd a, hd b, ?_, q3⟩
    simpa [hb] using q2
  · intro i hi
    obtain ⟨a, b, -, -, hab, ha', hb'⟩ := key i (by omega)
    obtain ⟨a₂, b₂, -, -, hab₂, ha₂, hb₂⟩ := key (i + 1) hi
    have e1 := ((hE ω j w hw).2.2.1 _ _ (hk hab) (hkw b)).2.2.2.1
    have e2 := ((hE ω j w hw).2.2.1 _ _ (hk hab₂) (hkw b₂)).2.2.1
    simp only
    rw [ha', hb', e1, hb₂, ← hb', ha₂, e2]

/-- The step of a mark. -/
def step (n : ℕ) (q : MarkTime) : ℕ := ⌊q.1 * n⌋₊

theorem step_mono (n : ℕ) : Monotone (step n) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

theorem step_zero (n : ℕ) : step n 0 = 0 := by simp [step]
theorem step_one (n : ℕ) : step n 1 = n := by simp [step]

theorem step_le (n : ℕ) (q : MarkTime) : step n q ≤ n :=
  (step_mono n (show q ≤ 1 from q.2.2)).trans_eq (step_one n)

def mark {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) : MarkTime :=
  ⟨(i.val : ℚ) / n, by positivity, by
    rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast Nat.lt_succ_iff.1 i.2⟩

theorem step_mark {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) : step n (mark hn i) = i.val := by
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [step, mark, div_mul_cancel₀ _ this]

/-- The record which stays at `P i` between the marks `i/n` and `(i+1)/n`. -/
def stepRecord (n : ℕ) (P : ℕ → O) (R : ℕ → Set O) (c : ℕ → ℝ≥0) : CertificateRecord O where
  point q := P (step n q)
  spent q := ∑ l ∈ Finset.range (step n q), c l
  subrange a b := {P (step n a)} ∪ ⋃ l ∈ Finset.Ico (step n a) (step n b), R l

theorem stepRecord_coherent {n : ℕ} (hn : 0 < n) {P : ℕ → O} {R : ℕ → Set O} {c : ℕ → ℝ≥0}
    {K : Set O} {t : ℝ≥0} (hK : IsCompact K)
    (hR : ∀ i < n, IsCompact (R i) ∧ P i ∈ R i ∧ P (i + 1) ∈ R i ∧ R i ⊆ K)
    (ht : ∑ l ∈ Finset.range n, c l ≤ t) :
    (stepRecord n P R c).Coherent K (P 0) (P n) t := by
  have last : ∀ a b, step n a < step n b → P (step n b) ∈ ⋃ l ∈ Finset.Ico (step n a) (step n b),
      R l := by
    intro a b hab
    have hb := step_le n b
    have h := (hR (step n b - 1) (by omega)).2.2.1
    rw [show step n b - 1 + 1 = step n b by omega] at h
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) h
  refine ⟨hK, by simp [stepRecord, step_zero], by simp [stepRecord, step_one],
    by simp [stepRecord, step_zero], by simpa [stepRecord, step_one] using ht, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (step_mono n hab))
  · simp only [stepRecord, step_zero, step_one]
    refine union_subset (singleton_subset_iff.2 ((hR 0 hn).2.2.2 (hR 0 hn).2.1)) ?_
    exact iUnion₂_subset fun l hl => (hR l (Finset.mem_Ico.1 hl).2).2.2.2
  · intro a b hab
    refine ⟨isCompact_singleton.union ((Finset.Ico _ _).isCompact_biUnion fun l hl =>
      (hR l ((Finset.mem_Ico.1 hl).2.trans_le (step_le n b))).1), Or.inl rfl, ?_⟩
    rcases (step_mono n hab).eq_or_lt with h | h
    · exact Or.inl (congrArg P h.symm)
    · exact Or.inr (last a b h)
  · intro a b d hab hbd
    have h1 := step_mono n hab
    have h2 := step_mono n hbd
    ext x
    simp only [stepRecord, mem_union, mem_singleton_iff, mem_iUnion, Finset.mem_Ico, exists_prop]
    constructor
    · rintro (h | ⟨l, hl, hx⟩)
      · exact .inl (.inl h)
      · rcases lt_or_ge l (step n b) with h | h
        · exact .inl (.inr ⟨l, ⟨hl.1, h⟩, hx⟩)
        · exact .inr (.inr ⟨l, ⟨h, hl.2⟩, hx⟩)
    · rintro ((h | ⟨l, hl, hx⟩) | (h | ⟨l, hl, hx⟩))
      · exact .inl h
      · exact .inr ⟨l, ⟨hl.1, by omega⟩, hx⟩
      · rcases h1.eq_or_lt with h' | h'
        · exact .inl (h.trans (congrArg P h'.symm))
        · have h3 := last a b h'
          simp only [mem_iUnion, Finset.mem_Ico, exists_prop] at h3
          obtain ⟨l, hl, hx⟩ := h3
          exact .inr ⟨l, ⟨hl.1, by omega⟩, h ▸ hx⟩
      · exact .inr ⟨l, ⟨by omega, hl.2⟩, hx⟩

theorem stepRecord_realizes {E : PassageData Ω O W} (hE : Splicing E) (hpos : E.PositiveUnits)
    {ω : Ω} {n : ℕ} (hn : 0 < n) {P : ℕ → O} {R : ℕ → Set O} {c : ℕ → ℝ≥0}
    (h : ChainRealized E ω n P R c) : RealizesRecord E ω (stepRecord n P R c) := by
  intro m s hs h0 h1 V hV ε η hε hη
  let φ : Fin (m + 1) → ℕ := fun a => step n (s a)
  have hφ : Monotone φ := (step_mono n).comp hs
  have hφn : ∀ a, φ a ≤ n := fun a => step_le n _
  -- one endpoint loss which also keeps the marked vertices inside every open set
  obtain ⟨δ, hδ, hδε, hδV⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ ε ∧
      ∀ a b, a ≤ b → Metric.ball (P (φ a)) δ ⊆ V a b := by
    have : ∀ a b, ∃ δ : ℝ≥0, 0 < δ ∧ (a ≤ b → Metric.ball (P (φ a)) δ ⊆ V a b) := by
      intro a b
      by_cases hab : a ≤ b
      · obtain ⟨d, hd, hd'⟩ := Metric.isOpen_iff.1 (hV a b hab).1 (P (φ a))
          ((hV a b hab).2 (Or.inl rfl))
        exact ⟨⟨d, hd.le⟩, hd, fun _ => hd'⟩
      · exact ⟨1, one_pos, fun h => absurd h hab⟩
    choose d hd hd' using this
    refine ⟨min ε (Finset.univ.inf' Finset.univ_nonempty fun p : Fin (m + 1) × Fin (m + 1) =>
      d p.1 p.2), lt_min hε ((Finset.lt_inf'_iff _).2 fun p _ => hd _ _), min_le_left _ _, ?_⟩
    intro a b hab
    refine (Metric.ball_subset_ball ?_).trans (hd' a b hab)
    exact_mod_cast (min_le_right _ _).trans (Finset.inf'_le (fun p : Fin (m + 1) × Fin (m + 1) =>
      d p.1 p.2) (Finset.mem_univ (a, b)))
  let V' : ℕ → Set O := fun l => ⋂ a, ⋂ b, ⋂ (_ : a ≤ b ∧ φ a ≤ l ∧ l < φ b), V a b
  have hV' : ∀ i < n, IsOpen (V' i) ∧ R i ⊆ V' i := by
    intro i _
    refine ⟨isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun hab => (hV a b hab.1).1, ?_⟩
    refine subset_iInter fun a => subset_iInter fun b => subset_iInter fun hab => ?_
    refine Subset.trans ?_ (hV a b hab.1).2
    exact subset_union_of_subset_right
      (subset_biUnion_of_mem (u := R) (Finset.mem_coe.2 (Finset.mem_Ico.2 hab.2))) _
  have hη' : 0 < η / n := div_pos hη (by exact_mod_cast hn)
  filter_upwards [h V' hV' δ (η / n) hδ hη'] with j ⟨v, hv, hvc⟩
  obtain ⟨w, hw, hwn, hw1, hwi⟩ := exists_chain hE (n - 1) v (fun i hi => (hv i (by omega)).1)
    (fun i hi => hvc i (by omega))
  rw [show n - 1 + 1 = n by omega] at hwn
  have hvert : ∀ i ≤ n, dist (E.vertex ω j w (pos E ω j v i)) (P i) < δ := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [← hwn, (hE.1.1 ω j w hw).2.1, hw1]
      have := (hv (i - 1) (by omega)).2.2.1
      rwa [show i - 1 + 1 = i by omega] at this
    · rw [(hwi i (by omega)).1]; exact (hv i hi).2.1
  refine ⟨w, fun a => pos E ω j v (φ a), hw, (pos_mono v).comp hφ, ?_, ?_, ?_, ?_⟩
  · simp [φ, h0, step_zero, pos]
  · simp only [φ, h1, step_one, hwn]
  · exact fun a => (hvert _ (hφn a)).trans_le (by exact_mod_cast hδε)
  · intro a b hab
    obtain ⟨p1, p2, p3⟩ := chain_part hE hpos hw hwn (fun i hi => (hwi i (by omega)).2)
      (G := V a b) (hφ hab) (hφn b) (hδV a b hab (hvert _ (hφn a))) (fun i h1 h2 =>
        (hv i (h2.trans_le (hφn b))).2.2.2.1.trans
          ((iInter_subset _ a).trans ((iInter_subset _ b).trans
            (iInter_subset _ ⟨hab, h1, h2⟩))))
    refine ⟨p1, p2, p3.trans_le ?_⟩
    have e1 : (stepRecord n P R c).spent (s b) - (stepRecord n P R c).spent (s a) =
        ∑ i ∈ Finset.Ico (φ a) (φ b), c i := by
      change ∑ l ∈ Finset.range (φ b), c l - ∑ l ∈ Finset.range (φ a), c l = _
      rw [← Finset.sum_range_add_sum_Ico c (hφ hab)]
      exact add_tsub_cancel_left _ _
    have e2 : ∑ i ∈ Finset.Ico (φ a) (φ b), (c i + η / n) ≤
        ∑ i ∈ Finset.Ico (φ a) (φ b), c i + η := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      have : ((φ b - φ a : ℕ) : ℝ≥0) ≤ n := by exact_mod_cast (Nat.sub_le _ _).trans (hφn b)
      calc _ ≤ (n : ℝ≥0) * (η / n) := mul_le_mul_left this _
        _ = η := mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
    rw [e1]
    refine (Finset.sum_le_sum fun i hi =>
      (hv i ((Finset.mem_Ico.1 hi).2.trans_le (hφn b))).2.2.2.2).trans ?_
    exact_mod_cast e2

end CriticalFK.P364
