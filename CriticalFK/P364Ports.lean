import CriticalFK.P364Join

/-! P364. L9.4, ordered ports: records which follow instructions, and the joined record. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P364
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- What a record which follows an instruction with at least one segment gives. -/
theorem chain_of_follows {E : PassageData Ω O W} (hE : E.WalkLaws) {ω : Ω} {K : Set O} {x y : O}
    {t : ℝ≥0} {p : PortInstruction O} (h : PortCertificate E ω K x y t p) :
    IsCompact K ∧ p.IsOpen ∧ ∃ (P : ℕ → O) (R : ℕ → Set O) (c : ℕ → ℝ≥0) (ε : ℝ), 0 < ε ∧
      P 0 = x ∧ P p.segments = y ∧ ChainRealized E ω p.segments P R c ∧
      (∑ l ∈ Finset.range p.segments, c l ≤ t) ∧
      (∀ i < p.segments, IsCompact (R i) ∧ P i ∈ R i ∧ P (i + 1) ∈ R i ∧ R i ⊆ K) ∧
      (∀ i : Fin (p.segments + 1), Metric.closedBall (P i.val) ε ⊆ p.port i) ∧
      ∀ i : Fin p.segments, ∀ z ∈ R i.val, Metric.closedBall z ε ⊆ p.tube i := by
  obtain ⟨r, ⟨hK, h0, h1, hs0, hs1, hsm, hsub, hc, hu⟩, hr, ho, s, ε, hε, hs, s0, s1, hp, ht⟩ := h
  have e0 : ext s 0 = 0 := (ext_eq s 0).trans s0
  have e1 : ext s p.segments = 1 := (ext_eq s (Fin.last _)).trans s1
  have em : Monotone (ext s) := fun a b hab => hs (by
    simp only [Fin.mk_le_mk]; omega)
  refine ⟨hK, ho, _, _, _, ε, hε, ?_, ?_, chain_of_record hE hr hs s0 s1, ?_, ?_, ?_, ?_⟩
  · simp only [e0, h0]
  · simp only [e1, h1]
  · have : ∀ n, ∑ l ∈ Finset.range n, (r.spent (ext s (l + 1)) - r.spent (ext s l)) =
        r.spent (ext s n) := by
      intro n
      induction n with
      | zero => simp [e0, hs0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, add_tsub_cancel_of_le (hsm (em (Nat.le_succ n)))]
    rw [this, e1]; exact hs1
  · intro i hi
    have hab := em (Nat.le_succ i)
    obtain ⟨a1, a2, a3⟩ := hc _ _ hab
    refine ⟨a1, a2, a3, Subset.trans ?_ hsub⟩
    have h2 : (0 : MarkTime) ≤ ext s i := (ext s i).2.1
    have h3 : ext s (i + 1) ≤ 1 := (ext s (i + 1)).2.2
    rw [hu 0 (ext s i) 1 h2 (hab.trans h3), hu (ext s i) (ext s (i + 1)) 1 hab h3]
    exact subset_union_left.trans subset_union_right
  · intro i
    simp only [ext_eq]
    exact hp i
  · intro i z hz
    refine ht i z ?_
    have h2 := ext_eq s i.castSucc
    have h3 := ext_eq s i.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h2 h3
    simpa only [h2, h3] using hz

/-- The step record follows an instruction as soon as its data do. -/
theorem stepRecord_follows {p : PortInstruction O} (ho : p.IsOpen) (hn : 0 < p.segments)
    {P : ℕ → O} {R : ℕ → Set O} {c : ℕ → ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ i < p.segments, P i ∈ R i)
    (hP : ∀ i : Fin (p.segments + 1), Metric.closedBall (P i.val) ε ⊆ p.port i)
    (hT : ∀ i : Fin p.segments, ∀ z ∈ R i.val, Metric.closedBall z ε ⊆ p.tube i) :
    RecordFollows (stepRecord p.segments P R c) p := by
  refine ⟨ho, mark hn, ε, hε, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity))
  · ext; simp [mark]
  · ext
    have : (p.segments : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [mark, this]
  · intro i
    simp only [stepRecord, step_mark]
    exact hP i
  · intro i z hz
    refine hT i z ?_
    simp only [stepRecord, step_mark, Fin.val_castSucc, Fin.val_succ, mem_union,
      mem_singleton_iff, mem_iUnion, Finset.mem_Ico, exists_prop] at hz
    rcases hz with rfl | ⟨l, hl, hz⟩
    · exact hR i.val i.2
    · obtain rfl : l = i.val := by omega
      exact hz

/-- Ordered ports, with explicit protection and exact budget. -/
theorem port_join {E : PassageData Ω O W} (hE : Splicing E) (hpos : E.PositiveUnits) {ω : Ω}
    (hS : SmallCircuitsAt E ω) {K₁ K₂ V : Set O} {x y z : O} {t u : ℝ≥0} {p q : PortInstruction O}
    (hV : JoinMargin p q y V) (h₁ : PortCertificate E ω K₁ x y t p)
    (h₂ : PortCertificate E ω K₂ y z u q) :
    PortCertificate E ω (K₁ ∪ K₂) x z (t + u) (appendPorts p q) := by
  obtain ⟨-, hyV, -, hVp, hVq, a₀, b₀, -, -, -⟩ := hV
  obtain ⟨hK₁, ho₁, P, R, c, ε₁, hε₁, P0, P1, hPc, hct, hR, hPp, hPt⟩ :=
    chain_of_follows hE.1.1 h₁
  obtain ⟨hK₂, ho₂, Q, S, d, ε₂, hε₂, Q0, Q1, hQc, hdt, hS', hQp, hQt⟩ :=
    chain_of_follows hE.1.1 h₂
  obtain ⟨M, port, tube⟩ := p
  obtain ⟨N, port', tube'⟩ := q
  simp only at *
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 from fun h => by
    subst h; exact a₀.elim0)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 from fun h => by
    subst h; exact b₀.elim0)
  simp only [Nat.succ_eq_add_one] at *
  have hyQ : P (m + 1) = Q 0 := P1.trans Q0.symm
  have hPm : P m ≠ Q 0 := by
    intro h
    refine disjoint_left.1 (hVp ⟨m, by omega⟩ (by simp)) hyV ?_
    rw [← Q0, ← h]
    exact hPp ⟨m, by omega⟩ (Metric.mem_closedBall_self hε₁.le)
  have hQ1 : Q 1 ≠ Q 0 := by
    intro h
    refine disjoint_left.1 (hVq ⟨1, by omega⟩ (by simp)) hyV ?_
    rw [← Q0, ← h]
    exact hQp ⟨1, by omega⟩ (Metric.mem_closedBall_self hε₂.le)
  have hchain := chain_join hE hpos hS hyQ hPm hQ1 (hyQ ▸ (hR m (by omega)).2.2.1) hPc hQc
  have hN : 0 < m + 1 + (n + 1) := by omega
  have hcomp : ∀ i < m + 1 + (n + 1), IsCompact (glue (m + 1) R S i) ∧
      glue (m + 1) P Q i ∈ glue (m + 1) R S i ∧
      glue (m + 1) P Q (i + 1) ∈ glue (m + 1) R S i ∧ glue (m + 1) R S i ⊆ K₁ ∪ K₂ := by
    intro i hi
    rcases lt_or_ge i (m + 1) with h | h
    · rw [glue_lt h, glue_lt h, glue_le hyQ (by omega)]
      obtain ⟨a1, a2, a3, a4⟩ := hR i h
      exact ⟨a1, a2, a3, a4.trans subset_union_left⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_assoc (m + 1) k 1, glue_ge, glue_ge, glue_ge]
      obtain ⟨a1, a2, a3, a4⟩ := hS' k (by omega)
      exact ⟨a1, a2, a3, a4.trans subset_union_right⟩
  have hsum : ∑ l ∈ Finset.range (m + 1 + (n + 1)), glue (m + 1) c d l ≤ t + u := by
    rw [Finset.sum_range_add]
    refine add_le_add (le_trans (Finset.sum_le_sum fun i hi => ?_) hct)
      (le_trans (Finset.sum_le_sum fun i _ => ?_) hdt)
    · exact (glue_lt (Finset.mem_range.1 hi)).le
    · exact (glue_ge i).le
  have hco := stepRecord_coherent hN (hK₁.union hK₂) hcomp hsum
  rw [glue_lt (by omega), glue_ge, P0, Q1] at hco
  refine ⟨_, hco, stepRecord_realizes hE hpos hN hchain,
    stepRecord_follows (p := appendPorts ⟨m + 1, port, tube⟩ ⟨n + 1, port', tube'⟩) ⟨?_, ?_⟩ hN
      (lt_min hε₁ hε₂) (fun i hi => (hcomp i hi).2.1) ?_ ?_⟩
  · intro i
    simp only [appendPorts]
    split_ifs
    · exact ho₁.1 _
    · exact (ho₁.1 _).inter (ho₂.1 _)
    · exact ho₂.1 _
  · intro i
    simp only [appendPorts]
    split_ifs
    · exact ho₁.2 _
    · exact ho₂.2 _
  · rintro ⟨i, hi⟩
    simp only [appendPorts] at hi ⊢
    split_ifs with h h'
    · rw [glue_lt h]
      exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans (hPp ⟨i, by omega⟩)
    · subst h'
      rw [glue_self]
      exact subset_inter ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
        (hyQ ▸ hPp (Fin.last _)))
        ((Metric.closedBall_subset_closedBall (min_le_right _ _)).trans (hQp 0))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [glue_ge]
      simp only [add_tsub_cancel_left]
      exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans (hQp ⟨k, by omega⟩)
  · rintro ⟨i, hi⟩ w hw
    simp only [appendPorts] at hi hw ⊢
    split_ifs with h
    · rw [glue_lt h] at hw
      exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans (hPt ⟨i, h⟩ w hw)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [glue_ge] at hw
      simp only [add_tsub_cancel_left]
      exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans
        (hQt ⟨k, by omega⟩ w hw)

theorem port_mono {E : PassageData Ω O W} {ω : Ω} {K : Set O} {x y : O} {t t' : ℝ≥0}
    {p : PortInstruction O} (h : PortCertificate E ω K x y t p) (ht : t ≤ t') :
    PortCertificate E ω K x y t' p := by
  obtain ⟨r, ⟨a, b, c, d, e, f⟩, hr⟩ := h
  exact ⟨r, ⟨a, b, c, d, e.trans ht, f⟩, hr⟩

/-- L9.4, ordered ports. No hypotheses. -/
theorem L9_4_ports_of : S17.L9_4_ports := by
  intro Ω O W E hE hpos _ ω _ hS U K₁ K₂ V x y z t u p q _ h₁U h₂U _ _ hV h₁ h₂
  have h := port_join hE hpos hS hV h₁ h₂
  have hK : IsCompact (K₁ ∪ K₂) := by
    obtain ⟨r, hr, -⟩ := h
    exact hr.1
  exact ⟨K₁ ∪ K₂, hK, union_subset h₁U h₂U, fun η _ => port_mono h le_self_add⟩

end CriticalFK.P364
