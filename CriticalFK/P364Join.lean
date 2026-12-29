import CriticalFK.P364Record

/-! P364. L9.4, ordered ports: only the two walks which meet at the join are changed. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P364
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- First `m` terms of `f`, then `g`. -/
def glue {α : Type*} (m : ℕ) (f g : ℕ → α) (i : ℕ) : α := if i < m then f i else g (i - m)

theorem glue_lt {α : Type*} {m : ℕ} {f g : ℕ → α} {i : ℕ} (h : i < m) : glue m f g i = f i :=
  ite_eq_left h
theorem glue_ge {α : Type*} {m : ℕ} {f g : ℕ → α} (i : ℕ) : glue m f g (m + i) = g i := by
  simp [glue]
theorem glue_self {α : Type*} {m : ℕ} {f g : ℕ → α} : glue m f g m = g 0 := by simp [glue]
theorem glue_le {α : Type*} {m : ℕ} {f g : ℕ → α} (h : f m = g 0) {i : ℕ} (hi : i ≤ m) :
    glue m f g i = f i := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [glue_self, h]
  · exact glue_lt hi

/-- Two walks which end and begin near `y`, joined at a vertex of a small circuit. -/
theorem join_pair {E : PassageData Ω O W} (hE : Splicing E) (hpos : E.PositiveUnits) {ω : Ω}
    {j : ℕ} {p q c : W j} {y : O} {r R : ℝ} (hp : E.available ω j p) (hq : E.available ω j q)
    (hc : E.available ω j c) (cs : Surrounds (E.draw ω j c) y.1 r R)
    (p0 : R < dist (E.draw ω j p 0) y) (p1 : dist (E.draw ω j p 1) y < r)
    (q0 : dist (E.draw ω j q 0) y < r) (q1 : R < dist (E.draw ω j q 1) y) :
    ∃ p' q' : W j, E.available ω j p' ∧ E.available ω j q' ∧
      E.draw ω j p' 0 = E.draw ω j p 0 ∧ E.draw ω j p' 1 = E.draw ω j q' 0 ∧
      E.draw ω j q' 1 = E.draw ω j q 1 ∧ E.draw ω j p' 1 ∈ range (E.draw ω j c) ∧
      range (E.draw ω j p') ⊆ range (E.draw ω j p) ∪ range (E.draw ω j c) ∧
      range (E.draw ω j q') ⊆ range (E.draw ω j q) ∧
      E.cost ω j p' ≤ E.cost ω j p + E.cost ω j c ∧ E.cost ω j q' ≤ E.cost ω j q := by
  obtain ⟨a, a', ha, ha', haa⟩ := P363.exists_common_vertex hE hp hc cs
    (p := (E.draw ω j p).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
    (range_subset_iff.2 fun s => mem_range_self _) (by simpa using p1) (by simpa using p0)
  obtain ⟨b, b', hb, hb', hbb⟩ := P363.exists_common_vertex hE hq hc cs (p := E.draw ω j q)
    Subset.rfl q0 q1
  obtain ⟨p', n1, s1, f1, r1⟩ := (hE.1.1 ω j p hp).2.2.1 0 a (Nat.zero_le _) ha
  obtain ⟨q', n2, s2, f2, r2⟩ := (hE.1.1 ω j q hq).2.2.1 b _ hb le_rfl
  obtain ⟨v, hv, s3, f3, r3, n3⟩ := P363.exists_arc hE.1.1 hc ha' hb'
  obtain ⟨w, hw, m1, g1, g2, g3⟩ := P372.exists_concat hE p' hv (by rw [f1, s3, haa])
  have mono : ∀ {u v : W j}, E.edges ω j u ≤ E.edges ω j v → E.cost ω j u ≤ E.cost ω j v :=
    fun h => ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by exact_mod_cast h) (hpos j).le)
  refine ⟨w, _, hw, q', ?_, ?_, ?_, ?_, ?_, r2, ?_, mono (by omega)⟩
  · rw [g1, s1, (hE.1.1 ω j p hp).1]
  · rw [g2, f3, s2, hbb]
  · rw [f2, (hE.1.1 ω j q hq).2.1]
  · rw [g2]; exact r3 (mem_range_self 1)
  · rw [g3]; exact union_subset_union r1 r3
  · have hT := hpos j
    unfold PassageData.cost
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hT.le)
    have : E.edges ω j w ≤ E.edges ω j p + E.edges ω j c := by omega
    exact_mod_cast this

/-- Joining two chains at a point `y` different from the neighbouring marks. -/
theorem chain_join {E : PassageData Ω O W} (hE : Splicing E) (hpos : E.PositiveUnits) {ω : Ω}
    (hS : SmallCircuitsAt E ω) {m n : ℕ} {P Q : ℕ → O} {R S : ℕ → Set O} {c d : ℕ → ℝ≥0}
    (hy : P (m + 1) = Q 0) (hP : P m ≠ Q 0) (hQ : Q 1 ≠ Q 0) (hR : Q 0 ∈ R m)
    (h₁ : ChainRealized E ω (m + 1) P R c) (h₂ : ChainRealized E ω (n + 1) Q S d) :
    ChainRealized E ω (m + 1 + (n + 1)) (glue (m + 1) P Q) (glue (m + 1) R S)
      (glue (m + 1) c d) := by
  classical
  intro V hV ε η hε hη
  have hV₁ : ∀ i < m + 1, IsOpen (V i) ∧ R i ⊆ V i := fun i hi => by
    have := hV i (by omega)
    rwa [glue_lt hi] at this
  have hV₂ : ∀ i < n + 1, IsOpen (V (m + 1 + i)) ∧ S i ⊆ V (m + 1 + i) := fun i hi => by
    have := hV (m + 1 + i) (by omega)
    rwa [glue_ge] at this
  have hη2 : 0 < η / 2 := half_pos hη
  have hdP := dist_pos.2 hP
  have hdQ := dist_pos.2 hQ
  obtain ⟨ρ, σ, hρ, hρσ, hσ, hcirc⟩ := hS (Q 0) (V m ∩ Metric.ball (Q 0) ε)
    ((hV₁ m (by omega)).1.inter Metric.isOpen_ball)
    ⟨(hV₁ m (by omega)).2 hR, Metric.mem_ball_self (by exact_mod_cast hε)⟩
    (min (η / 2 : ℝ≥0) (min (dist (P m) (Q 0)) (dist (Q 1) (Q 0))))
    (lt_min (by exact_mod_cast hη2) (lt_min hdP hdQ))
  have hσ' := lt_min_iff.1 (lt_min_iff.1 hσ).2
  obtain ⟨δ, hδ, hδε, hδρ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ ε ∧ (δ : ℝ) ≤ ρ :=
    ⟨min ε ⟨ρ, hρ.le⟩, lt_min hε hρ, min_le_left _ _, NNReal.coe_le_coe.2 (min_le_right _ ⟨ρ, hρ.le⟩)⟩
  have hδε' : (δ : ℝ) ≤ ε := by exact_mod_cast hδε
  have hloss : ((η / 2 : ℝ≥0) : ℝ≥0∞) ≤ η := by exact_mod_cast half_le_self hη.le
  filter_upwards [h₁ V hV₁ δ (η / 2) hδ hη2, h₂ (fun i => V (m + 1 + i)) hV₂ δ (η / 2) hδ hη2,
    hcirc] with j ⟨u, hu, huc⟩ ⟨v, hv, hvc⟩ ⟨w, hw, _, ws, wr, wc⟩
  obtain ⟨u1, u2, u3, u4, u5⟩ := hu m (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv 0 (by omega)
  rw [hy] at u3
  obtain ⟨p, q, hp, hq, p0, p1, q1, pc, pr, qr, pk, qk⟩ := join_pair hE hpos u1 v1 hw ws
    (by have := dist_triangle_left (P m) (Q 0) (E.draw ω j (u m) 0); linarith [hσ'.1])
    (u3.trans_le hδρ) (v2.trans_le hδρ)
    (by have := dist_triangle_left (Q 1) (Q 0) (E.draw ω j (v 0) 1)
        simp only [zero_add] at v3; linarith [hσ'.2])
  have hyε : dist (E.draw ω j p 1) (Q 0) < ε := by
    obtain ⟨s, hs⟩ := pc
    exact hs ▸ (wr (mem_range_self s)).2
  have hwk : E.cost ω j w ≤ ((η / 2 : ℝ≥0) : ℝ≥0∞) :=
    wc.le.trans ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      ENNReal.ofReal_coe_nnreal.le)
  refine ⟨glue (m + 1) (Function.update u m p) (Function.update v 0 q), ?_, ?_⟩
  · intro i hi
    rcases lt_trichotomy i m with him | rfl | him
    · rw [glue_lt (by omega), glue_lt (by omega), glue_lt (by omega), glue_lt (by omega),
        Function.update_of_ne (by omega)]
      obtain ⟨a1, a2, a3, a4, a5⟩ := hu i (by omega)
      exact ⟨a1, a2.trans_le hδε', a3.trans_le hδε', a4, a5.trans (add_le_add le_rfl hloss)⟩
    · rw [glue_lt (by omega), glue_lt (by omega), glue_self, glue_lt (by omega),
        Function.update_self]
      refine ⟨hp, p0 ▸ u2.trans_le hδε', hyε, pr.trans (union_subset u4
        (wr.trans inter_subset_left)), pk.trans ((add_le_add u5 hwk).trans ?_)⟩
      rw [add_assoc]
      exact add_le_add le_rfl (by exact_mod_cast (add_halves η).le)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ i by omega)
      rw [add_assoc (m + 1) k 1, glue_ge, glue_ge, glue_ge, glue_ge]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Function.update_self]
        exact ⟨hq, p1 ▸ hyε, q1 ▸ v3.trans_le hδε', qr.trans v4,
          qk.trans (v5.trans (add_le_add le_rfl hloss))⟩
      · rw [Function.update_of_ne (by omega)]
        obtain ⟨a1, a2, a3, a4, a5⟩ := hv k (by omega)
        exact ⟨a1, a2.trans_le hδε', a3.trans_le hδε', a4, a5.trans (add_le_add le_rfl hloss)⟩
  · intro i hi
    rcases lt_trichotomy i m with him | rfl | him
    · rw [glue_lt (by omega), glue_lt (by omega), Function.update_of_ne (by omega)]
      by_cases h : i + 1 = m
      · rw [h, Function.update_self, p0, huc i (by omega), h]
      · rw [Function.update_of_ne h]; exact huc i (by omega)
    · rw [glue_lt (by omega), glue_self, Function.update_self, Function.update_self, p1]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ i by omega)
      rw [add_assoc (m + 1) k 1, glue_ge, glue_ge, Function.update_of_ne (Nat.succ_ne_zero k)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Function.update_self, q1]; exact hvc 0 (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hvc k (by omega)

end CriticalFK.P364
