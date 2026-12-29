import CriticalFK.P2228Sees
import CriticalFK.P2051Rows

/-! P2228: **the form of the lines.** For one creating port and one consumer all lines of the direction σ have w = κ (ε a + X) + i D with a in one family of constants, D the size of
the disk in front of the consumer and |i| ≤ 3 (`Frm`). So two of them are equal or at least ρ P apart (`Frm.sep`). `port_dir`: the compiler takes the natural direction,
or all common slots have the consumer position 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2228
open P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P1345 (Sg)
open P2051 (sgn)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- Finitely many sequences: one ρ. -/
theorem unif {ι : Type*} (hP : Tendsto p.scale atTop atTop) {s : Set ι} (hs : s.Finite) {Q : ι → ℕ → ℤ} (H : ∀ x ∈ s, Ap p (Q x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ x ∈ s, Q x j = 0 ∨ ρ * p.scale j ≤ |(Q x j : ℝ)| := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, .of_forall fun _ _ h => h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨ρ, h0, h1⟩ := ih fun x hx => H x (.inr hx)
    obtain ⟨ρ', h0', h1'⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, Q a j = 0 ∨ ρ * p.scale j ≤ |(Q a j : ℝ)| := by
      rcases H a (.inl rfl) with h | ⟨ρ, h2, h3⟩
      exacts [⟨1, one_pos, h.mono fun j hj => .inl hj⟩, ⟨ρ, h2, h3.mono fun j hj => .inr hj⟩]
    refine ⟨min ρ ρ', lt_min h0 h0', ?_⟩
    filter_upwards [h1, h1', hP.eventually_ge_atTop 0] with j k1 k2 k3 x hx
    rcases hx with rfl | hx
    · exact k2.imp_right fun h => (mul_le_mul_of_nonneg_right (min_le_right _ _) k3).trans h
    · exact (k1 x hx).imp_right fun h => (mul_le_mul_of_nonneg_right (min_le_left _ _) k3).trans h

/-- The form of the lines of one creating port and one consumer. -/
def Frm (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (W : ℕ → ℤ → ℤ → Prop) : Prop :=
  ∃ L t, Fm p ω h m n L ∧ IsCut h n t ∧ ∃ ε ε' : ℤ, Sg ε ∧ Sg ε' ∧ ∃ X : ℕ → ℤ, ∀ᶠ j in atTop, ∀ σ w, W j σ w →
    Sg σ ∧ ∃ a ∈ L, ∃ i : ℤ, |i| ≤ 3 ∧ w = σ * ε' * (ε * a j + X j) + i * sz p ω h m n t j

theorem Sg.sq {a : ℤ} (h : Sg a) : a * a = 1 := by rcases h with rfl | rfl <;> rfl

/-- **Two lines of one direction.** -/
theorem Frm.sep (G : Good p ω h m) (hn : Here p ω n) {W : ℕ → ℤ → ℤ → Prop} (F : Frm p ω h m n W) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ σ w w', W j σ w → W j σ w' → w ≠ w' → ρ * p.scale j ≤ |(w : ℝ) - w'| := by
  obtain ⟨L, t, hL, ht, ε, ε', hε, hε', X, hW⟩ := F
  have fin : ({x : (ℕ → ℤ) × (ℕ → ℤ) × ℤ | x.1 ∈ L ∧ x.2.1 ∈ L ∧ x.2.2 ∈ Icc (-6 : ℤ) 6}).Finite :=
    ((List.finite_toSet L).prod ((List.finite_toSet L).prod (finite_Icc (-6 : ℤ) 6))).subset fun x hx => ⟨hx.1, hx.2.1, hx.2.2⟩
  obtain ⟨ρ, h0, h1⟩ := unif G.env.set.ready.base.scale fin (Q := fun x j => x.1 j - x.2.1 j + x.2.2 * sz p ω h m n t j)
    fun x hx => hL.size G hn ht hx.1 hx.2.1 x.2.2
  refine ⟨ρ, h0, ?_⟩
  filter_upwards [h1, hW] with j k1 k2 σ w w' hw hw' hne
  obtain ⟨hσ, a, ha, i, hi, e⟩ := k2 σ w hw
  obtain ⟨-, a', ha', i', hi', e'⟩ := k2 σ w' hw'
  have hκ : Sg (σ * ε' * ε) := (hσ.mul hε').mul hε
  have hs := Sg.sq hκ
  have e1 : w - w' = (σ * ε' * ε) * (a j - a' j + (σ * ε' * ε) * (i - i') * sz p ω h m n t j) := by
    rw [e, e']; linear_combination (-(i - i') * sz p ω h m n t j) * hs
  have hb : (σ * ε' * ε) * (i - i') ∈ Icc (-6 : ℤ) 6 := by
    have := abs_le.1 hi
    have := abs_le.1 hi'
    rcases hκ with h | h <;> rw [h] <;> constructor <;> omega
  have e2 : |(w : ℝ) - w'| = |((a j - a' j + (σ * ε' * ε) * (i - i') * sz p ω h m n t j : ℤ) : ℝ)| := by
    rw [← Int.cast_sub, e1, ← Int.cast_abs, ← Int.cast_abs, hκ.abs]
  rcases k1 (a, a', (σ * ε' * ε) * (i - i')) ⟨ha, ha', hb⟩ with h | h
  · exact absurd (sub_eq_zero.1 (by rw [e1]; dsimp only at h; rw [h, mul_zero])) hne
  · rw [e2]; exact h

/-- **The direction.** Every common label has e = c + τ b with c in V; then the compiler takes τ, or all common slots have the position 0. -/
theorem port_dir {A B : List (ℕ × ℕ)} {τ : ℤ} (hτ : Sg τ) {V : Finset ℤ} (hV : ∀ v e b, (v, e) ∈ A → (v, b) ∈ B → ∃ c ∈ V, (e : ℤ) = c + τ * b)
    (hW : V.card * V.card < (P1684.common A B).card ∨ ∀ b ∈ P1684.common A B, b = 0) :
    sgn (transportReversed A B) = τ ∨ ∀ v e b, (v, e) ∈ A → (v, b) ∈ B → b = 0 := by
  rcases hW with hW | hW
  · refine .inl ?_
    obtain ⟨σ, hσ⟩ : ∃ σ : Bool, sgn σ = τ := by rcases hτ with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    rw [P1684.many_natural (σ := σ) (V := V.image fun c => -(τ * c)) (fun y hy => ?_)
      ((Nat.mul_le_mul Finset.card_image_le Finset.card_image_le).trans_lt hW), hσ]
    obtain ⟨v, a, b, h1, h2, rfl⟩ := P1684.mem_values.1 hy
    obtain ⟨c, hc, h3⟩ := hV v a b h1 h2
    refine Finset.mem_image.2 ⟨c, hc, ?_⟩
    change _ = (b : ℤ) - sgn σ * a
    rw [hσ, h3]; linear_combination (b : ℤ) * (Sg.sq hτ)
  · exact .inr fun v e b h1 h2 => hW b (P1684.mem_common.2 ⟨v, e, h1, h2⟩)

/-- The value of a transport, from the constant c. -/
theorem value_of {A B : List (ℕ × ℕ)} {τ : ℤ} (hτ : Sg τ) {V : Finset ℤ} (hV : ∀ v e b, (v, e) ∈ A → (v, b) ∈ B → ∃ c ∈ V, (e : ℤ) = c + τ * b)
    (hW : V.card * V.card < (P1684.common A B).card ∨ ∀ b ∈ P1684.common A B, b = 0) {z : ℤ} (hz : z ∈ transportValues A B (transportReversed A B)) :
    ∃ c ∈ V, z = -(sgn (transportReversed A B) * c) := by
  obtain ⟨v, a, b, h1, h2, rfl⟩ := P1684.mem_values.1 hz
  obtain ⟨c, hc, h3⟩ := hV v a b h1 h2
  refine ⟨c, hc, ?_⟩
  change (b : ℤ) - sgn (transportReversed A B) * a = _
  rcases port_dir hτ hV hW with h | h
  · rw [h, h3]; linear_combination (-(b : ℤ)) * (Sg.sq hτ)
  · rw [h3, h v a b h1 h2]; push_cast; ring

theorem sgn_sg (b : Bool) : Sg (sgn b) := by cases b <;> simp [sgn, Sg]

/-- What a side port reads at the state w. -/
def Rd {k : ℕ+} {M : ST1.Decorated k} (w : PeelState M) (s : F14.Side) (v b : ℕ) : Prop :=
  (v, b) ∈ sideLabels w.frame s ∨ (s = .left ∧ v = w.frame.target ∧ b = (w.frame.sideList .left).length + 1)

/-- **From the family on the slots to a side port**: constants and size of the disk. -/
theorem SideD.port {t : MosaicTime} (A : SideD p ω h m S n t) : ∃ ρ : ℤ, Sg ρ ∧ ∃ L, Fm p ω h m n L ∧ ∀ᶠ j in atTop, ∀ w,
    mosaicState (p.finite j ω) n (stp p ω h m n t j) = some w → ∀ (s : F14.Side) (v e b : ℕ), (v, e) ∈ S j → Rd w s v b →
      ∃ a ∈ L, ∃ i ∈ ({-1, 0, 1} : Finset ℤ), (e : ℤ) = (a j + ρ * dir s * (1 + sideLen (p.finite j ω) n (stp p ω h m n t j) s) + i * sz p ω h m n t j) + -(ρ * dir s) * b := by
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.cov
  refine ⟨ρ, hρ, L, hL, ?_⟩
  filter_upwards [hc] with j hj w hw s v e b hv hb
  obtain ⟨g1, g2, g3⟩ := hj w hw v e hv
  simp only [sz, sideLen_eq hw]
  rcases hb with hb | ⟨rfl, hb, rfl⟩
  · rcases mem_sideLabels.1 hb with ⟨rfl, h1⟩ | ⟨q, h1, h2⟩
    · obtain ⟨s', a, ha, he⟩ := g2 h1.symm
      by_cases hs : s' = s
      · subst hs; exact ⟨a, ha, 0, by simp, by rw [he]; push_cast; ring⟩
      · refine ⟨a, ha, -(ρ * dir s), ?_, ?_⟩
        · rcases hρ with rfl | rfl <;> cases s <;> simp [dir]
        · rw [he]; cases s <;> cases s' <;> first | exact (hs rfl).elim | (simp only [dir]; push_cast; ring)
    · obtain ⟨a, ha, he⟩ := g1 s q h2
      exact ⟨a, ha, 0, by simp, by rw [he, ← h1]; push_cast; ring⟩
  · obtain ⟨a, ha, he⟩ := g3 hb.symm
    exact ⟨a, ha, 0, by simp, by rw [he]; push_cast; ring⟩

end CriticalFK.P2228
