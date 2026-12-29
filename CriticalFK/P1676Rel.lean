import CriticalFK.P1676Pair
import CriticalFK.P1644Corner

/-! P1676: a relation between special values of two independent Cauchy paths is trivial at its last place. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1676
open F04 F04.Jumps MoT.Lev P143 P1644

variable {F : Set ℝ≥0}

/-- `x` is a special value of the side `s` at the time `t`. -/
def PF (F : Set ℝ≥0) (W : Fin 2 → SP) (s : Fin 2) (t : ℝ≥0) (x : ℝ) : Prop :=
  Val (W s).val t x ∧ (t ∈ F ∨ (∃ j, J (W j).val t) ∨ (BackAt (W s).val t x ∧ FwdAt (W s).val t x))

theorem PF.pat {W : Fin 2 → SP} {s : Fin 2} {t q : ℝ≥0} {x : ℝ} (h : PF F W s t x) (ht : t < q) : PAt F q (W 0).val (W 1).val t x := by
  refine .inr ⟨ht, ?_⟩
  obtain ⟨h1, h2⟩ := h
  fin_cases s
  · refine .inl ⟨h1, h2.imp_right fun h => ?_⟩
    rcases h with ⟨j, h⟩ | h
    · fin_cases j
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  · refine .inr ⟨h1, h2.imp_right fun h => ?_⟩
    rcases h with ⟨j, h⟩ | h
    · fin_cases j
      · exact .inr (.inl h)
      · exact .inl h
    · exact .inr (.inr h)

theorem PF.sp {W : Fin 2 → SP} {s : Fin 2} {t : ℝ≥0} {x : ℝ} (h : PF F W s t x) : ∃ j, Sp F (W j).val t := by
  obtain ⟨h1, h2 | ⟨j, h2⟩ | h2⟩ := h
  · exact ⟨0, .inl h2⟩
  · exact ⟨j, .inr (.inl h2)⟩
  · refine ⟨s, .inr (.inr ?_)⟩
    rcases h1 with rfl | rfl
    · exact .inl h2
    · exact .inr h2

/-- What the last place `T` of a relation gives, for one numbering of the other terms. -/
def Last (F : Set ℝ≥0) (p : SP × SP) (q : ℝ≥0) (n : ℕ) (e : Fin n → ℤ) (c : ℝ) (a b a' b' : ℤ) : Prop :=
  ∀ (x : Fin n → ℝ) (τ : Fin n → ℝ≥0) (T : ℝ≥0), (∀ k, PAt F q p.1.val p.2.val (τ k) (x k)) → q < T → Sp F p.1.val T →
    ∑ k, (e k : ℝ) * x k + ((a : ℝ) * Function.leftLim p.1.val T + b * p.1.val T) + ((a' : ℝ) * Function.leftLim p.2.val T + b' * p.2.val T) = c →
      (a + b = 0 ∧ (J p.1.val T → a = 0 ∧ b = 0)) ∧ (a' + b' = 0 ∧ ¬ J p.2.val T)

theorem last_ae {μ : Measure SP} (hμ : IsC μ) (hF : F.Countable) (q : ℝ≥0) (n : ℕ) (e : Fin n → ℤ) (c : ℝ) (a b a' b' : ℤ) :
    ∀ᵐ p ∂μ.prod μ, Last F p q n e c a b a' b' := by
  have := hμ.prob
  have h1 : ∀ᵐ p ∂μ.prod μ, ((a : ℝ) ≠ 0 ∨ (b : ℝ) ≠ 0) → ∀ (x : Fin n → ℝ) (τ : Fin n → ℝ≥0) (T : ℝ≥0),
      (∀ k, PAt F q p.2.val p.1.val (τ k) (x k)) → q < T →
      ∑ k, (e k : ℝ) * x k + ((a : ℝ) * Function.leftLim p.1.val T + b * p.1.val T) = c → (a : ℝ) + b = 0 ∧ ¬ J p.1.val T := by
    by_cases h : (a : ℝ) ≠ 0 ∨ (b : ℝ) ≠ 0
    · filter_upwards [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae (one_after hμ hF q e c h)] with p hp _
      exact hp
    · exact .of_forall fun p h' => absurd h' h
  filter_upwards [other_after hμ hF q e c a b a' b', h1] with p h2 h3 x τ T h4 h5 h6 h7
  obtain ⟨h8, h9⟩ := h2 x τ T h4 h5 h6 h7
  refine ⟨?_, by exact_mod_cast h8, h9⟩
  by_cases h : (a : ℝ) ≠ 0 ∨ (b : ℝ) ≠ 0
  · rw [show Function.leftLim p.2.val T = p.2.val T from not_not.1 h9, ← add_mul, h8, zero_mul, add_zero] at h7
    obtain ⟨h10, h11⟩ := h3 h x τ T (fun k => (h4 k).symm) h5 h7
    exact ⟨by exact_mod_cast h10, fun h => absurd h h11⟩
  · push Not at h
    have ha : a = 0 := by exact_mod_cast h.1
    have hb : b = 0 := by exact_mod_cast h.2
    exact ⟨by rw [ha, hb]; rfl, fun _ => ⟨ha, hb⟩⟩

/-- **The last place of a relation is trivial**, for finite sets of terms and all integer coefficients at once. -/
theorem rel_last {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) (hF : F.Countable) (c : ℝ) (z : Fin 2 → ℝ) :
    ∀ᵐ w ∂P, ∀ (S : Finset (Fin 2 × ℝ)) (e : Fin 2 × ℝ → ℤ) (X : Fin 2 × ℝ → ℝ) (τ : Fin 2 × ℝ → ℝ≥0) (m a b : Fin 2 → ℤ) (i : ℕ) (T : ℝ≥0),
      (∀ p ∈ S, τ p < TopologicalSpace.denseSeq ℝ≥0 i ∧ PF F (two w) p.1 (τ p) (X p)) → TopologicalSpace.denseSeq ℝ≥0 i < T →
      (∃ s, Sp F (two w s).val T) →
      ∑ p ∈ S, (e p : ℝ) * X p + ∑ s, ((a s : ℝ) * Function.leftLim (two w s).val T + b s * (two w s).val T) = c + ∑ s, (m s : ℝ) * z s →
      ∀ s, a s + b s = 0 ∧ (J (two w s).val T → a s = 0 ∧ b s = 0) := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  have h1 : ∀ᵐ p ∂μ.prod μ, ∀ (i n : ℕ) (e : Fin n → ℤ) (m : Fin 2 → ℤ) (a b a' b' : ℤ),
      Last F p (TopologicalSpace.denseSeq ℝ≥0 i) n e (c + ∑ s, (m s : ℝ) * z s) a b a' b' := by
    simp only [ae_all_iff]
    exact fun i n e m a b a' b' => last_ae hμ hF _ n e _ a b a' b'
  have h2 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h1
  filter_upwards [hpair.quasiMeasurePreserving.ae h1, hpair.quasiMeasurePreserving.ae h2] with w h3 h4 S e X τ m a b i T h5 h6 h7 h8
  let g : Fin S.card → Fin 2 × ℝ := fun k => (S.equivFin.symm k).1
  have hg : ∀ k, g k ∈ S := fun k => (S.equivFin.symm k).2
  have hs : ∑ k, ((e (g k) : ℤ) : ℝ) * X (g k) = ∑ p ∈ S, (e p : ℝ) * X p := by
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp S.equivFin.symm fun p : S => (e p.1 : ℝ) * X p.1
  have h9 : ∀ k, PAt F (TopologicalSpace.denseSeq ℝ≥0 i) (leftPath w).val (rightPath w).val (τ (g k)) (X (g k)) :=
    fun k => (h5 _ (hg k)).2.pat (h5 _ (hg k)).1
  rw [Fin.sum_univ_two] at h8
  change _ + (((a 0 : ℝ) * Function.leftLim (leftPath w).val T + b 0 * (leftPath w).val T) +
    ((a 1 : ℝ) * Function.leftLim (rightPath w).val T + b 1 * (rightPath w).val T)) = _ at h8
  obtain ⟨s, h7⟩ := h7
  have h10 : (a 0 + b 0 = 0 ∧ (J (leftPath w).val T → a 0 = 0 ∧ b 0 = 0)) ∧ (a 1 + b 1 = 0 ∧ (J (rightPath w).val T → a 1 = 0 ∧ b 1 = 0)) := by
    fin_cases s
    · obtain ⟨q1, q2⟩ := h3 i S.card (fun k => e (g k)) m (a 0) (b 0) (a 1) (b 1) (fun k => X (g k)) (fun k => τ (g k)) T h9 h6 h7
        (by rw [← h8, ← hs]; ring)
      exact ⟨q1, q2.1, fun h => absurd h q2.2⟩
    · obtain ⟨q1, q2⟩ := h4 i S.card (fun k => e (g k)) m (a 1) (b 1) (a 0) (b 0) (fun k => X (g k)) (fun k => τ (g k)) T
        (fun k => (h9 k).symm) h6 h7 (by rw [← h8, ← hs]; simp only [Prod.swap]; ring)
      exact ⟨⟨q2.1, fun h => absurd h q2.2⟩, q1⟩
  intro s
  fin_cases s
  · exact h10.1
  · exact h10.2

/-- **Deterministic end**: a relation between special values with nonzero coefficients has no place after time 0. -/
theorem no_place {W : Fin 2 → SP} {c : ℝ} {z : Fin 2 → ℝ}
    (H : ∀ (S : Finset (Fin 2 × ℝ)) (e : Fin 2 × ℝ → ℤ) (X : Fin 2 × ℝ → ℝ) (τ : Fin 2 × ℝ → ℝ≥0) (m a b : Fin 2 → ℤ) (i : ℕ) (T : ℝ≥0),
      (∀ p ∈ S, τ p < TopologicalSpace.denseSeq ℝ≥0 i ∧ PF F W p.1 (τ p) (X p)) → TopologicalSpace.denseSeq ℝ≥0 i < T →
      (∃ s, Sp F (W s).val T) →
      ∑ p ∈ S, (e p : ℝ) * X p + ∑ s, ((a s : ℝ) * Function.leftLim (W s).val T + b s * (W s).val T) = c + ∑ s, (m s : ℝ) * z s →
      ∀ s, a s + b s = 0 ∧ (J (W s).val T → a s = 0 ∧ b s = 0))
    {S : Finset (Fin 2 × ℝ)} {e : Fin 2 × ℝ → ℤ} {X : Fin 2 × ℝ → ℝ} {τ : Fin 2 × ℝ → ℝ≥0} {m : Fin 2 → ℤ}
    (hX : ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → X p = X p' → p = p') (he : ∀ p ∈ S, e p ≠ 0) (hp : ∀ p ∈ S, PF F W p.1 (τ p) (X p))
    (hr : ∑ p ∈ S, (e p : ℝ) * X p = c + ∑ s, (m s : ℝ) * z s) : ∀ p ∈ S, τ p = 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨p₀, hp₀, h0⟩ := hn
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image τ ⟨p₀, hp₀⟩
  set T := τ p₁ with hT
  have hT0 : 0 < T := (pos_iff_ne_zero.2 h0).trans_le (hmax p₀ hp₀)
  let S₁ := S.filter fun p => τ p < T
  let S₂ := S.filter fun p => ¬ τ p < T
  have hS₂ : ∀ p ∈ S₂, p ∈ S ∧ τ p = T := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨h1, le_antisymm (hmax p h1) (not_lt.1 h2)⟩
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 ((Finset.sup_lt_iff (s := S₁) (f := τ) (a := T) hT0).2 fun p hp => (Finset.mem_filter.1 hp).2))
  let A : Fin 2 → Finset (Fin 2 × ℝ) := fun s => S₂.filter fun p => p.1 = s ∧ X p ≠ (W s).val T
  let B : Fin 2 → Finset (Fin 2 × ℝ) := fun s => S₂.filter fun p => p.1 = s ∧ X p = (W s).val T
  have hA : ∀ s, ∀ p ∈ A s, X p = Function.leftLim (W s).val T := fun s p hpA => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hpA
    obtain ⟨h4, h5⟩ := hS₂ p h1
    have h6 := (hp p h4).1
    rw [h5, h2] at h6
    exact h6.elim (fun h => absurd h.symm h3) Eq.symm
  have hsplit : ∑ p ∈ S₂, (e p : ℝ) * X p =
      ∑ s, (((∑ p ∈ A s, e p : ℤ) : ℝ) * Function.leftLim (W s).val T + ((∑ p ∈ B s, e p : ℤ) : ℝ) * (W s).val T) := by
    rw [← Finset.sum_fiberwise S₂ (fun p => p.1)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter_not_add_sum_filter _ fun p => X p = (W s).val T]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    exact congrArg₂ _ (Finset.sum_congr (Finset.filter_filter _ _ _) fun p hpA => by rw [hA s p hpA]) (Finset.sum_congr (Finset.filter_filter _ _ _) fun p hpB => by rw [(Finset.mem_filter.1 hpB).2.2])
  have key := H S₁ e X τ m (fun s => ∑ p ∈ A s, e p) (fun s => ∑ p ∈ B s, e p) i T
    (fun p hpS => ⟨(Finset.le_sup (f := τ) hpS).trans_lt hi.1, hp p (Finset.mem_filter.1 hpS).1⟩) hi.2 (hp p₁ hp₁).sp
    (by rw [← hr, ← Finset.sum_filter_add_sum_filter_not S (fun p => τ p < T), ← hsplit])
  obtain ⟨k1, k2⟩ := key p₁.1
  have h₁ : p₁ ∈ S₂ := Finset.mem_filter.2 ⟨hp₁, lt_irrefl _⟩
  have inj : ∀ p ∈ S₂, p.1 = p₁.1 → X p = X p₁ → p = p₁ := fun p h h1 h2 => hX p (hS₂ p h).1 p₁ hp₁ h1 h2
  by_cases hv : X p₁ = (W p₁.1).val T
  · have hB : B p₁.1 = {p₁} := by
      ext p
      rw [Finset.mem_singleton, Finset.mem_filter]
      exact ⟨fun h => inj p h.1 h.2.1 (h.2.2.trans hv.symm), fun h => by rw [h]; exact ⟨h₁, rfl, hv⟩⟩
    simp only [hB, Finset.sum_singleton] at k1 k2
    by_cases hj : J (W p₁.1).val T
    · exact he p₁ hp₁ (k2 hj).2
    · have hA' : A p₁.1 = ∅ := Finset.eq_empty_of_forall_notMem fun p hpA =>
        (Finset.mem_filter.1 hpA).2.2 ((hA _ p hpA).trans (not_not.1 hj))
      rw [hA', Finset.sum_empty, zero_add] at k1
      exact he p₁ hp₁ k1
  · have h2 : p₁ ∈ A p₁.1 := Finset.mem_filter.2 ⟨h₁, rfl, hv⟩
    have h3 := hA _ _ h2
    have hA' : A p₁.1 = {p₁} := by
      ext p
      rw [Finset.mem_singleton]
      exact ⟨fun h => inj p (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2.1 ((hA _ p h).trans h3.symm), fun h => by rw [h]; exact h2⟩
    have hj : J (W p₁.1).val T := fun h => hv (h3.trans h)
    have := (k2 hj).1
    simp only [hA', Finset.sum_singleton] at this
    exact he p₁ hp₁ this

end CriticalFK.P1676
#print axioms CriticalFK.P1676.rel_last
#print axioms CriticalFK.P1676.no_place
