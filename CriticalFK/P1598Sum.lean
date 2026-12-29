import CriticalFK.P562RawMass
import CriticalFK.P1335Kernel

/-! P1598: sums over trees of codes, over chains of steps, over rings cut into slices. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598

/-- Weights of coordinates which depend on earlier coordinates only. -/
theorem tree_sum {α : Type*} [Nonempty α] : ∀ (n : ℕ) (F : Fin n → (Fin n → α) → ℝ≥0∞) (B : Fin n → ℝ≥0∞),
    (∀ i o o', (∀ j ≤ i, o j = o' j) → F i o = F i o') →
    (∀ i o, ∑' v, F i (Function.update o i v) ≤ B i) → ∑' o, ∏ i, F i o ≤ ∏ i, B i := by
  intro n
  induction n with
  | zero => intro F B _ _; simp
  | succ n ih =>
    intro F B hd hs
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let e : α × (Fin n → α) ≃ (Fin (n+1) → α) := Fin.snocEquiv fun _ => α
    have he : ∀ v w, e (v,w) = Fin.snoc (α := fun _ => α) w v := fun v w => rfl
    rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    have h1 : ∀ (v : α) (w : Fin n → α) (i : Fin n),
        F i.castSucc (e (v,w)) = F i.castSucc (e (a₀,w)) := by
      intro v w i
      refine hd _ _ _ fun j hj => ?_
      have hj' : j.val < n := lt_of_le_of_lt (Fin.le_def.1 hj) i.isLt
      obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.castSucc := ⟨⟨j, hj'⟩, rfl⟩
      simp only [he, Fin.snoc_castSucc]
    have h2 : ∀ w : Fin n → α, ∑' v, ∏ i, F i (e (v,w)) ≤
        (∏ i : Fin n, F i.castSucc (e (a₀,w))) * B (Fin.last n) := by
      intro w
      simp only [Fin.prod_univ_castSucc, h1 _ w]
      rw [ENNReal.tsum_mul_left]
      gcongr
      refine le_trans (le_of_eq (tsum_congr fun v => ?_)) (hs (Fin.last n) (e (a₀,w)))
      congr 1
      rw [he, he, Fin.update_snoc_last]
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_right, Fin.prod_univ_castSucc]
    gcongr
    refine ih (fun i w => F i.castSucc (e (a₀,w))) (fun i => B i.castSucc) ?_ ?_
    · intro i o o' h
      refine hd _ _ _ fun j hj => ?_
      have hj' : j.val < n := lt_of_le_of_lt (Fin.le_def.1 hj) i.isLt
      obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.castSucc := ⟨⟨j, hj'⟩, rfl⟩
      simp only [he, Fin.snoc_castSucc]
      exact h j' hj
    · intro i o
      refine le_trans (le_of_eq (tsum_congr fun v => ?_)) (hs i.castSucc (e (a₀,o)))
      congr 1
      rw [he, he, Fin.snoc_update]

/-- The same with a rank in place of the order. -/
theorem rank_sum {α : Type*} [Nonempty α] {n : ℕ} (r : Fin n → ℕ) (F : Fin n → (Fin n → α) → ℝ≥0∞)
    (B : Fin n → ℝ≥0∞) (hd : ∀ i o o', o i = o' i → (∀ j, r j < r i → o j = o' j) → F i o = F i o')
    (hs : ∀ i o, ∑' v, F i (Function.update o i v) ≤ B i) : ∑' o, ∏ i, F i o ≤ ∏ i, B i := by
  let σ := Tuple.sort r
  have hm : Monotone (r ∘ σ) := Tuple.monotone_sort r
  have h := tree_sum (α := α) n (fun i o => F (σ i) (o ∘ σ.symm)) (fun i => B (σ i)) (by
    intro i o o' h
    refine hd _ _ _ (by simpa using h i le_rfl) fun j hj => ?_
    refine h _ ?_
    by_contra hij
    have := hm (le_of_not_ge hij)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega) (by
    intro i o
    refine le_trans (le_of_eq (tsum_congr fun v => ?_)) (hs (σ i) (o ∘ σ.symm))
    congr 1
    funext j
    simp only [Function.comp_apply, Function.update_apply]
    congr 1
    exact propext (Equiv.symm_apply_eq σ))
  rw [Equiv.prod_comp σ B] at h
  refine le_trans (le_of_eq ?_) h
  rw [← (Equiv.arrowCongr σ (Equiv.refl α)).tsum_eq]
  refine tsum_congr fun o => ?_
  rw [← Equiv.prod_comp σ]
  rfl

section chain
variable {A S : Type*} (nxt : S → A → S) (w : ℕ → S → A → ℝ≥0∞) (g : S → ℝ≥0∞)

/-- Weight of a chain of steps from the state s at time t, with a last weight. -/
def chainWeight : ℕ → S → List A → ℝ≥0∞
  | _, s, [] => g s
  | t, s, a :: l => w t s a * chainWeight (t+1) (nxt s a) l

theorem chain_sum {R : ℝ≥0∞} (hg : ∀ s, g s ≤ R) (b : ℕ → ℝ≥0∞) : ∀ n t, (∀ i < n, ∀ s, ∑' a, w (t+i) s a ≤ b (t+i)) →
    ∀ s, ∑' l : List A, (if l.length = n then chainWeight nxt w g t s l else 0) ≤
      (∏ i ∈ Finset.range n, b (t+i)) * R := by
  intro n
  induction n with
  | zero =>
    intro t _ s
    rw [tsum_eq_single []]
    · simpa [chainWeight] using hg s
    · intro l hl; simp [hl]
  | succ n ih =>
    intro t hb s
    have hinj : Function.Injective fun p : A × List A => p.1 :: p.2 := by
      rintro ⟨a,l⟩ ⟨a',l'⟩ h; cases h; rfl
    rw [← hinj.tsum_eq]
    · rw [ENNReal.tsum_prod']
      calc _ ≤ ∑' a, w t s a * ((∏ i ∈ Finset.range n, b (t+1+i)) * R) := by
            refine ENNReal.tsum_le_tsum fun a => ?_
            have := ih (t+1) (fun i hi s => by
              have := hb (i+1) (by omega) s
              rwa [show t + 1 + i = t + (i+1) by omega]) (nxt s a)
            refine le_trans (le_of_eq ?_) (mul_le_mul_right this (w t s a))
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun l => ?_
            simp only [List.length_cons, Nat.add_right_cancel_iff, chainWeight]
            split_ifs <;> simp
        _ ≤ _ := by
            rw [ENNReal.tsum_mul_right, Finset.prod_range_succ', mul_comm (∏ k ∈ _, _), mul_assoc]
            have := hb 0 (by omega) s
            simp only [Nat.add_zero] at this ⊢
            have e : ∀ i, t + 1 + i = t + (i + 1) := fun i => by omega
            simp only [e]
            refine (mul_le_mul_left this _).trans (le_of_eq ?_)
            simp only [mul_comm, mul_left_comm, mul_assoc]
    · intro l hl
      cases l with
      | nil => simp at hl
      | cons a l => exact ⟨(a,l), rfl⟩
end chain

/-! ## Rings cut into slices -/

theorem geom_prod (l : List ℕ) : (l.map S13.geometricRunMass).prod = (1/2 : ℝ≥0∞) ^ (l.length + l.sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, S13.geometricRunMass, S03.geometricMass, ← pow_add]
    congr 1
    simp only [List.length_cons, List.sum_cons]; omega

/-- Number of run vectors with given length and sum. -/
theorem count_runs (n : ℕ) : ∀ l, ∑' r : List ℕ, (if r.length = n+1 ∧ r.sum = l then (1:ℝ≥0∞) else 0) =
    ((n + l).choose n : ℕ) := by
  induction n with
  | zero =>
    intro l
    rw [tsum_eq_single [l]]
    · simp
    · intro r hr
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
      simp at h2; exact hr (by rw [h2])
  | succ n ih =>
    intro l
    have hinj : Function.Injective fun p : ℕ × List ℕ => p.1 :: p.2 := by
      rintro ⟨a,l⟩ ⟨a',l'⟩ h; cases h; rfl
    rw [← hinj.tsum_eq]
    · rw [ENNReal.tsum_prod']
      have h : ∀ a : ℕ, ∑' r : List ℕ, (if (a :: r).length = n+1+1 ∧ (a :: r).sum = l then (1:ℝ≥0∞) else 0) =
          if a ∈ Finset.range (l+1) then (((n + (l - a)).choose n : ℕ) : ℝ≥0∞) else 0 := by
        intro a
        by_cases ha : a ∈ Finset.range (l+1)
        · rw [ite_eq_left ha, ← ih]
          have := Finset.mem_range.1 ha
          refine tsum_congr fun r => ?_
          congr 1
          simp only [List.length_cons, List.sum_cons, eq_iff_iff]; omega
        · rw [ite_eq_right ha, ENNReal.tsum_eq_zero]
          intro r
          rw [ite_eq_right]
          rintro ⟨-, h⟩
          exact ha (Finset.mem_range.2 (by simp only [List.sum_cons] at h; omega))
      simp only [h]
      rw [tsum_eq_sum (s := Finset.range (l+1)) fun a ha => ite_eq_right ha,
        Finset.sum_congr rfl fun a ha => ite_eq_left ha, ← Nat.cast_sum]
      congr 1
      have e : ∑ a ∈ Finset.range (l+1), (n + (l - a)).choose n =
          ∑ a ∈ Finset.range (l+1), (n + a).choose n := by
        have := Finset.sum_range_reflect (fun j => (n + j).choose n) (l+1)
        simpa using this
      rw [e]
      have h2 := Nat.sum_Icc_choose (n + l) n
      rw [show n + 1 + l = n + l + 1 by omega, ← h2]
      refine Finset.sum_bij (fun a _ => n + a) (fun a ha => ?_) (fun a _ b _ h => by omega) (fun b hb => ?_) fun _ _ => rfl
      · have := Finset.mem_range.1 ha; exact Finset.mem_Icc.2 (by omega)
      · have := Finset.mem_Icc.1 hb
        exact ⟨b - n, Finset.mem_range.2 (by omega), by omega⟩
    · intro r hr
      cases r with
      | nil => simp at hr
      | cons a r => exact ⟨(a,r), rfl⟩

/-- A free slice with given number of inner bases. -/
theorem free_slice {n : ℕ} (hn : 0 < n) (l : ℕ) : ∑' r : List ℕ, (if r.length = n ∧ r.sum = l then
    (r.map S13.geometricRunMass).prod else 0) ≤ ENNReal.ofReal (1 / Real.sqrt n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  have h1 : ∀ r : List ℕ, (if r.length = k+1 ∧ r.sum = l then (r.map S13.geometricRunMass).prod else 0) =
      (1/2 : ℝ≥0∞) ^ (k + 1 + l) * (if r.length = k+1 ∧ r.sum = l then 1 else 0) := by
    intro r
    split_ifs with h
    · rw [geom_prod, h.1, h.2, mul_one]
    · rw [mul_zero]
  simp only [h1]
  rw [ENNReal.tsum_mul_left, count_runs]
  have h2 := P1335.kernel_le k l
  unfold S03.ringKernel at h2
  have h3 : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h3, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 1 / Real.sqrt ((k:ℝ) + l + 1) ≤ 1 / Real.sqrt ((k+1 : ℕ) : ℝ) := by
    have : 0 < Real.sqrt ((k+1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    refine one_div_le_one_div_of_le this (Real.sqrt_le_sqrt ?_)
    push_cast; linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  refine le_trans ?_ (h2.trans h4)
  rw [show k + 1 + l = (k + l) + 1 by ring, pow_succ]
  have : 0 ≤ (((k + l).choose k : ℕ) : ℝ) * (1/2)^(k+l) := by positivity
  nlinarith

theorem tsum_pi {ι A : Type*} [Fintype ι] (w : ι → A → ℝ≥0∞) :
    ∑' f : ι → A, ∏ i, w i (f i) = ∏ i, ∑' a, w i a := by
  let e := Fintype.equivFin ι
  have h := P309.tsum_fin_prod (Fintype.card ι) (fun i a => w (e.symm i) a)
  rw [Equiv.prod_comp e.symm (fun i => ∑' a, w i a)] at h
  rw [← h, ← (Equiv.arrowCongr e (Equiv.refl A)).tsum_eq]
  refine tsum_congr fun f => ?_
  rw [← Equiv.prod_comp e.symm]
  rfl

theorem tsum_le_of_inj {α β : Type*} (s : Set α) (F : α → ℝ≥0∞) (G : β → ℝ≥0∞) (φ : α → β)
    (hφ : InjOn φ s) (h : ∀ a ∈ s, F a ≤ G (φ a)) : ∑' a : s, F a ≤ ∑' b, G b :=
  (ENNReal.tsum_le_tsum fun a : s => h a a.2).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun a : s => φ a) (injOn_iff_injective.1 hφ) G)

theorem list_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (l : List ℕ) :
    (l.map f).prod = ∏ n ∈ Finset.range l.length, f (l.getD n 0) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.length_cons, Finset.prod_range_succ']; simp [mul_comm]

/-- The slice of a list. -/
def cut (r : List ℕ) (a b : ℕ) : List ℕ := (r.drop a).take (b - a)

theorem cut_length {r : List ℕ} {a b : ℕ} (h : b ≤ r.length) : (cut r a b).length = b - a := by
  simp only [cut, List.length_take, List.length_drop]; omega

theorem cut_getD {r : List ℕ} {a b n : ℕ} (h : a ≤ n) (hn : n < b) : (cut r a b).getD (n - a) 0 = r.getD n 0 := by
  simp only [cut, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' h]

theorem cut_prod {M : Type*} [CommMonoid M] (f : ℕ → M) {r : List ℕ} {a b : ℕ} (h : b ≤ r.length) (hab : a ≤ b) :
    ((cut r a b).map f).prod = ∏ n ∈ Finset.Ico a b, f (r.getD n 0) := by
  rw [list_prod, cut_length h, Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  have := cut_getD (r := r) (a := a) (b := b) (n := a + k) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at this
  rw [this]

/-- **A ring which is cut into slices**: the slices are independent. -/
theorem ring_sum {ι : Type*} [Fintype ι] (L : ℕ) (lo hi : ι → ℕ) (hab : ∀ i, lo i ≤ hi i) (hle : ∀ i, hi i ≤ L)
    (hsep : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) (hcov : ∀ n < L, ∃ i, lo i ≤ n ∧ n < hi i)
    (Q : ι → Set (List ℕ)) :
    ∑' r : List ℕ, (if r.length = L ∧ ∀ i, cut r (lo i) (hi i) ∈ Q i then (r.map S13.geometricRunMass).prod else 0) ≤
      ∏ i, ∑' l : List ℕ, (Q i).indicator (fun l => (l.map S13.geometricRunMass).prod) l := by
  rw [← tsum_pi]
  set T : Set (List ℕ) := {r | r.length = L ∧ ∀ i, cut r (lo i) (hi i) ∈ Q i} with hT
  have e : ∀ r : List ℕ, (if r.length = L ∧ ∀ i, cut r (lo i) (hi i) ∈ Q i then (r.map S13.geometricRunMass).prod else 0) =
      T.indicator (fun r => (r.map S13.geometricRunMass).prod) r := fun r => by
    simp only [Set.indicator, hT, mem_ofPred_eq]
  simp only [e]
  rw [← tsum_subtype]
  refine tsum_le_of_inj T (fun r => (r.map S13.geometricRunMass).prod) (fun f => ∏ i, (Q i).indicator (fun r => (r.map S13.geometricRunMass).prod) (f i)) (fun r i => cut r (lo i) (hi i)) ?_ ?_
  · rintro r ⟨h1, -⟩ r' ⟨h2, -⟩ h
    refine List.ext_getElem (h1.trans h2.symm) fun n hn hn' => ?_
    obtain ⟨i, hi1, hi2⟩ := hcov n (h1 ▸ hn)
    have h3 := congrArg (fun l => l.getD (n - lo i) 0) (congrFun h i)
    simp only [cut_getD hi1 hi2] at h3
    simpa [List.getD_eq_getElem?_getD, hn, hn'] using h3
  · rintro r ⟨h1, h2⟩
    refine le_of_eq ?_
    have h3 : Finset.range L = Finset.univ.biUnion fun i => Finset.Ico (lo i) (hi i) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨hcov n, fun ⟨i, _, h⟩ => h.trans_le (hle i)⟩
    rw [list_prod, h1, h3, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (h2 i), cut_prod _ (h1 ▸ hle i) (hab i)]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn hn'
      simp only [Finset.mem_Ico] at hn hn'
      have := hsep i j hij
      omega

end CriticalFK.P1598
