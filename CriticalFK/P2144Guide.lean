import CriticalFK.P2144Facts

/-! P2144: the guide of an entry, from its facts: finitely many conditions on the tolerance, then rational approximations of the labels. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2144
open I01 P1153 P2046

theorem number_down (f : ℕ → Unit ⊕ ℝ) (k : ℕ) : ∀ i, k + 1 ≤ ((List.range i).filter fun l => onRim (f l)).length →
    ∃ i', onRim (f i') = true ∧ ((List.range i').filter fun l => onRim (f l)).length = k := by
  intro i
  induction i with
  | zero => intro h; simp at h
  | succ i ih =>
    intro h
    by_cases h1 : k + 1 ≤ ((List.range i).filter fun l => onRim (f l)).length
    · exact ih h1
    · rw [List.range_succ, List.filter_append, List.length_append] at h
      by_cases h2 : onRim (f i) = true
      · refine ⟨i, h2, ?_⟩
        simp only [List.filter_cons, h2, ite_true, List.filter_nil, List.length_singleton] at h
        omega
      · simp only [List.filter_cons, h2, Bool.false_eq_true, ite_false, List.filter_nil, List.length_nil] at h
        omega

/-- Smaller numbers are used too. -/
theorem trans_down {f : ℕ → Unit ⊕ ℝ} {k : ℕ} (h : ∃ i, transmitted f k = some i) : ∀ k' ≤ k, ∃ i, transmitted f k' = some i := by
  intro k' hk
  rcases hk.lt_or_eq with hk | rfl
  · obtain ⟨i, hi⟩ := h
    have hi := (P599.transmitted_eq_some f k i).1 hi
    obtain ⟨i', h1, h2⟩ := number_down f k' i (by rw [hi.2]; exact hk)
    exact ⟨i', (P599.transmitted_eq_some f k' i').2 ⟨h1, h2⟩⟩
  · exact h

theorem covers {f : ℕ → Unit ⊕ ℝ} {i : ℕ} (h : onRim (f i) = true) : ∃ k, transmitted f k = some i :=
  ⟨_, (P599.transmitted_eq_some f _ i).2 ⟨h, rfl⟩⟩

theorem on_rim {f : ℕ → Unit ⊕ ℝ} {k i : ℕ} (h : transmitted f k = some i) : ∃ x, f i = .inr x ∧ x < 1 := by
  have h1 := ((P599.transmitted_eq_some f k i).1 h).1
  cases hf : f i with
  | inl u => rw [hf] at h1; cases h1
  | inr x => rw [hf] at h1; exact ⟨x, rfl, by simpa [onRim] using h1⟩

section
variable {e : EntryMode} {T : S12.PrimaryInput}

theorem source_normal (a : S12.Address) : nodeSource (normalTree e T a) = nodeSource (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem old_normal (a : S12.Address) : Old (normalTree e T) a ↔ Old T a := by
  unfold Old; simp only [source_normal]

theorem path_normal (a : S12.Address) : pathOf (normalTree e T a) = pathOf (T a) ∧ lifeOf (normalTree e T a) = lifeOf (T a) := by
  unfold normalTree
  cases T a with
  | inl u => exact ⟨rfl, rfl⟩
  | inr v => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

theorem mode_labels (h : e.1 = false) (k : ℕ) : (normalMode e).2.2.1 k = relabel (transmitted e.2.2.1) e.2.2.1 k := by
  unfold normalMode; rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

theorem relabel_some {α : Type} {s : ℕ → Option ℕ} {f : ℕ → Unit ⊕ α} {k n : ℕ} (h : s k = some n) : relabel s f k = f n := by
  unfold relabel; rw [h]; rfl

theorem tree_labels (h : e.1 = false) {a : S12.Address} (ho : Old T a) {v} (hv : T a = .inr v) {k n : ℕ} (hk : transmitted e.2.2.1 k = some n) :
    labelsOf (normalTree e T a) k = labs v n := by
  unfold normalTree
  rw [hv]
  dsimp only
  rw [ite_eq_left ⟨h, ho⟩]
  exact relabel_some hk

/-- **A guide.** -/
theorem guide_of (h : Table) (w : S12.Address → ℕ → Bool) (hS : Shown h (normalMode e, normalTree e T, w))
    (hF : e.1 = false → T [] ≠ .inl () → Facts e T) : ∃ g, Guided h g (normalMode e, normalTree e T, w) := by
  have node : ∀ r ∈ h, ∃ v, T r.1 = .inr v := fun r hr => by
    have h1 := hS.nodes r hr
    cases hT : T r.1 with
    | inl u =>
      have h2 : normalTree e T r.1 = .inl u := by unfold normalTree; rw [hT]
      dsimp only at h1
      rw [h2] at h1
      exact absurd h1 (lt_irrefl _)
    | inr v => exact ⟨v, rfl⟩
  have hm : (normalMode e).1 = e.1 := P1783.mode_normal e
  cases he : e.1 with
  | true =>
    have hv : (normalMode e).1 = false → False := fun h' => by rw [hm, he] at h'; cases h'
    exact ⟨((true, (normalMode e).2.1), [], 1), by dsimp only; rw [hm, he]; rfl, one_pos, fun h' => (hv h').elim, fun h' => (hv h').elim,
      fun h' => (hv h').elim, fun h' => (hv h').elim, fun h' => (hv h').elim⟩
  | false =>
  have F := hF he (fun h0 => by
    obtain ⟨w', Bs, hr⟩ := hS.root
    obtain ⟨v, hv⟩ := node _ hr
    rw [h0] at hv; cases hv)
  set s := transmitted e.2.2.1 with hs
  have lab : ∀ {k n}, s k = some n → (normalMode e).2.2.1 k = e.2.2.1 n := fun h1 => by rw [mode_labels he]; exact relabel_some h1
  have inv : ∀ {k x}, (normalMode e).2.2.1 k = .inr x → ∃ n, s k = some n ∧ e.2.2.1 n = .inr x := fun h1 => by
    rw [mode_labels he] at h1; exact P1786.relabel_eq.1 h1
  -- a list which shows a label at every old caller
  obtain ⟨M, m0, m1⟩ : ∃ M : ℕ, (∃ n, s M = some n) ∧ ∀ r ∈ h, Old T r.1 → ∀ v, T r.1 = .inr v → ∃ k ≤ M, ∃ n, s k = some n ∧ onRim (labs v n) = true := by
    have one : ∀ r ∈ h, ∃ k, (∃ n, s k = some n) ∧ (Old T r.1 → ∀ v, T r.1 = .inr v → ∃ n, s k = some n ∧ onRim (labs v n) = true) := fun r hr => by
      obtain ⟨v, hv⟩ := node r hr
      obtain ⟨i, -, x, -, hx, -, hx1, -⟩ := F.two
      by_cases ho : Old T r.1
      · obtain ⟨n, h1, h2⟩ := F.seen _ v hv ho
        obtain ⟨k, hk⟩ := covers h2
        exact ⟨k, ⟨n, hk⟩, fun _ v' hv' => ⟨n, hk, by cases hv.symm.trans hv'; exact h1⟩⟩
      · obtain ⟨k, hk⟩ := covers (f := e.2.2.1) (i := i) (by rw [hx]; simp [onRim, hx1])
        exact ⟨k, ⟨i, hk⟩, fun h' => absurd h' ho⟩
    choose! k k1 k2 using one
    obtain ⟨w', Bs, hr⟩ := hS.root
    obtain ⟨r₀, r1, r2⟩ := Set.exists_max_image {r | r ∈ h} k (List.finite_toSet h) ⟨_, hr⟩
    exact ⟨k r₀, k1 r₀ r1, fun r hr ho v hv => ⟨k r, r2 r hr, k2 r hr ho v hv⟩⟩
  have num : ∀ k, k ≤ M → ∃ n x, s k = some n ∧ e.2.2.1 n = .inr x ∧ 0 < x ∧ x < 1 := fun k hk => by
    obtain ⟨n, hn⟩ := trans_down m0 k hk
    obtain ⟨x, h1, h2⟩ := on_rim hn
    exact ⟨n, x, hn, h1, F.pos n x h1 h2, h2⟩
  choose! n x x1 x2 x3 x4 using num
  -- conditions on the tolerance
  have small : ∀ c : ℝ, 0 < c → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < c := fun c hc => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
  have c1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k ∈ Iic M, δ < x k ∧ δ < 1 - x k := (eventually_all_finite (finite_Iic M)).2 fun k hk =>
    (small _ (x3 k hk)).and (small _ (sub_pos.2 (x4 k hk)))
  have c2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ r ∈ {r | r ∈ h}, ∀ k ∈ Iic M, Old T r.1 → ∀ v, T r.1 = .inr v → ∀ l y, e.2.2.1 l = .inr y → y < 1 →
      |x k - y| ≤ 2 * δ → onRim (labs v (n k)) = onRim (labs v l) := (eventually_all_finite (List.finite_toSet h)).2 fun r hr =>
    (eventually_all_finite (finite_Iic M)).2 fun k hk => by
      obtain ⟨v, hv⟩ := node r hr
      by_cases ho : Old T r.1
      · obtain ⟨δ, h1, h2⟩ := F.near _ v hv ho (n k) (x k) (x2 k hk) (x4 k hk)
        filter_upwards [small (δ / 2) (by positivity)] with d hd _ v' hv' l y hl hy hd'
        cases hv.symm.trans hv'
        exact h2 l y hl hy (by linarith)
      · exact .of_forall fun d h' => absurd h' ho
  have c3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ r ∈ {r | r ∈ h}, ∀ r' ∈ {r | r ∈ h}, ∀ i, r'.1 = r.1 ++ [i] → ∃ q : ℝ≥0, Born (pathOf (T r.1)) (lifeOf (T r.1)) i q ∧
      ∀ t < q, ∀ o, 3 * δ * P1295.nodePerim (normalTree e T []) ≤ pathOf (T r.1) t o := (eventually_all_finite (List.finite_toSet h)).2 fun r hr =>
    (eventually_all_finite (List.finite_toSet h)).2 fun r' _ => by
      by_cases hi : ∃ i, r'.1 = r.1 ++ [i]
      · obtain ⟨i, hi⟩ := hi
        obtain ⟨v, hv⟩ := node r hr
        obtain ⟨q, h1, c, h2, h3⟩ := F.room _ v hv i
        have ht : Tendsto (fun δ : ℝ => 3 * δ * P1295.nodePerim (normalTree e T [])) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun δ : ℝ => 3 * δ * P1295.nodePerim (normalTree e T []) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [ht.eventually_lt_const h2] with δ hδ i' hi'
        obtain rfl : i = i' := by simpa using List.append_cancel_left (hi.symm.trans hi')
        rw [hv]
        exact ⟨q, h1, fun t ht o => hδ.le.trans (h3 t ht o)⟩
      · exact .of_forall fun d i h' => absurd ⟨i, h'⟩ hi
  obtain ⟨ε, hε, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (c1.and (c2.and c3))
  obtain ⟨δ, d1, d2⟩ := exists_rat_btwn (show (0 : ℝ) < ε from hε)
  obtain ⟨g1, g2, g3⟩ := hall ⟨d1, d2⟩
  have hδ : 0 < δ := by exact_mod_cast d1
  -- approximate labels
  have near : ∀ k, k ≤ M → ∃ y : ℚ, |x k - y| < δ ∧ ∃ l l' s' t', (normalMode e).2.2.1 l = .inr s' ∧ (normalMode e).2.2.1 l' = .inr t' ∧ s' < y ∧ y < t' := fun k hk => by
    obtain ⟨j, z, hj, hz, hne⟩ : ∃ j z, e.2.2.1 j = .inr z ∧ z < 1 ∧ z ≠ x k := by
      obtain ⟨i, j, z, z', h1, h2, h3, h4, h5⟩ := F.two
      by_cases h6 : z = x k
      · exact ⟨j, z', h2, h4, fun h7 => h5 (h6.trans h7.symm)⟩
      · exact ⟨i, z, h1, h3, h6⟩
    obtain ⟨l, hl⟩ := covers (f := e.2.2.1) (i := j) (by rw [hj]; simp [onRim, hz])
    have a1 := (lab (x1 k hk)).trans (x2 k hk)
    have a2 := (lab hl).trans hj
    rcases lt_or_gt_of_ne hne with h1 | h1
    · obtain ⟨y, y1, y2⟩ := exists_rat_btwn (max_lt h1 (show x k - δ < x k by linarith))
      exact ⟨y, by rw [abs_lt]; constructor <;> linarith [le_max_right z (x k - δ)], l, k, _, _, a2, a1, (le_max_left _ _).trans_lt y1, y2⟩
    · obtain ⟨y, y1, y2⟩ := exists_rat_btwn (lt_min h1 (show x k < x k + δ by linarith))
      exact ⟨y, by rw [abs_lt]; constructor <;> linarith [min_le_right z (x k + δ)], k, l, _, _, a1, a2, y1, y2.trans_le (min_le_left _ _)⟩
  choose! y y1 y2 using near
  have get : ∀ {j y'}, ((List.range (M + 1)).map y)[j]? = some y' → j ≤ M ∧ y' = y j := fun {j y'} h1 => by
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨j', h1, h2⟩ := h1
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
    rw [List.getElem_range] at h4
    subst h4
    rw [List.length_range] at h3
    exact ⟨Nat.lt_succ_iff.1 h3, h2.symm⟩
  refine ⟨((false, false, false), (List.range (M + 1)).map y, δ), by dsimp only; rw [hm, he]; rfl, hδ, fun _ j y' hj => ?_, fun _ j y' hj => ?_,
    fun _ r hr ho j hj l s' t' hs' ht' hd => ?_, fun _ r hr ho => ?_, fun _ r hr ho i ⟨w', Bs, hi⟩ => ?_⟩
  · obtain ⟨hk, rfl⟩ := get hj
    obtain ⟨b1, b2⟩ := g1 j hk
    exact ⟨x j, (lab (x1 j hk)).trans (x2 j hk), y1 j hk, b1, by dsimp only; linarith⟩
  · obtain ⟨hk, rfl⟩ := get hj
    exact y2 j hk
  · have hj : j ≤ M := by simpa [Nat.lt_succ_iff] using hj
    obtain ⟨v, hv⟩ := node r hr
    have ho := (old_normal _).1 ho
    obtain ⟨n', q1, q2⟩ := inv hs'
    obtain ⟨l', q3, q4⟩ := inv ht'
    cases (x1 j hj).symm.trans q1
    obtain rfl := Sum.inr.inj ((x2 j hj).symm.trans q2)
    obtain ⟨z, z1, z2⟩ := on_rim q3
    cases z1.symm.trans q4
    dsimp only
    rw [tree_labels he ho hv q1, tree_labels he ho hv q3]
    exact g2 r hr j hj ho v hv l' _ q4 z2 hd
  · obtain ⟨v, hv⟩ := node r hr
    have ho := (old_normal _).1 ho
    obtain ⟨k, k1, n', k2, k3⟩ := m1 r hr ho v hv
    refine ⟨k, by simpa [Nat.lt_succ_iff] using k1, ?_⟩
    dsimp only
    rw [tree_labels he ho hv k2]; exact k3
  · obtain ⟨p1, p2⟩ := path_normal (e := e) (T := T) r.1
    dsimp only
    rw [p1, p2]
    exact g3 r hr _ hi i rfl

end
end CriticalFK.P2144
#print axioms CriticalFK.P2144.guide_of
