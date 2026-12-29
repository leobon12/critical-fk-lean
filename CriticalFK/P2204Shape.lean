import CriticalFK.P2204Runs

/-! P2204, part 2: **shape of the branches between two interfaces**, from five facts about lists: finitely many tame runs, no holes in the source, last labels are far apart, a branch has no holes, and shifts which differ
by a bounded amount are equal. Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2204
open I01 P965 P1645 P1647 P2181

/-- Same labels along (α,ω), with the shift w j (`P2025.Arc`). -/
def Arc (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (σ : Bool) (w : ℕ → ℤ) (α ω : ℝ) : Prop :=
  0 ≤ α ∧ α < ω ∧ ∀ α' β', α < α' → α' ≤ β' → β' < ω → ∀ᶠ j in atTop,
    (∀ n : ℕ, α' * P j ≤ n → (n : ℝ) ≤ β' * P j →
      (∃ a ∈ F j, a.2 = n) ∧ ∀ a ∈ F j, a.2 = n → ∃ b ∈ G j, b.1 = a.1 ∧ (b.2 : ℤ) - sg σ * n = w j) ∧
    ∀ b ∈ G j, ∀ n : ℕ, α' * P j ≤ n → (n : ℝ) ≤ β' * P j → (b.2 : ℤ) - sg σ * n = w j → ∃ a ∈ F j, a.2 = n ∧ b.1 = a.1

/-- The integer of the branch number k. -/
def num (F G : ℕ → List (ℕ × ℕ)) (σ : Bool) (k j : ℕ) : ℤ := ((transportValues (F j) (G j) σ)[k]?).getD 0

/-- What the lists satisfy. -/
structure Pack (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (σ : Bool) : Prop where
  scale : Tendsto P atTop atTop
  runs : ∃ K : (ℕ → ℤ) → Prop, Cls K ∧ (∀ y, K y → Tame P y) ∧ Arcs3 K (sg σ) fun j => Meet (F j) (G j)
  sorted : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2
  one : ∀ᶠ j in atTop, One (G j)
  full : Full P F
  /-- Two last labels are far apart. -/
  near : ∀ M : ℕ, ∀ᶠ j in atTop, ∀ d b d' b', Last (F j) (G j) σ d b → Last (F j) (G j) σ d' b' → d < d' → d + M < d'
  /-- No holes. -/
  solid : ∀ᶠ j in atTop, ∀ d b d' b', Hit (F j) (G j) d b → Hit (F j) (G j) d' b' → val σ d b = val σ d' b' → ∀ v e, (v, e) ∈ F j → d ≤ e → e ≤ d' →
    ∃ a, Hit (F j) (G j) e a ∧ val σ e a = val σ d b
  /-- The consumer is a jump, or it is sorted and shifts are far apart. -/
  far : (∀ᶠ j in atTop, ∀ a ∈ G j, a.2 = 0) ∨ (∀ᶠ j in atTop, (G j).Pairwise fun a b => a.2 < b.2) ∧
    ∀ M : ℕ, ∀ᶠ j in atTop, ∀ d b d' b', Hit (F j) (G j) d b → Hit (F j) (G j) d' b' → |val σ d b - val σ d' b'| ≤ M → val σ d b = val σ d' b'

variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)} {σ : Bool}

/-- An arc has at least two labels, so the consumer is no jump. -/
theorem Arc.moves (hP : Tendsto P atTop atTop) {w : ℕ → ℤ} {α ω : ℝ} (h : Arc P F G σ w α ω) (h0 : ∀ᶠ j in atTop, ∀ a ∈ G j, a.2 = 0) : False := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : 0 < (ω - α) / 3 := by linarith
  obtain ⟨j, a1, a2, a3⟩ := ((h3 (α + (ω - α) / 3) (α + 2 * ((ω - α) / 3)) (by linarith) (by linarith) (by linarith)).and
    (h0.and ((hP.const_mul_atTop h4).eventually_ge_atTop 2))).exists
  have a1 := a1.1
  set x := (α + (ω - α) / 3) * P j with hx
  have b0 : 0 ≤ x := by
    have : 0 < P j := by by_contra h; nlinarith
    positivity
  have b1 := Nat.le_ceil x
  have b2 := Nat.ceil_lt_add_one b0
  have b3 : x + 2 ≤ (α + 2 * ((ω - α) / 3)) * P j := by rw [hx]; linarith
  obtain ⟨⟨a, c1, c2⟩, c3⟩ := a1 ⌈x⌉₊ b1 (by linarith)
  obtain ⟨⟨a', d1, d2⟩, d3⟩ := a1 (⌈x⌉₊ + 1) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨b, e1, -, e2⟩ := c3 a c1 c2
  obtain ⟨b', f1, -, f2⟩ := d3 a' d1 d2
  rw [a2 b e1] at e2
  rw [a2 b' f1] at f2
  rcases sg_cases σ with h | h <;> rw [h] at e2 f2 <;> push_cast at e2 f2 <;> omega

/-- The branches as sequences: a branch number k has a first and a last position in the class. -/
structure Row (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (σ : Bool) (K : (ℕ → ℤ) → Prop) (n : ℕ) (y z : Fin n → ℕ → ℕ) : Prop where
  len : ∀ᶠ j in atTop, (transportValues (F j) (G j) σ).length = n
  top : ∀ k, K fun j => y k j
  low : ∀ k, K fun j => z k j
  num : ∀ k : Fin n, K (num F G σ k)
  last : ∀ᶠ j in atTop, ∀ k : Fin n, ∃ b, Last (F j) (G j) σ (y k j) b ∧ val σ (y k j) b = P2204.num F G σ k j
  first : ∀ᶠ j in atTop, ∀ k : Fin n, ∃ b, Hit (F j) (G j) (z k j) b ∧ val σ (z k j) b = P2204.num F G σ k j
  mem : ∀ᶠ j in atTop, ∀ d b, Hit (F j) (G j) d b → ∃ k : Fin n, val σ d b = P2204.num F G σ k j
  hull : ∀ᶠ j in atTop, ∀ d b, Hit (F j) (G j) d b → ∀ k : Fin n, val σ d b = P2204.num F G σ k j → z k j ≤ d ∧ d ≤ y k j
  order : ∀ᶠ j in atTop, ∀ k k' : Fin n, k < k' → y k j < y k' j
  inj : ∀ᶠ j in atTop, ∀ k k' : Fin n, P2204.num F G σ k j = P2204.num F G σ k' j → k = k'

theorem Pack.row (H : Pack P F G σ) : ∃ K : (ℕ → ℤ) → Prop, Cls K ∧ (∀ y, K y → Tame P y) ∧ ∃ n y z, Row P F G σ K n y z := by
  obtain ⟨K, C, ht, h⟩ := H.runs
  obtain ⟨N, lo, hi, c, l, r, o, R, hK⟩ := listed H.scale C ht H.sorted H.one h
  obtain ⟨g, hg⟩ := R.list
  choose y z h1 h2 h3 using fun k : Fin g.length => ends R C hK g[k]
  have e : ∀ᶠ j in atTop, ∀ k : Fin g.length, num F G σ k j = c g[k] j := by
    filter_upwards [hg] with j hj k
    simp [num, hj]
  have h3 := eventually_all.2 h3
  have nd : ∀ᶠ j in atTop, ∀ k k' : Fin g.length, num F G σ k j = num F G σ k' j → k = k' := by
    filter_upwards [hg] with j hj k k' h
    have h0 : (transportValues (F j) (G j) σ).Nodup := List.nodup_dedup _
    have e0 : (transportValues (F j) (G j) σ).length = g.length := by rw [hj, List.length_map]
    have h1 : ∀ k : Fin g.length, num F G σ k j = (transportValues (F j) (G j) σ)[k.1]'(by rw [e0]; exact k.2) := fun k => by
      rw [num, List.getElem?_eq_getElem (by rw [e0]; exact k.2)]; rfl
    rw [h1, h1] at h
    exact Fin.ext ((h0.getElem_inj_iff).1 h)
  refine ⟨K, C, ht, g.length, y, z, ?_, h1, h2, fun k => C.congr (hK g[k]).2.2 (e.mono fun j hj => (hj k).symm), ?_, ?_, ?_, ?_, ?_, nd⟩
  · filter_upwards [hg] with j hj; rw [hj, List.length_map]
  · filter_upwards [e, h3] with j a1 a2 k; rw [a1]; exact (a2 k).2.2.1
  · filter_upwards [e, h3] with j a1 a2 k; rw [a1]; exact (a2 k).2.2.2.1
  · filter_upwards [e, hg] with j a1 a2 d b hd
    have : val σ d b ∈ transportValues (F j) (G j) σ := mem_values.2 ⟨d, b, hd, rfl⟩
    rw [a2] at this
    obtain ⟨i, hi, h4⟩ := List.mem_map.1 this
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact ⟨⟨k, hk⟩, by rw [a1]; exact h4.symm⟩
  · filter_upwards [e, h3] with j a1 a2 d b hd k hk; exact (a2 k).2.2.2.2 d b hd (hk.trans (a1 k))
  · filter_upwards [e, h3, hg, H.sorted, H.one] with j a1 a2 a3 a4 a5 k k' hk
    have a6 := values_order a4 a5 σ
    rw [a3, List.pairwise_iff_getElem] at a6
    obtain ⟨d', b', c1, c2, c3⟩ := a6 k k' (by simp) (by simp) hk
    obtain ⟨b, c4, c5⟩ := (a2 k).2.2.1
    have c6 := c3 _ _ c4.1 (by rw [c5]; simp)
    exact c6.trans_le ((a2 k').2.2.2.2 d' b' c1 (by rw [← c2]; simp)).2


theorem Row.last_eq {K : (ℕ → ℤ) → Prop} {n : ℕ} {y z : Fin n → ℕ → ℕ} (R : Row P F G σ K n y z) (k : Fin n) : ∀ᶠ j in atTop, lastOf (F j) (G j) σ (P2204.num F G σ k j) = y k j := by
  filter_upwards [R.last] with j h
  obtain ⟨b, h1, h2⟩ := h k
  rw [← h2]; exact lastOf_eq h1

/-- **Shape of the branches.** -/
theorem Pack.shape (H : Pack P F G σ) : ∃ n, (∀ᶠ j in atTop, (transportValues (F j) (G j) σ).length = n) ∧
    (∀ k < n, ∃ ω, Tendsto (fun j => (lastOf (F j) (G j) σ (num F G σ k j) : ℝ) / P j) atTop (𝓝 ω)) ∧
    (∀ k k', k < k' → k' < n → ∀ ω ω', Tendsto (fun j => (lastOf (F j) (G j) σ (num F G σ k j) : ℝ) / P j) atTop (𝓝 ω) →
      Tendsto (fun j => (lastOf (F j) (G j) σ (num F G σ k' j) : ℝ) / P j) atTop (𝓝 ω') → ω < ω') ∧
    (∀ w α ω, Arc P F G σ w α ω → ∃ k < n, (∀ᶠ j in atTop, num F G σ k j = w j) ∧
      ∃ ω', ω ≤ ω' ∧ Tendsto (fun j => (lastOf (F j) (G j) σ (num F G σ k j) : ℝ) / P j) atTop (𝓝 ω') ∧ Arc P F G σ w α ω') ∧
    ∀ k k' α ω α' ω' v, k < n → k' < n → Arc P F G σ (num F G σ k) α ω → Arc P F G σ (num F G σ k') α' ω' →
      Tendsto (fun j => (num F G σ k j : ℝ) / P j) atTop (𝓝 v) → Tendsto (fun j => (num F G σ k' j : ℝ) / P j) atTop (𝓝 v) → k = k' := by
  obtain ⟨K, C, ht, n, y, z, R⟩ := H.row
  have hP := H.scale
  have lim : ∀ k : Fin n, ∃ ω, Tendsto (fun j => (lastOf (F j) (G j) σ (num F G σ k j) : ℝ) / P j) atTop (𝓝 ω) ∧ Tendsto (fun j => (y k j : ℝ) / P j) atTop (𝓝 ω) := fun k => by
    obtain ⟨ω, h⟩ := (ht _ (R.top k)).limit hP
    have h : Tendsto (fun j => (y k j : ℝ) / P j) atTop (𝓝 ω) := by simpa using h
    exact ⟨ω, h.congr' ((R.last_eq k).mono fun j hj => by simp only [hj]), h⟩
  have lim' : ∀ (k : Fin n) ω, Tendsto (fun j => (lastOf (F j) (G j) σ (num F G σ k j) : ℝ) / P j) atTop (𝓝 ω) → Tendsto (fun j => (y k j : ℝ) / P j) atTop (𝓝 ω) := fun k ω h => by
    obtain ⟨ω', h1, h2⟩ := lim k
    rwa [tendsto_nhds_unique h h1]
  -- equal limits: a bounded difference
  have bd : ∀ {u u' : ℕ → ℤ} {v : ℝ}, K u → K u' → Tendsto (fun j => (u j : ℝ) / P j) atTop (𝓝 v) → Tendsto (fun j => (u' j : ℝ) / P j) atTop (𝓝 v) → ∃ M : ℕ, ∀ᶠ j in atTop, |u j - u' j| ≤ M := by
    intro u u' v k1 k2 h1 h2
    obtain ⟨d, hd⟩ := (ht _ (C.sub k1 k2)).fixed (by simpa [sub_div] using h1.sub h2)
    exact ⟨d.natAbs, hd.mono fun j hj => by have hj : u j - u' j = d := hj; rw [hj]; simp⟩
  refine ⟨n, R.len, fun k hk => (lim ⟨k, hk⟩).imp fun ω h => h.1, ?_, ?_, ?_⟩
  · intro k k' hkk hk' ω ω' h h'
    have h1 := lim' ⟨k, hkk.trans hk'⟩ ω h
    have h2 := lim' ⟨k', hk'⟩ ω' h'
    have h3 : ω ≤ ω' := le_of_tendsto_of_tendsto h1 h2 (by
      filter_upwards [R.order, hP.eventually_gt_atTop 0] with j a1 a2
      exact div_le_div_of_nonneg_right (by exact_mod_cast (a1 ⟨k, hkk.trans hk'⟩ ⟨k', hk'⟩ hkk).le) a2.le)
    refine lt_of_le_of_ne h3 fun e => ?_
    subst e
    obtain ⟨M, hM⟩ := bd (R.top ⟨k, hkk.trans hk'⟩) (R.top ⟨k', hk'⟩) (v := ω) (by simpa using h1) (by simpa using h2)
    obtain ⟨j, a1, a2, a3, a4⟩ := (hM.and (R.order.and (R.last.and (H.near M)))).exists
    have a2 := a2 ⟨k, hkk.trans hk'⟩ ⟨k', hk'⟩ hkk
    obtain ⟨b, b1, -⟩ := a3 ⟨k, hkk.trans hk'⟩
    obtain ⟨b', b2, -⟩ := a3 ⟨k', hk'⟩
    have := a4 _ _ _ _ b1 b2 a2
    rw [abs_le] at a1
    omega
  · intro w α ω hA
    obtain ⟨h0, h1, h2⟩ := id hA
    have hG : ∀ᶠ j in atTop, (G j).Pairwise fun a b => a.2 < b.2 := by
      rcases H.far with h | h
      · exact (hA.moves hP h).elim
      · exact h.1
    have hp := hP.eventually_gt_atTop 0
    -- one position with the shift w
    have mid : ∀ θ, α < θ → θ < ω → Tendsto (fun j => ((⌈θ * P j⌉₊ : ℕ) : ℝ) / P j) atTop (𝓝 θ) ∧ ∀ᶠ j in atTop, ∃ b, Hit (F j) (G j) ⌈θ * P j⌉₊ b ∧ val σ ⌈θ * P j⌉₊ b = w j := by
      intro θ k1 k2
      have k3 : 0 < θ := h0.trans_lt k1
      refine ⟨?_, ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => θ) (h := fun j => θ + 1 / P j) tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)) ?_ ?_
        · filter_upwards [hp] with j hj; rw [le_div_iff₀ hj]; exact Nat.le_ceil _
        · filter_upwards [hp] with j hj
          rw [div_le_iff₀ hj, add_mul, one_div, inv_mul_cancel₀ hj.ne']
          exact (Nat.ceil_lt_add_one (mul_nonneg k3.le hj.le)).le
      · filter_upwards [hp, h2 θ ((θ + ω) / 2) k1 (by linarith) (by linarith), (hP.const_mul_atTop (show 0 < (ω - θ) / 2 by linarith)).eventually_ge_atTop 1] with j a1 a2 a3
        obtain ⟨⟨a, b1, b2⟩, b3⟩ := a2.1 ⌈θ * P j⌉₊ (Nat.le_ceil _) (by linarith [Nat.ceil_lt_add_one (mul_nonneg k3.le a1.le)])
        obtain ⟨b, b4, b5, b6⟩ := b3 a b1 b2
        exact ⟨b.2, ⟨a.1, by rw [← b2]; exact b1, by rw [← b5]; exact b4⟩, b6⟩
    choose lam hl' hl using lim
    have low : ∀ k : Fin n, ∃ μ, Tendsto (fun j => (z k j : ℝ) / P j) atTop (𝓝 μ) := fun k => by simpa using (ht _ (R.low k)).limit hP
    choose mu hm using low
    -- a branch which has the shift w again and again goes beyond the arc
    have wide : ∀ k : Fin n, (∃ᶠ j in atTop, num F G σ k j = w j) → mu k ≤ α ∧ ω ≤ lam k := by
      intro k hk
      have : ∀ θ, α < θ → θ < ω → mu k ≤ θ ∧ θ ≤ lam k := fun θ k1 k2 => by
        obtain ⟨m1, m2⟩ := mid θ k1 k2
        have : ∃ᶠ j in atTop, z k j ≤ ⌈θ * P j⌉₊ ∧ ⌈θ * P j⌉₊ ≤ y k j := (hk.and_eventually (m2.and R.hull)).mono fun j ⟨a1, ⟨b, a2, a3⟩, a4⟩ => a4 _ b a2 k (a3.trans a1.symm)
        exact ⟨le_often (hm k) m1 ((this.and_eventually hp).mono fun j ⟨a, b⟩ => div_le_div_of_nonneg_right (by exact_mod_cast a.1) b.le),
          le_often m1 (hl k) ((this.and_eventually hp).mono fun j ⟨a, b⟩ => div_le_div_of_nonneg_right (by exact_mod_cast a.2) b.le)⟩
      constructor
      · refine le_of_forall_gt_imp_ge_of_dense fun θ k1 => ?_
        rcases lt_or_ge θ ω with k2 | k2
        · exact (this θ k1 k2).1
        · exact (this ((α + ω) / 2) (by linarith) (by linarith)).1.trans (by linarith)
      · refine le_of_forall_lt_imp_le_of_dense fun θ k1 => ?_
        rcases lt_or_ge α θ with k2 | k2
        · exact (this θ k2 k1).2
        · exact le_trans (by linarith) (this ((α + ω) / 2) (by linarith) (by linarith)).2
    -- between its first and its last label a branch has all labels
    have inner : ∀ k : Fin n, ∀ᶠ j in atTop, ∀ v e, (v, e) ∈ F j → z k j ≤ e → e ≤ y k j → ∃ a, Hit (F j) (G j) e a ∧ val σ e a = num F G σ k j := by
      intro k
      filter_upwards [R.last, R.first, H.solid] with j a1 a2 a3 v e h3 h4 h5
      obtain ⟨b, b1, b2⟩ := a1 k
      obtain ⟨b', b3, b4⟩ := a2 k
      obtain ⟨a, c1, c2⟩ := a3 _ _ _ _ b3 b1.1 (b4.trans b2.symm) v e h3 h4 h5
      exact ⟨a, c1, c2.trans b4⟩
    have below : ∀ (k : Fin n) θ, mu k < θ → ∀ᶠ j in atTop, (z k j : ℝ) < θ * P j := fun k θ h => by
      filter_upwards [(hm k).eventually_lt_const h, hp] with j a1 a2; exact (div_lt_iff₀ a2).1 a1
    have above : ∀ (k : Fin n) θ, θ < lam k → ∀ᶠ j in atTop, θ * P j < (y k j : ℝ) := fun k θ h => by
      filter_upwards [(hl k).eventually_const_lt h, hp] with j a1 a2; exact (lt_div_iff₀ a2).1 a1
    obtain ⟨m1, m2⟩ := mid ((α + ω) / 2) (by linarith) (by linarith)
    have uniq : ∀ k k' : Fin n, (∃ᶠ j in atTop, num F G σ k j = w j) → (∃ᶠ j in atTop, num F G σ k' j = w j) → k = k' := by
      intro k k' hk hk'
      obtain ⟨c1, c2⟩ := wide k hk
      obtain ⟨c3, c4⟩ := wide k' hk'
      have mm : ∀ k : Fin n, mu k ≤ α → ω ≤ lam k → ∀ᶠ j in atTop, z k j ≤ ⌈(α + ω) / 2 * P j⌉₊ ∧ ⌈(α + ω) / 2 * P j⌉₊ ≤ y k j := fun k d1 d2 => by
        filter_upwards [below k ((α + ω) / 2) (by linarith), above k ((α + ω) / 2) (by linarith)] with j a1 a2
        exact ⟨by exact_mod_cast a1.le.trans (Nat.le_ceil _), Nat.ceil_le.2 a2.le⟩
      obtain ⟨j, ⟨b, ⟨v, a1, -⟩, -⟩, a2, a3, a4, a5, a6, a7, a8⟩ := (m2.and ((mm k c1 c2).and ((mm k' c3 c4).and ((inner k).and ((inner k').and (R.inj.and (H.sorted.and H.one))))))).exists
      obtain ⟨b1, d1, d2⟩ := a4 v _ a1 a2.1 a2.2
      obtain ⟨b2, d3, d4⟩ := a5 v _ a1 a3.1 a3.2
      exact a6 k k' (by rw [← d2, ← d4]; exact hit_val a7 a8 d1 d3)
    have some' : ∀ᶠ j in atTop, ∃ k : Fin n, num F G σ k j = w j := by
      filter_upwards [m2, R.mem] with j ⟨b, a1, a2⟩ a3
      obtain ⟨k, hk⟩ := a3 _ _ a1
      exact ⟨k, hk.symm.trans a2⟩
    obtain ⟨k, hk⟩ := often_exists some'.frequently
    have hk' : ∀ᶠ j in atTop, num F G σ k j = w j := by
      have : ∀ᶠ j in atTop, ∀ k' : Fin n, k' ≠ k → num F G σ k' j ≠ w j := eventually_all.2 fun k' => by
        by_cases h : k' = k
        · exact .of_forall fun j h' => absurd h h'
        · exact (not_frequently.1 fun h' => h (uniq _ _ h' hk)).mono fun j hj _ => hj
      filter_upwards [some', this] with j ⟨k', a1⟩ a2
      by_contra h
      exact a2 k' (fun e => h (e ▸ a1)) a1
    obtain ⟨c1, c2⟩ := wide k hk
    refine ⟨k, k.2, hk', lam k, c2, hl' k, h0, h1.trans_le c2, fun α' β' b1 b2 b3 => ?_⟩
    have b0 : 0 < α' := h0.trans_lt b1
    filter_upwards [hp, below k α' (c1.trans_lt b1), above k β' b3, inner k, hk', H.sorted, H.one, hG, H.full.2, R.last, (hP.const_mul_atTop b0).eventually_gt_atTop 0] with j a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have use : ∀ m : ℕ, α' * P j ≤ m → (m : ℝ) ≤ β' * P j → ∃ v b, (v, m) ∈ F j ∧ (v, b) ∈ G j ∧ val σ m b = w j := by
      intro m d1 d2
      have e1 : z k j ≤ m := by exact_mod_cast a2.le.trans d1
      have e2 : m < y k j := by exact_mod_cast d2.trans_lt a3
      obtain ⟨b, ⟨⟨u, e3, -⟩, -⟩, -⟩ := a10 k
      have e4 := a9.2 _ _ e3
      obtain ⟨v, hv⟩ := a9.1 m (by exact_mod_cast a11.trans_le d1) (e2.trans_le e4)
      obtain ⟨b, ⟨v', f1, f2⟩, f3⟩ := a4 v m hv e1 e2.le
      exact ⟨v', b, f1, f2, f3.trans a5⟩
    refine ⟨fun m d1 d2 => ?_, fun b hb m d1 d2 hv => ?_⟩
    · obtain ⟨v, b, f1, f2, f3⟩ := use m d1 d2
      refine ⟨⟨_, f1, rfl⟩, fun a ha he => ⟨_, f2, ?_, f3⟩⟩
      have f4 : (v, m) = a := same_place a6 f1 ha he.symm
      rw [← f4]
    · obtain ⟨v, b', f1, f2, f3⟩ := use m d1 d2
      have f4 : b.2 = (v, b').2 := by unfold P2181.val at f3; dsimp only; omega
      have f5 := same_place a8 hb f2 f4
      exact ⟨_, f1, rfl, by rw [f5]⟩
  · intro k k' α ω α' ω' v hk hk' hA hA' h1 h2
    rcases H.far with h0 | ⟨-, h0⟩
    · exact (hA.moves hP h0).elim
    obtain ⟨M, hM⟩ := bd (R.num ⟨k, hk⟩) (R.num ⟨k', hk'⟩) h1 h2
    obtain ⟨j, a1, a2, a3, a4⟩ := (hM.and (R.inj.and (R.last.and (h0 M)))).exists
    obtain ⟨b, b1, b2⟩ := a3 ⟨k, hk⟩
    obtain ⟨b', b3, b4⟩ := a3 ⟨k', hk'⟩
    have := a4 _ _ _ _ b1.1 b3.1 (by rw [b2, b4]; exact a1)
    rw [b2, b4] at this
    exact congrArg Fin.val (a2 _ _ this)

end CriticalFK.P2204
