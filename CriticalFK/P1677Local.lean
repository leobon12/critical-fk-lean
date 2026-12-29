import CriticalFK.P1645Equal

/-! P1677: cuts and infima before a time `K` depend only on the path before `K`; the arithmetic of a relation in which all classes cancel except
the two starting values. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1677
open S08 P1153 P1645

/-- Two paths agree before `K`. -/
def Agree (K : ℝ≥0) (w w' : S12.SidePath) : Prop := ∀ r < K, w' r = w r

theorem Agree.symm {K : ℝ≥0} {w w' : S12.SidePath} (h : Agree K w w') : Agree K w' w := fun r hr => (h r hr).symm

theorem cadlag_side (w : S12.SidePath) (s : F14.Side) : IsCadlag (sideVal w s) :=
  w.cadlag.continuous_comp (g := fun u : EuclideanSpace ℝ (Fin 2) => u (ix s)) (by fun_prop)

theorem cadlag_tot (w : S12.SidePath) : IsCadlag (tot w) :=
  w.cadlag.continuous_comp (g := fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) (by fun_prop)

variable {K : ℝ≥0} {w w' : S12.SidePath}

theorem Agree.val (h : Agree K w w') (s : F14.Side) {r : ℝ≥0} (hr : r < K) : sideVal w' s r = sideVal w s r := by
  unfold sideVal; rw [h r hr]

theorem Agree.left (h : Agree K w w') (s : F14.Side) {r : ℝ≥0} (hr : r < K) :
    Function.leftLim (sideVal w' s) r = Function.leftLim (sideVal w s) r := by
  have := P143.Sh.left (q := K) (c := 0) (f := sideVal w s) (f' := sideVal w' s) (fun r hr => by rw [h.val s hr, zero_add]) (cadlag_side w s) hr
  rw [this, zero_add]

theorem Agree.jump (h : Agree K w w') {r : ℝ≥0} (hr : r < K) : G w' r = G w r := by
  have e : ∀ r < K, tot w' r = tot w r := fun r hr => by unfold tot; rw [h r hr]
  have := P143.Sh.left (q := K) (c := 0) (f := tot w) (f' := tot w') (fun r hr => by rw [e r hr, zero_add]) (cadlag_tot w) hr
  unfold G
  rw [this, zero_add, e r hr]

theorem Agree.rank (h : Agree K w w') {κ : ℚ} {f : Bool} {r : ℕ} {τ : ℝ≥0} (hτ : τ < K) (hr : IsRank w κ f r τ) : IsRank w' κ f r τ := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨h1, by rwa [h.jump hτ], by rwa [h.jump hτ], ?_⟩
  rw [← h4]
  congr 1
  ext σ
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hσ => ?_
  rw [h.jump (hσ.trans hτ)]

/-- There is only one jump of rank `r`. -/
theorem rank_unique {κ : ℚ} {f : Bool} {r : ℕ} {τ τ' : ℝ≥0} (h : IsRank w κ f r τ) (h' : IsRank w κ f r τ') : τ = τ' := by
  have key : ∀ {τ τ' : ℝ≥0}, IsRank w κ f r τ → IsRank w κ f r τ' → ¬ τ < τ' := by
    intro τ τ' h h' hlt
    have hκ : (0 : ℝ) < κ := by exact_mod_cast h.1
    have hfin : {σ | σ < τ' ∧ (κ : ℝ) < |G w σ| ∧ decide (0 < G w σ) = f}.Finite :=
      (finite_big w τ' hκ).subset fun σ hσ => ⟨le_of_lt hσ.1, le_of_lt hσ.2.1⟩
    have := ncard_lt_ncard (s := {σ | σ < τ ∧ (κ : ℝ) < |G w σ| ∧ decide (0 < G w σ) = f})
      (t := {σ | σ < τ' ∧ (κ : ℝ) < |G w σ| ∧ decide (0 < G w σ) = f})
      ⟨fun σ hσ => ⟨hσ.1.trans hlt, hσ.2⟩, fun hs => lt_irrefl τ (hs ⟨hlt, h.2.1, h.2.2.1⟩).1⟩ hfin
    rw [h.2.2.2, h'.2.2.2] at this
    exact lt_irrefl _ this
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

theorem rankTime_eq {κ : ℚ} {f : Bool} {r : ℕ} {τ : ℝ≥0} (h : IsRank w κ f r τ) : rankTime w κ f r = τ := by
  have h0 : ∃ τ, IsRank w κ f r τ := ⟨τ, h⟩
  unfold rankTime
  rw [dite_eq_left h0]
  exact rank_unique h0.choose_spec h

theorem rankTime_spec {κ : ℚ} {f : Bool} {r : ℕ} (h : ∃ τ, IsRank w κ f r τ) : IsRank w κ f r (rankTime w κ f r) := by
  obtain ⟨τ, h⟩ := h
  rw [rankTime_eq h]; exact h

/-- A good cut before `K` is the same good cut of the other path. -/
theorem Agree.cut (h : Agree K w w') {σ : Spec} (hσ : RawSpec w σ) (hK : (cutOf w σ).1 < K) : RawSpec w' σ ∧ cutOf w' σ = cutOf w σ := by
  rcases σ with t | ⟨κ, f, r, b⟩
  · exact ⟨trivial, rfl⟩
  · have h1 := h.rank hK (rankTime_spec hσ.2)
    refine ⟨⟨hσ.1, _, h1⟩, ?_⟩
    change (rankTime w' κ f r, b) = (rankTime w κ f r, b)
    rw [rankTime_eq h1]; rfl

theorem Agree.low (h : Agree K w w') (s : F14.Side) {c c' : Cut} (hc : c'.1 < K) : lowLim w' s c c' = lowLim w s c c' := by
  unfold lowLim
  congr 1
  unfold lowSet
  ext x
  refine or_congr (exists_congr fun r => and_congr_right fun _ => and_congr_right fun h2 => and_congr_right fun _ => ?_)
    (and_congr_right fun _ => and_congr_right fun h2 => ?_)
  · rw [h.val s (h2.trans_lt hc)]
  · rw [h.left s (h2.trans_lt hc)]

theorem raw_of_good {σ : Spec} (h : GoodSpec w σ) : RawSpec w σ := by
  rcases σ with t | ⟨κ, f, r, b⟩
  · trivial
  · exact h

/-! The arithmetic. -/

variable {N : ℕ}

/-- The sum of the coefficients of the value `x` on the side `s`. -/
def coef (S : Fin N → F14.Side) (e : Fin N → ℤ) (y : Fin N → ℝ) (s : F14.Side) (x : ℝ) : ℤ := ∑ k with S k = s ∧ y k = x, e k

/-- All classes cancel except the values 0 and the starting values. -/
def Cancels (S : Fin N → F14.Side) (e : Fin N → ℤ) (y : Fin N → ℝ) (a : F14.Side → ℝ) : Prop :=
  ∀ k, y k ≠ 0 → y k ≠ a (S k) → coef S e y (S k) (y k) = 0

theorem Cancels.all {S : Fin N → F14.Side} {e : Fin N → ℤ} {y : Fin N → ℝ} {a : F14.Side → ℝ} (h : Cancels S e y a)
    (s : F14.Side) (x : ℝ) (h0 : x ≠ 0) (h1 : x ≠ a s) : coef S e y s x = 0 := by
  by_cases hk : ∃ k, S k = s ∧ y k = x
  · obtain ⟨k, rfl, rfl⟩ := hk
    exact h k h0 h1
  · unfold coef
    rw [Finset.filter_false_of_mem fun k _ hh => hk ⟨k, hh⟩, Finset.sum_empty]

theorem side_sum {S : Fin N → F14.Side} {e : Fin N → ℤ} {y : Fin N → ℝ} {a : F14.Side → ℝ} (h : Cancels S e y a) (s : F14.Side) :
    ∑ k with S k = s, (e k : ℝ) * y k = coef S e y s (a s) * a s := by
  have h1 : ∀ x, ∑ k ∈ (Finset.univ.filter fun k => S k = s) with y k = x, (e k : ℝ) * y k = coef S e y s x * x := by
    intro x
    unfold coef
    rw [Finset.filter_filter, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2.2]
  rw [← Finset.sum_fiberwise_of_maps_to (t := insert (a s) (Finset.univ.image y)) (g := y)
    (fun k _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k)))]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  refine Finset.sum_eq_single (a s) (fun x _ hx => ?_) fun hn => absurd (Finset.mem_insert_self _ _) hn
  by_cases h0 : x = 0
  · rw [h0, mul_zero]
  · rw [h.all s x h0 hx, Int.cast_zero, zero_mul]

theorem whole_sum {S : Fin N → F14.Side} {e : Fin N → ℤ} {y : Fin N → ℝ} {a : F14.Side → ℝ} (h : Cancels S e y a) :
    ∑ k, (e k : ℝ) * y k = coef S e y .left (a .left) * a .left + coef S e y .right (a .right) * a .right := by
  rw [← side_sum h .left, ← side_sum h .right, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun k => S k = .left]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
  cases S k <;> simp

/-- What is wanted of the values `y` and the starting values `a`. -/
def Fit (S : Fin N → F14.Side) (e : Fin N → ℤ) (c l : ℝ) (y : Fin N → ℝ) (a : F14.Side → ℝ) : Prop :=
  a .left + a .right = l ∧ (∑ k, (e k : ℝ) * y k = c → Cancels S e y a ∧ coef S e y .left (a .left) = coef S e y .right (a .right))

theorem Fit.result {S : Fin N → F14.Side} {e : Fin N → ℤ} {c l : ℝ} {y : Fin N → ℝ} {a : F14.Side → ℝ} (h : Fit S e c l y a)
    (hc : ∑ k, (e k : ℝ) * y k = c) :
    ∃ d : ℤ, c = d * l ∧ ∀ (s : F14.Side) (x : ℝ), x ≠ 0 → coef S e y s x = if x = a s then d else 0 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h2, h3⟩ := h2 hc
  refine ⟨coef S e y .left (a .left), ?_, fun s x hx => ?_⟩
  · rw [← hc, whole_sum h2, ← h3, ← h1]; ring
  · split_ifs with hs
    · subst hs
      cases s
      · rfl
      · exact h3.symm
    · exact h2.all s x hx hs

/-- The splits at which the two starting values can have different coefficients. -/
def Special (c l : ℝ) : Set ℝ := range fun q : ℤ × ℤ => (c / l - q.2) / (q.1 - q.2)

theorem fit_of {S : Fin N → F14.Side} {e : Fin N → ℤ} {c l u : ℝ} (hl : 0 < l) {y : Fin N → ℝ} {a : F14.Side → ℝ} (ha : a .left = l * u)
    (ha' : a .right = l * (1 - u)) (hu : u ∉ Special c l) (h : ∑ k, (e k : ℝ) * y k = c → Cancels S e y a) : Fit S e c l y a := by
  refine ⟨by rw [ha, ha']; ring, fun hc => ⟨h hc, ?_⟩⟩
  by_contra hne
  have h1 := whole_sum (h hc)
  rw [hc] at h1
  generalize coef S e y .left (a .left) = p at h1 hne
  generalize coef S e y .right (a .right) = q at h1 hne
  refine hu ⟨(p, q), ?_⟩
  have h2 : (p : ℝ) - q ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  rw [ha, ha'] at h1
  change (c / l - q) / (p - q) = u
  rw [div_eq_iff h2, h1]
  field_simp
  ring

end CriticalFK.P1677
