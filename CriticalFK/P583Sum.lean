import CriticalFK.P403Enumeration

/-! P583: the sum over all forced choices (pp.200, 209). A choice is the finite set of its
pairs (group, position); disjointness is dropped, and a small factor `l` for every group
replaces the concavity of the logarithm. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P583

variable {m H : ℕ}

def used (F : Fin m → Option (Fin H)) : Finset (Fin H) := Finset.univ.filter fun k => ∃ e, F e = some k
def grp (F : Fin m → Option (Fin H)) (k : Fin H) : Finset (Fin m) :=
  Finset.univ.filter fun e => F e = some k
def pairs (F : Fin m → Option (Fin H)) : Finset (Finset (Fin m) × Fin H) :=
  (used F).image fun k => (grp F k, k)

theorem mem_pairs {F : Fin m → Option (Fin H)} {e : Fin m} {k : Fin H} :
    F e = some k ↔ ∃ p ∈ pairs F, e ∈ p.1 ∧ p.2 = k := by
  constructor
  · intro h
    exact ⟨(grp F k, k), Finset.mem_image.2 ⟨k, by simpa [used] using ⟨e, h⟩, rfl⟩,
      by simpa [grp] using h, rfl⟩
  · rintro ⟨p, hp, he, rfl⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hp
    simpa [grp] using he

theorem pairs_injective : Function.Injective (pairs (m := m) (H := H)) := by
  intro F G h
  funext e
  apply Option.ext
  intro k
  rw [mem_pairs, mem_pairs, h]

theorem used_card (F : Fin m → Option (Fin H)) : (used F).card ≤ m := by
  have h : (used F).image some ⊆ (Finset.univ : Finset (Fin m)).image F := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e, he⟩ := (Finset.mem_filter.1 hk).2
    exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, he⟩
  calc _ = ((used F).image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ _ := Finset.card_le_card h
    _ ≤ _ := Finset.card_image_le
    _ = m := by simp

theorem forced_sum (W : Finset (Fin m) → Fin H → ℝ) (hW : ∀ G k, 0 ≤ W G k) {l : ℝ}
    (h0 : 0 < l) (h1 : l ≤ 1) :
    ∑ F : Fin m → Option (Fin H), ∏ k ∈ used F, W (grp F k) k ≤
      Real.exp (m * Real.log (1/l) +
        l * ∑ G ∈ Finset.univ.filter (fun G : Finset (Fin m) => G.Nonempty), ∑ k, W G k) := by
  set NE := Finset.univ.filter (fun G : Finset (Fin m) => G.Nonempty)
  have hl : (1:ℝ) ≤ 1/l := by rw [le_div_iff₀ h0]; linarith
  have a1 : ∀ F : Fin m → Option (Fin H), ∏ k ∈ used F, W (grp F k) k ≤
      (1/l)^m * ∏ p ∈ pairs F, (l * W p.1 p.2) := by
    intro F
    have e1 : ∏ p ∈ pairs F, (l * W p.1 p.2) = ∏ k ∈ used F, (l * W (grp F k) k) :=
      Finset.prod_image fun k _ k' _ h => (Prod.mk.inj h).2
    rw [e1, Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc]
    have hp : 0 ≤ ∏ k ∈ used F, W (grp F k) k := Finset.prod_nonneg fun _ _ => hW _ _
    refine le_mul_of_one_le_left hp ?_
    calc (1:ℝ) = (1/l)^(used F).card * l^(used F).card := by
          rw [← mul_pow, one_div, inv_mul_cancel₀ h0.ne', one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (used_card F)) (by positivity)
  have a2 : ∑ F : Fin m → Option (Fin H), ∏ p ∈ pairs F, (l * W p.1 p.2) ≤
      ∑ S ∈ (NE ×ˢ (Finset.univ : Finset (Fin H))).powerset, ∏ p ∈ S, (l * W p.1 p.2) := by
    rw [← Finset.sum_image (f := fun S => ∏ p ∈ S, (l * W p.1 p.2))
      (fun F _ G _ h => pairs_injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ =>
      Finset.prod_nonneg fun p _ => mul_nonneg h0.le (hW _ _)
    intro S hS
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.1 hS
    rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨e, he⟩ := (Finset.mem_filter.1 hk).2
    simp only [Finset.mem_product, Finset.mem_univ, and_true, NE, Finset.mem_filter, true_and]
    exact ⟨e, by simpa [grp] using he⟩
  rw [← Finset.prod_one_add] at a2
  have a3 : ∏ p ∈ NE ×ˢ (Finset.univ : Finset (Fin H)), (1 + l * W p.1 p.2) ≤
      Real.exp (l * ∑ G ∈ NE, ∑ k, W G k) := by
    rw [← Finset.sum_product' NE Finset.univ W, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p _ => by linarith [mul_nonneg h0.le (hW p.1 p.2)])
      fun p _ => by linarith [Real.add_one_le_exp (l * W p.1 p.2)]
  calc _ ≤ ∑ F : Fin m → Option (Fin H), (1/l)^m * ∏ p ∈ pairs F, (l * W p.1 p.2) :=
        Finset.sum_le_sum fun F _ => a1 F
    _ = (1/l)^m * ∑ F : Fin m → Option (Fin H), ∏ p ∈ pairs F, (l * W p.1 p.2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1/l)^m * Real.exp (l * ∑ G ∈ NE, ∑ k, W G k) :=
        mul_le_mul_of_nonneg_left (a2.trans a3) (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- The sum over the groups: each is paid at its finest label. -/
theorem group_sum {D K φ : ℕ} {c g : ℝ} (hc : 0 < c) (hg : 0 < g) (hK : 0 < K)
    (hq : Real.exp (-(c * g * K)) ≤ (1 / 2) ^ (2 * D + 1)) (depth : Fin m → ℕ)
    (hφ : ∀ e, depth e % K = φ)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D)
    (T : Finset (Fin m) → ℝ) (A : Fin m → ℝ) (hA : ∀ e, 0 ≤ A e)
    (hT : ∀ G, ∀ e ∈ G, depth e = G.sup depth →
      T G ≤ Real.exp (-c * g * S21.groupSpan depth G) * A e) :
    ∑ G ∈ Finset.univ.filter (fun G : Finset (Fin m) => G.Nonempty), T G ≤
      2^(D+1) * ∑ e, A e := by
  have b1 : ∀ G ∈ Finset.univ.filter (fun G : Finset (Fin m) => G.Nonempty), T G ≤
      ∑ e, if e ∈ G then Real.exp (-c * g * S21.groupSpan depth G) * A e else 0 := by
    intro G hG
    obtain ⟨e, he, h⟩ := Finset.exists_mem_eq_sup G (Finset.mem_filter.1 hG).2 depth
    refine (hT G e he h.symm).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun e => if e ∈ G then
      Real.exp (-c * g * S21.groupSpan depth G) * A e else 0) (fun x _ => ?_) (Finset.mem_univ e))
    · simp [he]
    · split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hA x)
      · exact le_rfl
  refine (Finset.sum_le_sum b1).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ Finset.univ) fun G _ _ => Finset.sum_nonneg fun e _ => ?_).trans ?_)
  · split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (hA e)
    · exact le_rfl
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (P403.groups_weight hc hg hK hq depth hφ hD e) (hA e)

/-- Geometric convolution over the labels. -/
theorem convolution {D J : ℕ} (depth : Fin m → ℕ)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j) :
    ∑ e, ∑ l ∈ Finset.range (J+1), (if depth e < l+1 then ρ^(l+1-depth e) * M l else 0) ≤
      D * (1-ρ)⁻¹ * ∑ l ∈ Finset.range (J+1), M l := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have e1 : ∑ e, (if depth e < l+1 then ρ^(l+1-depth e) * M l else 0) =
      (∑ e ∈ Finset.univ.filter (fun e => depth e < l+1), ρ^(l+1-depth e)) * M l := by
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (hM l)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (l+1)) (g := depth)
    (fun e he => Finset.mem_range.2 (Finset.mem_filter.1 he).2)]
  calc _ ≤ ∑ j ∈ Finset.range (l+1), (D:ℝ) * ρ^(l+1-j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => ρ^(l+1-j))
          (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hD j)
    _ = D * ∑ j ∈ Finset.range (l+1), ρ^(j+1) := by
        rw [← Finset.mul_sum, ← Finset.sum_range_reflect]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        congr 1; omega
    _ ≤ D * (1-ρ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← tsum_geometric_of_lt_one h0 h1]
        refine le_trans (Finset.sum_le_sum fun j _ => ?_)
          ((summable_geometric_of_lt_one h0 h1).sum_le_tsum (Finset.range (l+1))
            fun _ _ => by positivity)
        exact pow_le_pow_of_le_one h0 h1.le (by omega)

end CriticalFK.P583
