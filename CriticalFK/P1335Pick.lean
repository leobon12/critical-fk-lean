import CriticalFK.P1335Count

/-! P1335: in a relation between loops the deepest loop has only a few possible perimeters behind it, once its front is known. -/
noncomputable section
open Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P1335
open I01

/-- An integer relation between the discrepancies of distinct long loops (the marked loop may be one of them). -/
def Rel (r : ℕ) (γ : Fin r → ℤ) (κ : ℤ) (δ P : ℝ) (h : ℕ) (x : PalmSample) : Prop :=
  ∃ L : Fin r → Loop x, Function.Injective L ∧ (∀ i, L i = center x ∨ Big δ P h x (L i)) ∧
    ∑ i, γ i * ((blue x (L i) : ℤ) - red x (L i)) = κ

variable {r : ℕ} (γ : Fin r → ℤ) (κ : ℤ)

/-- The relation, solved for the loop `i`, whose front is read. -/
def Solves (ρ : Reading) (i : Fin r) (g : Fin r → ℕ × ℕ) (l : ℕ) : Prop :=
  ∑ j ∈ Finset.univ.erase i, γ j * (((g j).1 : ℤ) - (g j).2) + γ i * (if ρ.1.1 then (ρ.1.2 : ℤ) - l else l - ρ.1.2) = κ

def solution (ρ : Reading) (q : Fin r × (Fin r → ℕ × ℕ)) : ℕ := if H : ∃ l, Solves γ κ ρ q.1 q.2 l then H.choose else 0

variable {γ κ}

theorem solves_unique (hγ : ∀ i, γ i ≠ 0) {ρ : Reading} {i : Fin r} {g} {l l' : ℕ} (h : Solves γ κ ρ i g l) (h' : Solves γ κ ρ i g l') : l = l' := by
  unfold Solves at h h'
  have h1 := h.trans h'.symm
  have h2 := mul_left_cancel₀ (hγ i) (add_left_cancel h1)
  split_ifs at h2 <;> omega

variable (γ κ)

/-- The possible perimeters behind. -/
def picks (δ P V : ℝ) (h : ℕ) (ρ : Reading) : Finset ℕ :=
  (Finset.univ ×ˢ Fintype.piFinset fun _ : Fin r => cand δ P V h ρ).image (solution γ κ ρ)

theorem picks_card (δ P V : ℝ) (h : ℕ) (ρ : Reading) {K : ℕ} (hK : (cand δ P V h ρ).card ≤ K) : (picks γ κ δ P V h ρ).card ≤ r * K ^ r := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK r)

variable {γ κ}

/-- **The deepest loop.** -/
theorem pick (H : OrderFact) {x : PalmSample} {δ P V : ℝ} {h : ℕ} (hγ : ∀ i, γ i ≠ 0) {L : Fin r → Loop x} (hi : Function.Injective L)
    (hB : ∀ i, L i = center x ∨ Big δ P h x (L i)) (hs : ∑ i, γ i * ((blue x (L i) : ℤ) - red x (L i)) = κ)
    (hv : ∀ i, L i = center x ∨ V ≤ vol x (L i)) (hne : ∃ i, L i ≠ center x) :
    ∃ i, Big δ P h x (L i) ∧ far x (L i) ∈ picks γ κ δ P V h (nearRead x (L i)) := by
  obtain ⟨i₁, h1⟩ := hne
  obtain ⟨i, hi1, hmax⟩ := (Finset.univ.filter fun i => L i ≠ center x).exists_max_image (fun i => depth x (L i))
    ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
  have hic := (Finset.mem_filter.1 hi1).2
  refine ⟨i, (hB i).resolve_left hic, ?_⟩
  have hd : ∀ j, depth x (L j) ≤ depth x (L i) := by
    intro j
    by_cases hj : L j = center x
    · have : depth x (L j) = 0 := by
        rw [hj]; unfold depth
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun A _ => sep_center A
      omega
    · exact hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  let g : Fin r → ℕ × ℕ := fun j => if j = i then (nearRead x (L i)).2.1 else (blue x (L j), red x (L j))
  have hg : ∀ j, g j ∈ cand δ P V h (nearRead x (L i)) := by
    intro j
    by_cases hj : j = i
    · simp only [g, ite_eq_left hj]; exact Finset.mem_insert_self _ _
    · simp only [g, ite_eq_right hj]
      exact mem_cand H (hB j) (fun h' => hj (hi h')) (hd j) (hv j)
  have hsol : Solves γ κ (nearRead x (L i)) i g (far x (L i)) := by
    unfold Solves
    rw [← hs, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [g, ite_eq_right (Finset.ne_of_mem_erase hj)]
    · congr 1
      unfold nearRead near far
      by_cases hb : NearBlue x (L i) <;> simp [hb]
  refine Finset.mem_image.2 ⟨(i, g), Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 hg⟩, ?_⟩
  unfold solution
  have hex : ∃ l, Solves γ κ (nearRead x (L i)) i g l := ⟨_, hsol⟩
  rw [dite_eq_left hex]
  exact solves_unique hγ hex.choose_spec hsol

/-- Only the marked loop is used. -/
theorem all_center (hr : 0 < r) {x : PalmSample} (hγ : ∀ i, γ i ≠ 0) {L : Fin r → Loop x} (hi : Function.Injective L)
    (hs : ∑ i, γ i * ((blue x (L i) : ℤ) - red x (L i)) = κ) (hc : ∀ i, L i = center x) :
    (palmBlue x : ℤ) - palmRed x = κ / γ ⟨0, hr⟩ := by
  have h1 : ∀ i : Fin r, i = ⟨0, hr⟩ := fun i => hi ((hc i).trans (hc _).symm)
  rw [Finset.sum_eq_single ⟨0, hr⟩ (fun b _ hb => absurd (h1 b) hb) (fun h => absurd (Finset.mem_univ _) h), hc] at hs
  exact Int.eq_ediv_of_mul_eq_right (hγ _) hs

theorem unit_large (c : ℝ) : ∀ᶠ P : ℝ in atTop, 1 < P ∧ 0 < unit P ∧ c * P ≤ unit P := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0:ℝ) < 1 / (|c| + 1) by positivity)
  filter_upwards [h1, eventually_gt_atTop (1:ℝ)] with P h2 h3
  have hl : 0 < Real.log P := Real.log_pos h3
  have hP : 0 < P := by linarith
  refine ⟨h3, by unfold unit; positivity, ?_⟩
  simp only [id, Real.norm_eq_abs, abs_of_pos hP, abs_of_pos (pow_pos hl 2)] at h2
  unfold unit
  rw [le_div_iff₀ (pow_pos hl 2)]
  have h4 : (|c| + 1) * Real.log P ^ 2 ≤ P := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h2; linarith
  have h5 : c * Real.log P ^ 2 ≤ P := by nlinarith [le_abs_self c, pow_pos hl 2]
  nlinarith

end CriticalFK.P1335
