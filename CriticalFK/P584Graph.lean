import CriticalFK.P584Rank
import CriticalFK.P584Time
import CriticalFK.P405Graph
import CriticalFK.F09Scale

/-! P584: the equality profit of one plan is at least the printed signed sum of (11.14)
(p.206), from potentials on the time nodes. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace CriticalFK.P584
open CriticalFK.I01

variable {n e k w f H : ℕ}

theorem component_spec {m : ℕ} (D : S21.EqualityData n m) (r : ℝ) (j : ℕ) {u : Fin n}
    (hu : u ∈ D.leaves.nodes r j) :
    D.component r j u ∈ D.leaves.nodes r j ∧ D.Connected r j u (D.component r j u) := by
  have hS : ((D.leaves.nodes r j).filter (D.Connected r j u)).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨hu, Relation.EqvGen.refl u⟩⟩
  have h := Finset.mem_filter.1 (Finset.min'_mem _ hS)
  have he : D.component r j u =
      ((D.leaves.nodes r j).filter (D.Connected r j u)).min' hS := by
    simp only [S21.EqualityData.component]
    rw [dite_eq_left hS]
  rw [he]
  exact h

/-- Value of a potential on the nodes, zero elsewhere. -/
def ev (S : Finset (Fin n)) (v : Fin n) : ({v // v ∈ S} → ℚ) →ₗ[ℚ] ℚ :=
  if hv : v ∈ S then LinearMap.proj ⟨v, hv⟩ else 0

theorem ev_mem {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) (h : {v // v ∈ S} → ℚ) :
    ev S v h = h ⟨v, hv⟩ := by
  unfold ev; rw [dite_eq_left hv]; rfl

theorem two_colors (N P Q : Prop) (a b : Fin 2) (x : ℚ) [∀ c, Decidable (N ∧ P ∧ c = a)]
    [∀ c, Decidable (N ∧ Q ∧ c = b)] [Decidable (N ∧ P)] [Decidable (N ∧ Q)] :
    ∑ c : Fin 2, ((if N ∧ P ∧ c = a then (1:ℚ) else 0) - (if N ∧ Q ∧ c = b then 1 else 0)) * x =
      (if N ∧ P then x else 0) - (if N ∧ Q then x else 0) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · by_cases hN : N <;> by_cases hP : P <;> simp [hN, hP]
  · by_cases hN : N <;> by_cases hP : Q <;> simp [hN, hP]

/-- One row of the matrix applied to a potential. -/
theorem row_apply (p : S22.IntegrationPlan n e k w f H)
    (ε : Fin k ≃ {z // z ∈ AddressFrame.chunkSet p.equalities.leaves})
    (hl : ∀ i, p.chunkLeft i = (ε i).1.1) (hr : ∀ i, p.chunkRight i = (ε i).1.2)
    {r : ℝ} (h4 : 4 ≤ r) (G : Fin n → ℚ)
    (hG : ∀ x y, p.equalities.leaves.node r x = p.equalities.leaves.node r y → G x = G y)
    (a : Fin e) :
    ∑ l : Fin k × Fin 2, (p.matrix a l : ℚ) * (G (p.chunkRight l.1) - G (p.chunkLeft l.1)) =
      G (p.equalities.row a).source - G (p.equalities.row a).target := by
  obtain ⟨e₀, -, h₀⟩ := Finset.exists_min_image Finset.univ p.equalities.leaves.time
    ⟨(p.equalities.row a).source, Finset.mem_univ _⟩
  have h₀' : ∀ x, p.equalities.leaves.time e₀ ≤ p.equalities.leaves.time x := fun x => h₀ x (Finset.mem_univ _)
  have hone : ∀ x : Fin n, ∑ i : Fin k, (if (p.chunk i).Nonempty ∧ (∀ q ∈ p.chunk i, q < p.equalities.leaves.time x)
      then G (p.chunkRight i) - G (p.chunkLeft i) else 0) = G x - G e₀ := by
    intro x
    rw [← telescope p.equalities.leaves h4 G hG e₀ h₀' x]
    refine Eq.trans ?_ (Finset.sum_coe_sort (AddressFrame.chunkSet p.equalities.leaves)
      (fun z => if p.equalities.leaves.time z.2 ≤ p.equalities.leaves.time x
        then G z.2 - G z.1 else 0))
    rw [← Equiv.sum_comp ε]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz := (P583.mem_chunkSet.1 (ε i).2).2.2
    have hb := chunk_before (u := p.equalities.leaves.time x) hz.1 (by have := hz.2 x; omega)
    unfold S22.IntegrationPlan.chunk
    rw [hl i, hr i]
    simp only [hb]
  have hcol : ∀ i : Fin k, ∑ c : Fin 2, (p.matrix a (i, c) : ℚ) *
      (G (p.chunkRight i) - G (p.chunkLeft i)) =
      (if (p.chunk i).Nonempty ∧ (∀ q ∈ p.chunk i, q < p.equalities.leaves.time (p.equalities.row a).source)
        then G (p.chunkRight i) - G (p.chunkLeft i) else 0) -
      (if (p.chunk i).Nonempty ∧ (∀ q ∈ p.chunk i, q < p.equalities.leaves.time (p.equalities.row a).target)
        then G (p.chunkRight i) - G (p.chunkLeft i) else 0) := by
    intro i
    rw [← two_colors _ _ _ (p.equalities.row a).sourceCoord (p.equalities.row a).targetCoord]
    refine Finset.sum_congr rfl fun c _ => congrArg (· * _) ?_
    simp only [S22.IntegrationPlan.matrix, S22.equalityMatrix, S22.setCoefficient, Int.cast_sub,
      Int.cast_ite, Int.cast_one, Int.cast_zero]
  rw [Fintype.sum_prod_type]
  simp only
  rw [Finset.sum_congr rfl fun i _ => hcol i, Finset.sum_sub_distrib, hone, hone]
  ring

/-- Lower bound of the threshold rank in the band of level `j`. -/
theorem level_rank (p : S22.IntegrationPlan n e k w f H)
    (ε : Fin k ≃ {z // z ∈ AddressFrame.chunkSet p.equalities.leaves})
    (hl : ∀ i, p.chunkLeft i = (ε i).1.1) (hr : ∀ i, p.chunkRight i = (ε i).1.2)
    (hw : ∀ a, 0 < (p.equalities.row a).width) {j : ℕ} (h4 : 4 ≤ p.scales.r j)
    (hP : 0 < p.scales.P j) {t : ℝ} (ht : Real.log (p.scales.P (j+1)) ≤ t)
    (ht' : t ≤ Real.log (p.scales.P j)) :
    (p.equalities.leaves.nodes (p.scales.r j) j).card ≤
      F09.thresholdRank p.matrix (fun i => (p.equalities.row i).width)
        (fun i : Fin k × Fin 2 => F10.chunkScale (p.chunk i.1).card) t +
      (p.equalities.components (p.scales.r j) j).card +
      (p.equalities.imprecise p.scales j).card := by
  let S := p.equalities.leaves.nodes (p.scales.r j) j
  let y : ({v // v ∈ S} → ℚ) →ₗ[ℚ] (Fin k × Fin 2 → ℚ) :=
    LinearMap.pi fun l => ev S (p.equalities.leaves.node (p.scales.r j) (p.chunkRight l.1)) - ev S (p.equalities.leaves.node (p.scales.r j) (p.chunkLeft l.1))
  let A : ({v // v ∈ S} → ℚ) →ₗ[ℚ] ({v // v ∈ p.equalities.components (p.scales.r j) j} → ℚ) :=
    LinearMap.pi fun c => ev S c.1
  let B : ({v // v ∈ S} → ℚ) →ₗ[ℚ] ({a // a ∈ p.equalities.imprecise p.scales j} → ℚ) :=
    LinearMap.pi fun a => ev S (p.equalities.leaves.node (p.scales.r j) (p.equalities.row a.1).source) - ev S (p.equalities.leaves.node (p.scales.r j) (p.equalities.row a.1).target)
  have h := threshold_rank_bound p.matrix (fun i => (p.equalities.row i).width)
    (fun i : Fin k × Fin 2 => F10.chunkScale (p.chunk i.1).card) t y ?_ A B ?_
  · simpa only [Fintype.card_coe] using h
  · intro h l hne
    have hz := (P583.mem_chunkSet.1 (ε l.1).2).2.2
    rw [← hl, ← hr] at hz
    have hnode : p.equalities.leaves.node (p.scales.r j) (p.chunkRight l.1) ≠ p.equalities.leaves.node (p.scales.r j) (p.chunkLeft l.1) := by
      intro heq
      apply hne
      change ev S (p.equalities.leaves.node (p.scales.r j) (p.chunkRight l.1)) h - ev S (p.equalities.leaves.node (p.scales.r j) (p.chunkLeft l.1)) h = 0
      rw [heq, sub_self]
    have hgap := P405.gap_of_node_ne p.equalities.leaves (p.scales.r j) hnode
    have h1 : (0:ℝ) < (p.equalities.leaves.time (p.chunkRight l.1) : ℝ) - p.equalities.leaves.time (p.chunkLeft l.1) := by
      have : p.equalities.leaves.time (p.chunkLeft l.1) < p.equalities.leaves.time (p.chunkRight l.1) := by
        have := hz.1; omega
      have : (p.equalities.leaves.time (p.chunkLeft l.1) : ℝ) < p.equalities.leaves.time (p.chunkRight l.1) := by exact_mod_cast this
      linarith
    rw [abs_of_pos h1] at hgap
    exact ht'.trans (Real.log_le_log hP (chunk_scale hz.1 (by linarith) hgap))
  · intro h h1 h2 h3
    have hrow : ∀ a, j ≤ (p.equalities.row a).depth →
        ev S (p.equalities.leaves.node (p.scales.r j) (p.equalities.row a).source) h = ev S (p.equalities.leaves.node (p.scales.r j) (p.equalities.row a).target) h := by
      intro a ha
      by_cases hi : p.scales.P (j+1) < (p.equalities.row a).width
      · have h4 := congrFun h3 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hi⟩⟩
        exact sub_eq_zero.1 h4
      · have h5 := h1 a ((Real.log_le_log (hw a) (not_lt.1 hi)).trans ht)
        have h6 := row_apply p ε hl hr h4 (fun x => ev S (p.equalities.leaves.node (p.scales.r j) x) h)
          (fun x z hxz => by
            change p.equalities.leaves.node (p.scales.r j) x = p.equalities.leaves.node (p.scales.r j) z at hxz
            simp only [hxz]) a
        exact sub_eq_zero.1 (h6.symm.trans h5)
    have hconn : ∀ u v, p.equalities.Connected (p.scales.r j) j u v → ev S u h = ev S v h := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨a, ha, rfl, rfl⟩ := huv
        exact hrow a ha
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v x _ _ ih1 ih2 => exact ih1.trans ih2
    funext v
    obtain ⟨-, h5⟩ := component_spec p.equalities (p.scales.r j) j v.2
    have h6 := congrFun h2 ⟨p.equalities.component (p.scales.r j) j v.1, Finset.mem_image_of_mem _ v.2⟩
    rw [← ev_mem v.2 h, hconn _ _ h5]
    exact h6

/-- (11.14), p.206, for the matrix of one plan. -/
theorem profit_ge (p : S22.IntegrationPlan n e k w f H)
    (ε : Fin k ≃ {z // z ∈ AddressFrame.chunkSet p.equalities.leaves})
    (hl : ∀ i, p.chunkLeft i = (ε i).1.1) (hr : ∀ i, p.chunkRight i = (ε i).1.2)
    (hw : ∀ a, 0 < (p.equalities.row a).width) (hR : 1 ≤ p.scales.R)
    (h4 : ∀ j ≤ p.scales.J + 1, 4 ≤ p.scales.r j) :
    p.scales.g * ∑ j ∈ Finset.range (p.scales.J+1),
      (((p.equalities.leaves.nodes (p.scales.r j) j).card : ℝ) -
        (p.equalities.components (p.scales.r j) j).card -
        (p.equalities.imprecise p.scales j).card) ≤ p.profit := by
  have hR0 : (1:ℝ) ≤ p.scales.R := by exact_mod_cast hR
  have hc : (0:ℝ) < 2 / Real.pi ^ 2 := by positivity
  have hstep : ∀ j, p.scales.r j = p.scales.R * p.scales.r (j+1) := by
    intro j
    have : (0:ℝ) < p.scales.R := by linarith
    unfold S21.Scales.r
    rw [pow_succ]
    field_simp
  have hband : ∀ j ≤ p.scales.J,
      p.scales.g ≤ Real.log (p.scales.P j) - Real.log (p.scales.P (j+1)) := by
    intro j hj
    have h := (F09.log_scale_band (2 / Real.pi^2) p.scales.R (p.scales.r (j+1)) hc hR0
      (by linarith [h4 (j+1) (by omega)])).2
    rw [← hstep j] at h
    exact h
  have hg : 0 ≤ p.scales.g := Real.log_natCast_nonneg _
  have hanti : ∀ i j, i ≤ j → j ≤ p.scales.J + 1 →
      Real.log (p.scales.P j) ≤ Real.log (p.scales.P i) := by
    intro i j hij
    induction hij with
    | refl => intro _; exact le_rfl
    | @step m _ ih =>
      intro hj
      have := hband m (by omega)
      exact le_trans (by linarith) (ih (by omega))
  rw [← Fin.sum_univ_eq_sum_range (fun j =>
    (((p.equalities.leaves.nodes (p.scales.r j) j).card : ℝ) -
        (p.equalities.components (p.scales.r j) j).card -
        (p.equalities.imprecise p.scales j).card)) (p.scales.J+1)]
  refine bands_le_rankIntegral p.matrix _ _ hg
    (fun j : Fin (p.scales.J+1) => Real.log (p.scales.P (j+1)))
    (fun j => Real.log (p.scales.P j)) _ (fun j => hband j (by omega)) ?_ ?_
  · have key : ∀ i j : Fin (p.scales.J+1), i < j → Disjoint
        (Ioc (Real.log (p.scales.P (i+1))) (Real.log (p.scales.P i)))
        (Ioc (Real.log (p.scales.P (j+1))) (Real.log (p.scales.P j))) := by
      intro i j hij
      have h := hanti (i+1) j (by have : i.val < j.val := hij; omega) (by omega)
      rw [Set.disjoint_left]
      intro x hx hy
      linarith [hx.1, hy.2]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  · intro j t ht
    have hP : 0 < p.scales.P j := by
      have h1 := h4 j (by omega)
      unfold S21.Scales.P
      exact mul_pos (mul_pos hc (by linarith)) (Real.log_pos (by linarith))
    have h := level_rank p ε hl hr hw (h4 j (by omega)) hP ht.1.le ht.2
    have h' : ((p.equalities.leaves.nodes (p.scales.r j) j).card : ℝ) ≤
        F09.thresholdRank p.matrix (fun i => (p.equalities.row i).width)
          (fun i : Fin k × Fin 2 => F10.chunkScale (p.chunk i.1).card) t +
        (p.equalities.components (p.scales.r j) j).card +
        (p.equalities.imprecise p.scales j).card := by exact_mod_cast h
    linarith

end CriticalFK.P584
