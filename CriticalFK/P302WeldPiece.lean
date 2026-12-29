import CriticalFK.P292Arcs
import CriticalFK.P292Scales

/-!
# P302, welding without H1, part 2: the pieces are long; a sum over sizes
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology CriticalFK.S45

namespace CriticalFK.P302

/-- A piece of a family of arcs is relatively open. -/
theorem piece_open {Ω c : Set ℂ} (h : Arcs Ω c) {z : ℂ} {R : ℝ} (hB : ball z R ⊆ Ω) (p : ℂ) :
    ∃ V, IsOpen V ∧ piece c z R p = c ∩ V := by
  have key : ∀ x ∈ piece c z R p, ∃ V, IsOpen V ∧ x ∈ V ∧ c ∩ V ⊆ piece c z R p := by
    intro x hx
    have hx' := connectedComponentIn_subset _ _ hx
    obtain ⟨U, -, hU, hxU, g, hg, hr⟩ := h.arc x ⟨hx'.1, hB hx'.2⟩
    obtain ⟨t, rfl⟩ : x ∈ range g := hr ▸ ⟨hx'.1, hxU⟩
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 ((isOpen_ball.preimage hg.continuous).mem_nhds (show t ∈ g ⁻¹' ball z R from hx'.2))
    obtain ⟨W, hW, hWe⟩ := hg.isInducing.isOpen_iff.1 (isOpen_ball (x := t) (ε := δ))
    refine ⟨W ∩ U, hW.inter hU, ⟨show t ∈ g ⁻¹' W from hWe ▸ mem_ball_self hδ, hxU⟩, ?_⟩
    have h3 : g '' ball t δ ⊆ piece c z R p := by
      have e : piece c z R (g t) = piece c z R p := (connectedComponentIn_eq hx).symm
      rw [← e]
      refine ((convex_ball t δ).isPreconnected.image _ hg.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem g (mem_ball_self hδ)) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨(hr ▸ mem_range_self s : g s ∈ c ∩ U).1, h2 hs⟩
    rintro w ⟨hwc, hwW, hwU⟩
    obtain ⟨s, rfl⟩ : w ∈ range g := hr ▸ ⟨hwc, hwU⟩
    exact h3 ⟨s, hWe ▸ hwW, rfl⟩
  choose! V hV using key
  refine ⟨⋃ x ∈ piece c z R p, V x, isOpen_biUnion fun x hx => (hV x hx).1, Subset.antisymm ?_ ?_⟩
  · exact fun x hx => ⟨(connectedComponentIn_subset _ _ hx).1, mem_iUnion₂.2 ⟨x, hx, (hV x hx).2.1⟩⟩
  · rintro x ⟨hxc, hx⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    exact (hV y hy).2.2 ⟨hxc, hxy⟩

/-- **A piece is long**: if it lies in a small disk about its point, it is the whole component. -/
theorem piece_long {Ω c : Set ℂ} (h : Arcs Ω c) {z : ℂ} {R s : ℝ} (hB : ball z R ⊆ Ω) {p : ℂ} (hp : p ∈ c)
    (hs : 0 < s) (hpz : dist p z + s < R) (hout : ¬ connectedComponentIn (c ∩ Ω) p ⊆ ball p s) :
    ¬ piece c z R p ⊆ ball p s := by
  intro hsub
  have hpR : p ∈ c ∩ ball z R := ⟨hp, mem_ball.2 (by linarith)⟩
  obtain ⟨V, hV, hVe⟩ := piece_open h hB p
  have hcl : closedBall p s ⊆ ball z R := fun w hw => mem_ball.2 (by
    linarith [dist_triangle w p z, mem_closedBall.1 hw])
  have hcC : closure (piece c z R p) ∩ (c ∩ Ω) ⊆ piece c z R p := by
    rintro x ⟨hx, hxc, -⟩
    have h1 : x ∈ ball z R := hcl (closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall hx)
    have h2 : IsPreconnected (insert x (piece c z R p)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hx subset_closure)
    exact h2.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hpR))
      (show insert x (piece c z R p) ⊆ c ∩ ball z R from insert_subset ⟨hxc, h1⟩ (connectedComponentIn_subset _ _))
      (mem_insert _ _)
  refine hout (Subset.trans ?_ hsub)
  set A := connectedComponentIn (c ∩ Ω) p with hA
  have hpA : p ∈ A := mem_connectedComponentIn ⟨hp, hB hpR.2⟩
  have hAc : A ⊆ c ∩ Ω := connectedComponentIn_subset _ _
  intro x hx
  by_contra hxn
  have hcov : A ⊆ V ∪ (closure (piece c z R p))ᶜ := by
    intro w hw
    by_cases h1 : w ∈ closure (piece c z R p)
    · have h2 : w ∈ piece c z R p := hcC ⟨h1, hAc hw⟩
      rw [hVe] at h2
      exact Or.inl h2.2
    · exact Or.inr h1
  have hpV : p ∈ V := by
    have h2 : p ∈ piece c z R p := mem_connectedComponentIn hpR
    rw [hVe] at h2
    exact h2.2
  obtain ⟨w, hw, hwV, hwn⟩ := (isPreconnected_connectedComponentIn (F := c ∩ Ω) (x := p)) V (closure (piece c z R p))ᶜ hV
    isClosed_closure.isOpen_compl hcov ⟨p, hpA, hpV⟩
    ⟨x, hx, fun h1 => hxn (hcC ⟨h1, hAc hx⟩)⟩
  have h2 : w ∈ piece c z R p := by rw [hVe]; exact ⟨(hAc hw).1, hwV⟩
  exact hwn (subset_closure h2)

/-- **Sum over the sizes.** -/
theorem sum_le {ι : Type*} (s : Finset ι) (d : ι → ℝ) {ε p C : ℝ} (hε : 0 < ε) (hp : 1 < p) (hC : 0 ≤ C)
    (h : ∀ D, ε ≤ D → ((s.filter fun i => D ≤ d i).card : ℝ) ≤ C * D ^ (-p)) :
    ∑ i ∈ s, d i ≤ s.card * ε + 2 * C * (1 - (2 : ℝ) ^ (1 - p))⁻¹ * ε ^ (1 - p) := by
  classical
  set θ : ℝ := (2 : ℝ) ^ (1 - p) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ i ∈ s, d i < 2 ^ J * ε := by
    obtain ⟨M, hM⟩ := (s.image d).bddAbove
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (M / ε) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨J, fun i hi => (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem d hi))).trans_lt ?_⟩
    rwa [div_lt_iff₀ hε] at hJ
  have hpt : ∀ i ∈ s, d i ≤ ε + ∑ j ∈ Finset.range J, if 2 ^ j * ε ≤ d i then 2 ^ (j + 1) * ε else 0 := by
    intro i hi
    have h0 : ∀ j ∈ Finset.range J, (0 : ℝ) ≤ if 2 ^ j * ε ≤ d i then 2 ^ (j + 1) * ε else 0 := fun j _ => by
      split_ifs <;> positivity
    rcases le_total (d i) ε with h1 | h1
    · linarith [Finset.sum_nonneg h0]
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near ((one_le_div hε).2 h1) (one_lt_two : (1 : ℝ) < 2)
      rw [le_div_iff₀ hε] at hj1
      rw [div_lt_iff₀ hε] at hj2
      have hjJ : j ∈ Finset.range J := by
        rw [Finset.mem_range]
        by_contra h2
        have h3 : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (not_lt.1 h2)
        nlinarith [hJ i hi]
      have h4 := Finset.single_le_sum h0 hjJ
      rw [ite_eq_left hj1] at h4
      linarith
  have hterm : ∀ j : ℕ, 2 ^ (j + 1) * ε * (C * (2 ^ j * ε) ^ (-p)) = 2 * C * ε ^ (1 - p) * θ ^ j := by
    intro j
    have h1 : θ ^ j = 2 ^ j * ((2 : ℝ) ^ j) ^ (-p) := by
      rw [hθ, Real.rpow_pow_comm (by norm_num), sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
    have h2 : ε ^ (1 - p) = ε * ε ^ (-p) := by rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
    rw [h1, h2, Real.mul_rpow (by positivity) hε.le]
    ring
  calc ∑ i ∈ s, d i ≤ ∑ i ∈ s, (ε + ∑ j ∈ Finset.range J, if 2 ^ j * ε ≤ d i then 2 ^ (j + 1) * ε else 0) :=
        Finset.sum_le_sum hpt
    _ = s.card * ε + ∑ j ∈ Finset.range J, 2 ^ (j + 1) * ε * ((s.filter fun i => 2 ^ j * ε ≤ d i).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ s.card * ε + ∑ j ∈ Finset.range J, 2 * C * ε ^ (1 - p) * θ ^ j := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        rw [← hterm j]
        exact mul_le_mul_of_nonneg_left (h _ (le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num)))) (by positivity)
    _ ≤ s.card * ε + 2 * C * ε ^ (1 - p) * (1 - θ)⁻¹ := by
        rw [← Finset.mul_sum]
        gcongr
        rw [← tsum_geometric_of_lt_one hθ0 hθ1]
        exact (summable_geometric_of_lt_one hθ0 hθ1).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by ring

end CriticalFK.P302
