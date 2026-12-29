import CriticalFK.P1126Flat
import CriticalFK.P1079Plan
import CriticalFK.P209Single
import MoT.S13KC
import IGBlueprint.Lib.N4_7

/-! P1126: a test vanishing on one side of a wall is read from the field in the other side. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped ContDiff
namespace CriticalFK.P1126

/-- A plane test all of whose derivatives vanish off the window `U` is a limit, in the space of
plane tests, of tests of `U`. -/
theorem approx (U : Window) (φ : PlaneTest)
    (hφ : ∀ x ∉ points U, ∀ i, iteratedFDeriv ℝ i φ x = 0) :
    ∃ t : ℕ → Test U, Tendsto (fun n => asTest ⊤ (t n)) atTop (𝓝 φ) := by
  obtain ⟨B, hB, hcol⟩ := exists_collar
  have hs : ContDiff ℝ ∞ φ := φ.contDiff
  have hc : HasCompactSupport φ := φ.hasCompactSupport
  let K : Set ℂ := (points U)ᶜ
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd : ∀ n, 0 < d n := fun n => Nat.one_div_pos_of_nat
  have hd1 : ∀ n, d n ≤ 1 := fun n => by
    simp only [d]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  choose η hηs hη1 hη0 hηB using fun n => hcol K (d n) (hd n)
  let ψ : ℕ → ℂ → ℝ := fun n z => φ z - η n z * φ z
  have hψs : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n => hs.sub ((hηs n).mul hs)
  have hψ0 : ∀ n x, φ x = 0 → ψ n x = 0 := fun n x h => by simp only [ψ, h, mul_zero, sub_zero]
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n =>
    hc.mono fun x hx h => hx (hψ0 n x h)
  have hψU : ∀ n, tsupport (ψ n) ⊆ points U := by
    intro n x hx
    by_contra hxU
    have h1 : tsupport (ψ n) ⊆ (thickening (d n / 2) K)ᶜ := by
      refine closure_minimal (fun z hz hzK => hz ?_) isOpen_thickening.isClosed_compl
      simp only [ψ, hη1 n z hzK, one_mul, sub_self]
    exact h1 hx (self_subset_thickening (half_pos (hd n)) K hxU)
  let t : ℕ → Test U := fun n => ⟨ψ n, hψs n, hψc n, hψU n⟩
  have ht : ∀ n, (asTest ⊤ (t n) : ℂ → ℝ) = ψ n := fun n =>
    funext fun z => Lib.N4_7.asTest_apply le_top (t n) z
  refine ⟨t, MoT.S13K.tendsto_test (U := ⊤) (K := tsupport φ) hc.isCompact
    (fun x _ => (trivial : x ∈ points ⊤)) ?_
    (fun x hx => image_eq_zero_of_notMem_tsupport hx) fun k => ?_⟩
  · refine Eventually.of_forall fun n x hx => ?_
    rw [ht n]
    exact hψ0 n x (image_eq_zero_of_notMem_tsupport hx)
  · obtain ⟨C, hC, hsmall⟩ := collar_small hs hc (K := K) (fun y hy => hφ y hy) hB k
    have hlim : Tendsto (fun n => C * d n) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      rwa [mul_zero] at h
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x
    refine lt_of_le_of_lt ?_ hn
    have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e : iteratedFDeriv ℝ k (ψ n) x =
        iteratedFDeriv ℝ k φ x - iteratedFDeriv ℝ k (fun z => η n z * φ z) x :=
      iteratedFDeriv_sub_apply (hs.of_le hk).contDiffAt (((hηs n).mul hs).of_le hk).contDiffAt
    rw [ht n, e, dist_eq_norm, sub_sub_cancel]
    exact hsmall (d n) (η n) (hd n) (hd1 n) (hηs n) (hη0 n) (hηB n) x

/-- The value of a field on such a test is a measurable function of its restriction. -/
theorem readout (U : Window) (φ : PlaneTest)
    (hφ : ∀ x ∉ points U, ∀ i, iteratedFDeriv ℝ i φ x = 0) :
    ∃ R : Fld U → ℝ, Measurable R ∧ ∀ h : PlaneField, R (restrictField U h) = h φ := by
  obtain ⟨t, ht⟩ := approx U φ hφ
  refine ⟨fun k => limUnder atTop fun n => k (t n),
    measurable_limUnder fun n => LQGMetric.measurable_distOn_apply (t n), fun h => ?_⟩
  apply Tendsto.limUnder_eq
  simp only [Lib.N4_7.restrictField_apply le_top]
  exact ((map_continuous h).tendsto φ).comp ht

/-- A test whose support misses an open set is flat on the closure of that set. -/
theorem flat_of_disjoint {φ : ℂ → ℝ} (hs : ContDiff ℝ ∞ φ) {V : Set ℂ}
    (hd : Disjoint (tsupport φ) V) {x : ℂ} (hx : x ∈ closure V) (i : ℕ) :
    iteratedFDeriv ℝ i φ x = 0 := by
  have hcl : IsClosed {z | iteratedFDeriv ℝ i φ z = 0} :=
    isClosed_eq (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)) continuous_const
  refine closure_minimal (fun z hz => ?_) hcl hx
  by_contra hne
  exact hd.le_bot ⟨support_iteratedFDeriv_subset (𝕜 := ℝ) i hne, hz⟩

/-- Off one side of a valid wall one is in the closure of the other side. -/
theorem mem_closure_side {W : S10.Wall} (hW : W.Valid) (s : Side) {x : ℂ}
    (hx : x ∉ points (S10.sideWindow W s.opp)) : x ∈ closure (points (S10.sideWindow W s)) := by
  have key : ∀ {A B : Set Sph}, P209.TwoSides W.loop.trace A B → pt x ∉ B → pt x ∈ closure A := by
    intro A B h hB
    rw [h.closureA]
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hB ((h.union ▸ hn.2 : pt x ∈ A ∪ B).resolve_left hn.1)
  rw [P209.points_sideWindow hW] at hx ⊢
  rw [← P209.hcoe.isOpenMap.preimage_closure_eq_closure_preimage P209.hcoe.continuous]
  cases s with
  | left => exact key (P209.wall_sides hW) hx
  | right => exact key (P209.wall_sides hW).symm hx

theorem Gap2_of : CriticalFK.P1079.Gap2 := fun W hW s φ hφ =>
  readout (S10.sideWindow W s.opp) φ fun _ hx i =>
    flat_of_disjoint φ.contDiff hφ (mem_closure_side hW s hx) i

end CriticalFK.P1126
