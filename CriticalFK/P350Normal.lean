import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Connected.Basic

/-! P350: a normal-family statement for homeomorphisms of a compact metric space. If the inverse maps
are asymptotically equicontinuous and their uniform limits are injective, then the maps themselves
are asymptotically equicontinuous and all their uniform limits are homeomorphisms. -/

noncomputable section
open Set Filter Topology
namespace CriticalFK.P350

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Ascoli for a sequence which is equicontinuous from some index on (the index may depend on the
point and on the error). -/
theorem exists_uniform_subseq (h : ℕ → C(X, X))
    (hA : ∀ w : X, ∀ ε > 0, ∃ V ∈ 𝓝 w, ∀ᶠ n in atTop, ∀ y ∈ V, ∀ y' ∈ V, dist (h n y) (h n y') < ε) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : C(X, X), TendstoUniformly (fun n => h (s n)) g atTop := by
  let F : ℕ → BoundedContinuousFunction X X := fun n => BoundedContinuousFunction.mkOfCompact (h n)
  have hE : Equicontinuous ((↑) : range F → X → X) := by
    intro w
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨V, hV, hn⟩ := hA w ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hn
    have h1 : ∀ᶠ y in 𝓝 w, ∀ n ∈ Iio N, dist (h n w) (h n y) < ε := by
      rw [eventually_all_finite (finite_Iio N)]
      intro n _
      have : Tendsto (fun y => dist (h n w) (h n y)) (𝓝 w) (𝓝 (dist (h n w) (h n w))) :=
        (tendsto_const_nhds.dist ((h n).continuous.tendsto w))
      rw [dist_self] at this
      exact this.eventually_lt_const hε
    filter_upwards [h1, hV] with y h2 h3
    rintro ⟨_, n, rfl⟩
    rcases lt_or_ge n N with h4 | h4
    · exact h2 n h4
    · exact hN n h4 w (mem_of_mem_nhds hV) y h3
  have hK := BoundedContinuousFunction.arzela_ascoli univ isCompact_univ (range F)
    (fun _ _ _ => mem_univ _) hE
  obtain ⟨g, -, s, hs, hg⟩ := hK.tendsto_subseq fun n => subset_closure (mem_range_self n)
  exact ⟨s, hs, g.toContinuousMap, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hg⟩

/-- A uniform limit of homeomorphisms of a compact space is onto. -/
theorem surjective_of_uniform {f : ℕ → X ≃ₜ X} {g : C(X, X)}
    (h : TendstoUniformly (fun n => f n) g atTop) : Function.Surjective g := by
  intro y
  have hcl : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  change y ∈ range g
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 h ε hε).exists
  refine ⟨g ((f n).symm y), mem_range_self _, ?_⟩
  have := hn ((f n).symm y)
  rw [(f n).apply_symm_apply] at this
  rwa [dist_comm]

/-- If the inverses converge uniformly to a homeomorphism, the maps converge to its inverse. -/
theorem uniform_symm {f : ℕ → X ≃ₜ X} {H : X ≃ₜ X}
    (h : TendstoUniformly (fun n => (f n).symm) H atTop) :
    TendstoUniformly (fun n => f n) H.symm atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous H.symm.continuous) ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 h δ hδ] with n hn y
  have h1 := hu (a := H (f n y)) (b := y) (by simpa using hn (f n y))
  rw [H.symm_apply_apply] at h1
  rwa [dist_comm]

/-- **The normal-family theorem.** -/
theorem normal_family (f : ℕ → X ≃ₜ X)
    (hA : ∀ w : X, ∀ ε > 0, ∃ V ∈ 𝓝 w, ∀ᶠ n in atTop, ∀ y ∈ V, ∀ y' ∈ V,
      dist ((f n).symm y) ((f n).symm y') < ε)
    (hB : ∀ r : ℕ → ℕ, StrictMono r → ∀ h : C(X, X),
      TendstoUniformly (fun n => (f (r n)).symm) h atTop → Function.Injective h) :
    (∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x y, dist x y < δ → dist (f n x) (f n y) < ε) ∧
    (∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ g : X ≃ₜ X, TendstoUniformly (fun n => f (r (s n))) g atTop) ∧
    (∀ r : ℕ → ℕ, StrictMono r → ∀ g : C(X, X),
      TendstoUniformly (fun n => f (r n)) g atTop →
      Function.Surjective g ∧ (∀ y, IsPreconnected (g ⁻¹' {y})) ∧ Function.Injective g) := by
  have sub : ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ g : X ≃ₜ X, TendstoUniformly (fun n => f (r (s n))) g atTop := by
    intro r hr
    obtain ⟨s, hs, h, hh⟩ := exists_uniform_subseq
      (fun n => ⟨(f (r n)).symm, (f (r n)).symm.continuous⟩) fun w ε hε => by
        obtain ⟨V, hV, hn⟩ := hA w ε hε
        exact ⟨V, hV, hr.tendsto_atTop.eventually hn⟩
    have hi := hB (fun n => r (s n)) (hr.comp hs) h hh
    have hsu : Function.Surjective h :=
      surjective_of_uniform (f := fun n => (f (r (s n))).symm) hh
    let e : X ≃ X := Equiv.ofBijective h ⟨hi, hsu⟩
    let H : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := e) h.continuous
    exact ⟨s, hs, H.symm, uniform_symm (f := fun n => f (r (s n))) (H := H) hh⟩
  refine ⟨?_, sub, ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨ε, hε, hbad⟩ := hne
    obtain ⟨r, hr, hxy⟩ := extraction_forall_of_frequently
      (P := fun k n => ∃ x y, dist x y < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (f n x) (f n y))
      fun k => hbad (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, g, hg⟩ := sub r hr
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 3) (by positivity)
    have h1 : ∀ᶠ n in atTop, 1 / ((s n : ℝ) + 1) < δ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop).eventually_lt_const hδ
    obtain ⟨n, h2, h3⟩ :=
      (h1.and (Metric.tendstoUniformly_iff.1 hg (ε / 3) (by positivity))).exists
    obtain ⟨x, y, h4, h5⟩ := hxy (s n)
    have h6 := hu (h4.trans h2)
    have h7 := h3 x
    have h8 := h3 y
    have h9 := dist_triangle4 (f (r (s n)) x) (g x) (g y) (f (r (s n)) y)
    rw [dist_comm] at h7
    linarith
  · intro r hr g hg
    obtain ⟨s, hs, G, hG⟩ := sub r hr
    have e : ∀ x, g x = G x := fun x =>
      tendsto_nhds_unique ((hg.tendsto_at x).comp hs.tendsto_atTop) (hG.tendsto_at x)
    have hi : Function.Injective g := fun x y h => G.injective (by rw [← e, ← e, h])
    exact ⟨surjective_of_uniform (f := fun n => f (r n)) hg,
      fun y => (subsingleton_singleton.preimage hi).isPreconnected, hi⟩

end CriticalFK.P350
