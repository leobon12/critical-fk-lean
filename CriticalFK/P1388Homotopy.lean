import CriticalFK.P1388Field

/-! P1388: a field of vectors is carried along a homotopy. -/

noncomputable section
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace CriticalFK.P1388

theorem near_all {T X M : Type*} [TopologicalSpace T] [TopologicalSpace X] [CompactSpace X] [PseudoMetricSpace M]
    (F : T × X → M) (hF : Continuous F) (t : T) : ∀ᶠ s in 𝓝 t, ∀ x, dist (F (s, x)) (F (t, x)) < 1 := by
  let G : C(T, C(X, M)) := ContinuousMap.curry ⟨F, hF⟩
  filter_upwards [G.continuous.continuousAt.eventually (Metric.ball_mem_nhds (G t) one_pos)] with s hs x
  exact (ContinuousMap.dist_apply_le_dist (f := G s) (g := G t) x).trans_lt hs

theorem good_homotopy {f g : C(OnePoint ℂ, OnePoint ℂ)} (H : f.Homotopy g) (h : Good f) : Good g := by
  have near : ∀ t, ∀ᶠ s in 𝓝 t, ∀ p, dist (proj (H (s, p))) (proj (H (t, p))) < 1 :=
    near_all (fun q => proj (H q)) (cont_proj.comp H.continuous)
  have hc : ∀ s, Continuous fun p => H (s, p) := fun s =>
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have step : ∀ s t, (∀ p, dist (proj (H (s, p))) (proj (H (t, p))) < 1) →
      Good (fun p => H (t, p)) → Good (fun p => H (s, p)) := fun s t hd ht =>
    good_step (hc s) (fun p => by rw [← dist_eq_norm]; exact hd p) ht
  have hS : IsClopen {t | Good fun p => H (t, p)} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      exact fun t ht => (near t).mono fun s hs h' => ht (step t s (fun p => by rw [dist_comm]; exact hs p) h')
    · rw [isOpen_iff_mem_nhds]
      exact fun t ht => (near t).mono fun s hs => step s t hs ht
  have e0 : (fun p => H (0, p)) = f := funext H.apply_zero
  have e1 : (fun p => H (1, p)) = g := funext H.apply_one
  have h0 : Good fun p => H (0, p) := by rw [e0]; exact h
  have h1 : (1 : unitInterval) ∈ {t | Good fun p => H (t, p)} := by
    rw [hS.eq_univ ⟨0, h0⟩]; trivial
  rw [← e1]; exact h1

end CriticalFK.P1388
