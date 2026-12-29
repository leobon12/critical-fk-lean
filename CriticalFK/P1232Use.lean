import CriticalFK.P1232Couple
import CriticalFK.P909Plan

/-! P1232: `P658.Gap3` from the six other pieces of the plan P909. The false text of `P909.Linked` does not occur in the proof. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open S48 P658 P909

/-- `P909.Gap3_plan` without `Gap6` and `Gap7`: their corrected texts are proved. -/
theorem raw_of_gaps (h1 : CriticalFK.P909.Gap1) (h2 : CriticalFK.P909.Gap2) (h3 : CriticalFK.P909.Gap3) (h4 : CriticalFK.P909.Gap4)
    (h5 : CriticalFK.P909.Gap5) (h8 : CriticalFK.P909.Gap8) : CriticalFK.P658.Gap3 := by
  intro hBranch _ hJumps hCaller hRoots _ _ hRoot _ Ω _ _ T d hd Z _ _ Φ hΦ k w hw
  obtain ⟨M, hM⟩ := h1 hRoots hJumps Ω T hΦ.1 hΦ.2.1
  have hK : Kernels d M := h4 hRoots hJumps Ω T d hd M hM
  -- the root, then the children
  obtain ⟨r, hr, Q, hQ, q1⟩ := hRoot Ω Z T Φ hΦ k w hw
  have hw1 := P910.approaches_sub hw hr
  have q2 := h5 hCaller hRoots hJumps Ω Z T Φ hΦ _ _ hw1 Q hQ q1
  obtain ⟨r', hr', Q', hQ', q3⟩ := LinkedCoupling_of h3 (h2 hRoots hJumps) Ω Z T Φ hΦ d M hM hK _ _ hw1 Q hQ q2
  have hw2 := P910.approaches_sub hw1 hr'
  have q4 := LinkedNumbers_of Ω Z T Φ hΦ d M hM _ _ hw2 Q' hQ' q3
  -- no rings and no pinches along a subsequence
  obtain ⟨s, hs, q5⟩ := calm_sub hBranch hΦ (d + 1) hw2 (P910.joint_of hQ') (q4.mono fun _ h => h.1)
  have hw3 := P910.approaches_sub hw2 hs
  have hQ3 := sequenceLaw_sub hQ' s
  have := hQ'.1
  have q6 : ∀ᵐ z ∂Q'.map (reindex s), (NumberConvergence Φ z.1 ((w ∘ r) ∘ r' ∘ s) z.2 (d + 1) ∧ ∀ a : List ℕ, a.length < d + 1 → Calm z.1 ((w ∘ r) ∘ r' ∘ s) a) ∧
      ∀ a : List ℕ, a.length = d + 1 → AreaConvergence Φ z.1 ((w ∘ r) ∘ r' ∘ s) z.2 a ∧ Unpinched z.1 ((w ∘ r) ∘ r' ∘ s) a := by
    refine P192.ae_map_push (measurable_reindex s) ?_
    filter_upwards [q4, q5] with z z1 z2
    exact ⟨⟨P910.numberConvergence_sub z1.1 hs, z2.1⟩, fun a ha => ⟨P910.areaConvergence_sub (z1.2 a ha) hs, z2.2 a ha.le⟩⟩
  have q7 := h8 hCaller hJumps Ω Z T Φ hΦ d _ _ hw3 _ hQ3 (q6.mono fun _ h => h.1)
  refine ⟨r ∘ r' ∘ s, hr.comp (hr'.comp hs), Q'.map (reindex s), hQ3, ?_⟩
  have hreg : ∀ᵐ z ∂Q'.map (reindex s), Regular Φ z.2 := by
    have h := P910.FanRegular_of Ω Z T Φ hΦ
    rw [← hQ3.2.2] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hper : ∀ᵐ z ∂Q'.map (reindex s), ∀ n, (z.1 n).1.1 = k (r (r' (s n))) := ae_all_iff.2 fun n => by
    have h := fanLaw_perimeter (k (r (r' (s n))))
    have e := hQ3.2.1 n
    simp only [Function.comp_apply] at e
    rw [← e] at h
    exact ae_of_ae_map (Measurable.aemeasurable (by fun_prop)) h
  filter_upwards [q6, q7, hreg, hper] with z z1 z2 z3 z4
  have h0 : Tendsto (fun n => (z.1 n).1.1) atTop atTop := by simp only [z4]; exact hw3.1
  exact ⟨h0, z1.1.1, fun a ha => ⟨(z1.2 a ha).1,
    frames_of (P482.UnpinchedFrame_of P481.CapSphere_of) h0 z1.1.1 z3 ha.le (z1.2 a ha).2⟩, z2⟩

end CriticalFK.P1232
#print axioms CriticalFK.P1232.raw_of_gaps
