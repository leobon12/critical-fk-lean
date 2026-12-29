import CriticalFK.P495Charts
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Homotopy.Basic

/-! P495: extending a local homotopy using the punctured sphere. -/
noncomputable section
open Set Filter Topology
open scoped Classical unitInterval
namespace CriticalFK.P495
open ST3

/-- A homotopy on a closed region extends if its boundary and both endpoint maps
outside the region avoid the pole of a single target chart. -/
theorem homotopic_of_local {A : Set Sphere} (hA : IsClosed A)
    (f g : C(Sphere, Sphere)) (E : Sphere ≃ₜ Sphere)
    (K : I × Sphere → Sphere) (hK : ContinuousOn K (Prod.snd ⁻¹' A))
    (hK0 : ∀ z ∈ A, K (0, z) = f z) (hK1 : ∀ z ∈ A, K (1, z) = g z)
    (hf : ∀ z ∈ closure Aᶜ, E (f z) ≠ OnePoint.infty)
    (hg : ∀ z ∈ closure Aᶜ, E (g z) ≠ OnePoint.infty)
    (hk : ∀ t : I, ∀ z ∈ frontier A, E (K (t, z)) ≠ OnePoint.infty) :
    ContinuousMap.Homotopic f g := by
  let B := closure Aᶜ
  let C₀ : Set (I × Sphere) := {0} ×ˢ B
  let C₁ : Set (I × Sphere) := {1} ×ˢ B
  let C₂ : Set (I × Sphere) := Prod.snd ⁻¹' frontier A
  let C := (C₀ ∪ C₁) ∪ C₂
  have hc₀ : IsClosed C₀ := isClosed_singleton.prod isClosed_closure
  have hc₁ : IsClosed C₁ := isClosed_singleton.prod isClosed_closure
  have hc₂ : IsClosed C₂ := isClosed_frontier.preimage continuous_snd
  have hc : IsClosed C := (hc₀.union hc₁).union hc₂
  let v₀ : I × Sphere → ℂ := fun q => P192.planeValue (E (f q.2))
  let v₁ : I × Sphere → ℂ := fun q => P192.planeValue (E (g q.2))
  let v₂ : I × Sphere → ℂ := fun q => P192.planeValue (E (K q))
  let v : I × Sphere → ℂ := fun q => if q.1 = 0 then v₀ q else if q.1 = 1 then v₁ q else v₂ q
  have hv₀ : ContinuousOn v₀ C₀ := fun q hq =>
    (P192.planeValue_continuousAt (hf q.2 hq.2)).comp_continuousWithinAt
      (f := fun q : I × Sphere => E (f q.2))
      (E.continuous.comp (f.continuous.comp continuous_snd)).continuousWithinAt
  have hv₁ : ContinuousOn v₁ C₁ := fun q hq =>
    (P192.planeValue_continuousAt (hg q.2 hq.2)).comp_continuousWithinAt
      (f := fun q : I × Sphere => E (g q.2))
      (E.continuous.comp (g.continuous.comp continuous_snd)).continuousWithinAt
  have hsub : C₂ ⊆ Prod.snd ⁻¹' A := fun q hq => hA.frontier_subset hq
  have hv₂ : ContinuousOn v₂ C₂ := fun q hq =>
    (P192.planeValue_continuousAt (hk q.1 q.2 hq)).comp_continuousWithinAt
      (f := fun q : I × Sphere => E (K q))
      (E.continuous.comp_continuousOn (hK.mono hsub) q hq)
  have he₀ : EqOn v v₀ C₀ := fun q hq => by simp only [v, mem_singleton_iff.1 hq.1, ite_true]
  have he₁ : EqOn v v₁ C₁ := fun q hq => by
    simp only [v, mem_singleton_iff.1 hq.1, one_ne_zero, ite_false, ite_true]
  have he₂ : EqOn v v₂ C₂ := by
    intro q hq
    have hqa : q.2 ∈ A := hsub hq
    by_cases h0 : q.1 = 0
    · have he : K q = f q.2 := by simpa only [← h0] using hK0 q.2 hqa
      simp only [v, h0, ite_true, v₀, v₂, he]
    · by_cases h1 : q.1 = 1
      · have he : K q = g q.2 := by simpa only [← h1] using hK1 q.2 hqa
        simp only [v, h1, one_ne_zero, ite_false, ite_true, v₁, v₂, he]
      · simp only [v, h0, h1, ite_false]
  have hvc : ContinuousOn v C :=
    ((hv₀.congr he₀).union_of_isClosed (hv₁.congr he₁) hc₀ hc₁).union_of_isClosed
      (hv₂.congr he₂) (hc₀.union hc₁) hc₂
  obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq hc (⟨C.domRestrict v, hvc.domRestrict⟩ : C(C, ℂ))
  have hVe (q : I × Sphere) (hq : q ∈ C) : V q = v q :=
    congrArg (fun w : C(C, ℂ) => w ⟨q, hq⟩) hV
  let L : I × Sphere → Sphere := fun q => E.symm (OnePoint.some (V q))
  have hLc : Continuous L := E.symm.continuous.comp (OnePoint.continuous_coe.comp V.continuous)
  have hKL (q : I × Sphere) (hq : q.2 ∈ frontier A) : K q = L q := by
    dsimp [L]
    rw [hVe q (Or.inr hq), he₂ hq, show v₂ q = P192.planeValue (E (K q)) from rfl,
      P192.coe_planeValue (hk q.1 q.2 hq), E.symm_apply_apply]
  let H : I × Sphere → Sphere := fun q => if q.2 ∈ A then K q else L q
  have hH : Continuous H := by
    apply continuous_if
    · intro q hq
      exact hKL q (continuous_snd.frontier_preimage_subset A hq)
    · change ContinuousOn K (closure (Prod.snd ⁻¹' A))
      rwa [(hA.preimage continuous_snd).closure_eq]
    · exact hLc.continuousOn
  refine ⟨⟨⟨H, hH⟩, fun z => ?_, fun z => ?_⟩⟩
  · by_cases hz : z ∈ A
    · simp only [H, hz, ite_true, hK0 z hz]
    · have hzb : z ∈ B := subset_closure hz
      change (if z ∈ A then K (0, z) else L (0, z)) = f z
      rw [ite_eq_right hz]
      dsimp [L]
      rw [hVe (0, z) (Or.inl (Or.inl ⟨mem_singleton 0, hzb⟩)), he₀ ⟨mem_singleton 0, hzb⟩]
      rw [show v₀ (0, z) = P192.planeValue (E (f z)) from rfl,
        P192.coe_planeValue (hf z hzb), E.symm_apply_apply]
  · by_cases hz : z ∈ A
    · simp only [H, hz, ite_true, hK1 z hz]
    · have hzb : z ∈ B := subset_closure hz
      change (if z ∈ A then K (1, z) else L (1, z)) = g z
      rw [ite_eq_right hz]
      dsimp [L]
      rw [hVe (1, z) (Or.inl (Or.inr ⟨mem_singleton 1, hzb⟩)), he₁ ⟨mem_singleton 1, hzb⟩]
      rw [show v₁ (1, z) = P192.planeValue (E (g z)) from rfl,
        P192.coe_planeValue (hg z hzb), E.symm_apply_apply]

#print axioms homotopic_of_local
end CriticalFK.P495
