import CriticalFK.P225LocConn
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane

/-! The lift of a path to the closed half-plane, and the target component read there. -/
noncomputable section
open Set Topology Filter IGBlueprint
namespace CriticalFK.P225
open S11

theorem lift_exists {f : SphereMap} {Ω : Region} (hf : Extended f half Ω) {p : ℝ → Sph}
    {I : Set ℝ} (hp : ContinuousOn p I) (hcl : ∀ t ∈ I, p t ∈ closure Ω)
    (hloc : ∀ t ∈ I, LocConn Ω (p t)) :
    ∃ Γ : ℝ → Sph, ContinuousOn Γ I ∧ ∀ t ∈ I, Γ t ∈ closure half ∧ f (Γ t) = p t ∧
      Tendsto (InverseOn f half) (𝓝[Ω] (p t)) (𝓝 (Γ t)) := by
  have h : ∀ t ∈ I, ∃ y ∈ closure half, f y = p t ∧
      Tendsto (InverseOn f half) (𝓝[Ω] (p t)) (𝓝 y) := fun t ht =>
    inverse_limit hf (hcl t ht) (hloc t ht)
  refine ⟨fun t => extendFrom Ω (InverseOn f half) (p t), ?_, ?_⟩
  · have h1 : ContinuousOn (extendFrom Ω (InverseOn f half)) (p '' I) := by
      refine continuousOn_extendFrom ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩; exact hcl t ht
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨y, -, -, hy⟩ := h t ht
        exact ⟨y, hy⟩
    exact h1.comp hp (mapsTo_image p I)
  · intro t ht
    obtain ⟨y, h1, h2, h3⟩ := h t ht
    have e : extendFrom Ω (InverseOn f half) (p t) = y := extendFrom_eq (hcl t ht) h3
    simp only [e]
    exact ⟨h1, h2, h3⟩

/-- The target component, read in its chart, lies in the unbounded domain. -/
theorem component_lift {W : Window} {f : SphereMap} (hf : Extended f half (onSphere W))
    {a : DirectedPortion} {K : Set ℂ} (hK : IsClosed K) (hKa : ∀ z ∈ K, f (pt z) ∈ a.trace)
    {x : Sph} (hx : x ∈ targetComponent W f a) :
    InverseOn f half x ∈ pt '' (QuantumZipper.H \ InteractingSLE.fillH K) := by
  obtain ⟨N, hN⟩ := mem_iUnion.1 hx
  let F := onSphere W \ a.trace
  let y : ℕ → Sph := fun n => f (pt ((n + 1 : ℕ) * Complex.I))
  have hN' : ∀ n ≥ N, x ∈ connectedComponentIn F (y n) := fun n hn =>
    mem_iInter₂.1 hN n hn
  let C := connectedComponentIn F x
  have hyC : ∀ n ≥ N, y n ∈ C := by
    intro n hn
    have h1 := hN' n hn
    have h2 : y n ∈ F := connectedComponentIn_nonempty_iff.1 ⟨x, h1⟩
    show y n ∈ connectedComponentIn F x
    rw [← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn h2
  have hxC : x ∈ C := mem_connectedComponentIn (connectedComponentIn_subset _ _ (hN' N le_rfl))
  have hCF : C ⊆ F := connectedComponentIn_subset _ _
  let L := InverseOn f half
  have hinv : ∀ c ∈ C, L c ∈ half ∧ f (L c) = c := fun c hc =>
    MoT.Items.Sup.inv_mem hf (hCF hc).1
  have hLC : IsPreconnected (L '' C) := isPreconnected_connectedComponentIn.image _
    ((MoT.Items.Sup.inv_cont hf).mono fun c hc => (hCF hc).1)
  let X : Set ℂ := pt ⁻¹' (L '' C)
  have hXe : pt '' X = L '' C := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨z, -, hz⟩ := (hinv c hc).1
    exact ⟨z, hz⟩
  have hXp : IsPreconnected X := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
    exact hXe ▸ hLC
  have hIH : ∀ n : ℕ, pt ((n + 1 : ℕ) * Complex.I) ∈ half := fun n =>
    ⟨_, show 0 < (((n + 1 : ℕ) : ℂ) * Complex.I).im by simp; positivity, rfl⟩
  have hXu : ¬ Bornology.IsBounded X := by
    intro hb
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hm : ((max n N + 1 : ℕ) : ℂ) * Complex.I ∈ X := by
      refine ⟨y (max n N), hyC _ (le_max_right _ _), ?_⟩
      have h1 := hinv _ (hyC _ (le_max_right n N))
      exact hf.1.2.2.1.injOn h1.1 (hIH _) h1.2
    have h2 := hR _ hm
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast] at h2
    have h3 : (n : ℝ) ≤ ((max n N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (le_max_left n N).trans (Nat.le_succ _)
    linarith
  have hXK : X ⊆ QuantumZipper.H \ K := by
    rintro w ⟨c, hc, hw⟩
    have h1 := hinv c hc
    rw [show L c = pt w from hw] at h1
    refine ⟨?_, fun hwK => (hCF hc).2 (h1.2 ▸ hKa w hwK)⟩
    obtain ⟨z, hz, e⟩ := h1.1
    exact OnePoint.coe_injective e ▸ hz
  have h := InteractingSLE.HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded hK hXp hXu hXK
  have hxX : L x ∈ pt '' X := hXe ▸ mem_image_of_mem L hxC
  exact image_mono h hxX

end CriticalFK.P225
