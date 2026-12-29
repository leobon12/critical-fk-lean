import CriticalFK.P201Cells
import CriticalFK.P201FillTopo
import InteractingSLE.Foundations.Complex.Kernel

/-! P201: every cell of a regular layer of a bounded window is a simply connected domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- A component of a bounded open set with connected complement has a connected complement. -/
theorem cel_compl {W : Window} (hW : Bornology.IsBounded (W : Set ℂ)) (hc : IsConnected (W : Set ℂ)ᶜ)
    (n : ℕ) : IsConnected (cel W n : Set ℂ)ᶜ := by
  have hsub : (W : Set ℂ)ᶜ ⊆ (cel W n : Set ℂ)ᶜ := compl_subset_compl.2 (cel_le W n)
  obtain ⟨t, ht⟩ := hc.nonempty
  refine ⟨⟨t, hsub ht⟩, ?_⟩
  refine isPreconnected_of_forall t fun b hb => ?_
  by_cases hbW : b ∈ W
  · set V := cel W (ix W b)
    have hbV : b ∈ V := mem_cel_ix hbW
    have hVp : IsPreconnected (V : Set ℂ) := by
      show IsPreconnected (cel W (ix W b) : Set ℂ)
      rw [cel_idx (ix_spec hbW).1]; exact isPreconnected_connectedComponentIn
    have hne : ix W b ≠ n := fun h => hb (h ▸ mem_cel_ix hbW)
    have hfr : (frontier (V : Set ℂ)).Nonempty := by
      refine nonempty_frontier_iff.2 ⟨⟨b, hbV⟩, fun h => ?_⟩
      have h1 : Bornology.IsBounded (V : Set ℂ) := hW.subset (cel_le _ _)
      rw [h] at h1
      exact NormedSpace.unbounded_univ ℝ ℂ h1
    obtain ⟨c, hc1⟩ := hfr
    have hcW : c ∉ W := cel_frontier hc1.1 fun h =>
      hc1.2 (mem_interior_iff_mem_nhds.2 (V.isOpen.mem_nhds h))
    refine ⟨closure (V : Set ℂ) ∪ (W : Set ℂ)ᶜ, union_subset ?_ hsub, Or.inr ht,
      Or.inl (subset_closure hbV), ?_⟩
    · intro z hz hz'
      obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 hz _ (cel W n).isOpen hz'
      exact hne ((mem_cel.1 h2).2.1.symm.trans (mem_cel.1 h1).2.1)
    · exact IsPreconnected.union c hc1.1 hcW hVp.closure hc.isPreconnected
  · exact ⟨_, hsub, ht, hbW, hc.isPreconnected⟩

/-- Riemann maps in the words of the blueprint. -/
theorem uniformize {V : Window} (hb : Bornology.IsBounded (V : Set ℂ)) (hc : IsConnected (V : Set ℂ))
    (hco : IsConnected (V : Set ℂ)ᶜ) : ∃ f, IsUniformization f disc (onSphere V) := by
  have hne : (V : Set ℂ) ≠ univ := fun h => by
    rw [h] at hb; exact NormedSpace.unbounded_univ ℝ ℂ hb
  have hcu : ¬ Bornology.IsBounded (V : Set ℂ)ᶜ := fun h => by
    have := hb.union h
    rw [union_compl_self] at this
    exact NormedSpace.unbounded_univ ℝ ℂ this
  have hs : IsSimplyConnected (V : Set ℂ) :=
    InteractingSLE.isSimplyConnected_of_forall_not_isBounded V.isOpen hc fun b hb' h =>
      hcu (h.subset (hco.isPreconnected.subset_connectedComponentIn hb' Subset.rfl))
  obtain ⟨z, hz⟩ := hc.nonempty
  obtain ⟨f, hf, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto V.isOpen hc hs hne hz
  have hD : disc = pt '' Metric.ball (0 : ℂ) 1 := rfl
  have hopen : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  refine ⟨atInfinity f, ⟨hopen.isOpenMap _ Metric.isOpen_ball,
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image _ hopen.continuous.continuousOn⟩,
    ⟨hopen.isOpenMap _ V.isOpen, hc.image _ hopen.continuous.continuousOn⟩, ?_, ?_, ?_⟩
  · rw [hD]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨f w, hf.2.mapsTo hw, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩ h
      have : f w = f v := hopen.injective h
      rw [hf.2.injOn hw hv this]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hf.2.surjOn hy
      exact ⟨pt w, ⟨w, hw, rfl⟩, rfl⟩
  · rw [hD]
    rintro _ ⟨w, hw, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [hopen.continuousAt_iff.symm]
    exact hopen.continuous.continuousAt.comp
      (hf.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw))
  · rintro w ⟨v, hv, hvw⟩ -
    have e : v = w := hopen.injective hvw
    subst e
    exact hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds hv)

/-- **Every cell of a regular layer is a simply connected bounded domain.** -/
theorem cell_dirichlet {U : Window} (hU : Bornology.IsBounded (points U)) {A : Layer} (hA : Reg U A)
    {n : ℕ} (hn : idx (off U A) n) :
    (∃ f, IsUniformization f disc (onSphere (cel (off U A) n))) ∧
      Bornology.IsBounded (points (cel (off U A) n)) := by
  have hb : Bornology.IsBounded (off U A : Set ℂ) := hU.subset (off_le _ _)
  have h1 : (off U A : Set ℂ)ᶜ = A.trace ∪ (points U)ᶜ := by
    ext z
    show ¬ (z ∈ points U ∧ z ∉ A.trace) ↔ z ∈ A.trace ∨ ¬ z ∈ points U
    tauto
  have hb' : Bornology.IsBounded (cel (off U A) n : Set ℂ) := hb.subset (cel_le _ _)
  refine ⟨uniformize hb' ?_ (cel_compl hb (by rw [h1]; exact hA.2.2.2) n), hb'⟩
  rw [cel_idx hn]
  exact isConnected_connectedComponentIn_iff.2 hn.1

end CriticalFK.P201
