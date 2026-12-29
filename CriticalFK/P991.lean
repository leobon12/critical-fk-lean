import CriticalFK.P891Plan

/-! Borel regularity of the punctured closed-disk chart codes. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace CriticalFK.P991
open P891 S49

/-- The inclusion of the open punctured disk into the chart domain. -/
def ringInclusion : C(ring 0, chartDomain) :=
  ⟨fun z => ⟨z.val, Or.inl z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Restriction is continuous for the compact-open topology. -/
def restrictCode (f : ChartCode) : C(ring 0, ℂ) := f.comp ringInclusion

theorem continuous_restrictCode : Continuous restrictCode :=
  ContinuousMap.continuous_precomp ringInclusion

theorem ext_restrictCode (f : ChartCode) :
    EqOn (MoT.Pf.S23_T1.ext (restrictCode f)) (chart f) (ring 0) := by
  intro z hz
  rw [MoT.Pf.S23_T1.ext_coe (restrictCode f) ⟨z, hz⟩]
  exact (chart_coe f (ringInclusion ⟨z, hz⟩)).symm

/-- Holomorphy is closed, by restriction and locally uniform limits. -/
theorem isClosed_holomorphic :
    IsClosed {f : ChartCode | DifferentiableOn ℂ (chart f) (ring 0)} := by
  have h := (MoT.Pf.S23_T1.isClosed_differentiable (P615.isOpen_ring 0)).preimage
    continuous_restrictCode
  convert h using 1
  ext f
  exact (differentiableOn_congr (ext_restrictCode f)).symm

/-- A noninjective code has a collision on one compact part of the domain,
with the two arguments separated by a positive reciprocal integer. -/
theorem measurableSet_injective :
    MeasurableSet {f : ChartCode | Function.Injective f} := by
  let E : CompactExhaustion chartDomain := CompactExhaustion.choice chartDomain
  have hcl : ∀ n : ℕ, IsClosed {f : ChartCode | ∃ q ∈ (E n ×ˢ E n) ∩
      {q : chartDomain × chartDomain | 1 / ((n : ℝ) + 1) ≤ dist q.1 q.2},
      f q.1 = f q.2} := fun n => by
    refine MoT.Pf.S23_T1.isClosed_exists_mem
      (S := {p : (chartDomain × chartDomain) × ChartCode | p.2 p.1.1 = p.2 p.1.2})
      (((E.isCompact n).prod (E.isCompact n)).inter_right
        (isClosed_le continuous_const continuous_dist)) (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    · exact continuous_eval.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have heq : {f : ChartCode | Function.Injective f} =
      (⋃ n : ℕ, {f : ChartCode | ∃ q ∈ (E n ×ˢ E n) ∩
        {q : chartDomain × chartDomain | 1 / ((n : ℝ) + 1) ≤ dist q.1 q.2},
        f q.1 = f q.2})ᶜ := by
    ext f
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro h n ⟨⟨v, w⟩, ⟨_, hd⟩, hvw⟩
      have h0 : dist v w = 0 := by
        have he : v = w := h hvw
        rw [he, dist_self]
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (not_lt_of_ge (h0 ▸ hd)) hp
    · intro h v w hvw
      by_contra hne
      obtain ⟨n₁, hn₁⟩ := E.exists_mem v
      obtain ⟨n₂, hn₂⟩ := E.exists_mem w
      obtain ⟨n₃, hn₃⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      let n := max (max n₁ n₂) n₃
      refine h n ⟨(v, w), ⟨⟨E.subset
        (le_trans (le_max_left _ _) (le_max_left _ _)) hn₁,
        E.subset (le_trans (le_max_right _ _) (le_max_left _ _)) hn₂⟩, ?_⟩, hvw⟩
      exact (Nat.one_div_le_one_div (le_max_right _ _)).trans hn₃.le
  rw [heq]
  exact (MeasurableSet.iUnion fun n => (hcl n).measurableSet).compl

/-- The image guard is a countable intersection of compact-open conditions.
Only the interior is exhausted, so no boundary value is constrained. -/
theorem measurableSet_mapsTo :
    MeasurableSet {f : ChartCode | MapsTo (chart f) (ring 0) (ring 0)} := by
  let : LocallyCompactSpace (ring 0) := (P615.isOpen_ring 0).locallyCompactSpace
  let E : CompactExhaustion (ring 0) := CompactExhaustion.choice (ring 0)
  have hmo : ∀ n : ℕ,
      IsOpen {f : ChartCode | MapsTo (restrictCode f) (E n) (ring 0)} := fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (E.isCompact n) (P615.isOpen_ring 0)).preimage
      continuous_restrictCode
  have heq : {f : ChartCode | MapsTo (chart f) (ring 0) (ring 0)} =
      ⋂ n : ℕ, {f : ChartCode | MapsTo (restrictCode f) (E n) (ring 0)} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hf n z _
      change f (ringInclusion z) ∈ ring 0
      rw [← chart_coe f (ringInclusion z)]
      exact hf z.property
    · intro hf z hz
      obtain ⟨n, hn⟩ := E.exists_mem ⟨z, hz⟩
      have h := hf n hn
      change f (ringInclusion ⟨z, hz⟩) ∈ ring 0 at h
      rwa [← chart_coe f (ringInclusion ⟨z, hz⟩)] at h
  rw [heq]
  exact MeasurableSet.iInter fun n => (hmo n).measurableSet

/-- Borel regularity of all three defining conditions of a good chart. -/
theorem Gap1_of : CriticalFK.P891.Gap1 :=
  isClosed_holomorphic.measurableSet.inter
    (measurableSet_injective.inter measurableSet_mapsTo)

end CriticalFK.P991

#print axioms CriticalFK.P991.Gap1_of
