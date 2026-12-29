import CriticalFK.P372Circuit
import CriticalFK.S18DefsData
import CriticalFK.I01DefsOrdinary

/-! P569: the exit distances of a safe witness are finite. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

theorem chart_eq : (prototypeChart.1 : Set ℂ) = ({0, 1} : Set ℂ)ᶜ := by
  change interior _ = _
  exact (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq

theorem chart_preconnected : IsPreconnected (univ : Set prototypeChart.1) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : (Subtype.val : prototypeChart.1 → ℂ) '' univ = ({0, 1} : Set ℂ)ᶜ := by
    rw [image_univ]; exact Subtype.range_coe.trans chart_eq
  refine (congrArg IsPreconnected h).mpr ?_
  exact ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected

theorem chart_noncompact : ¬ IsCompact (univ : Set prototypeChart.1) := by
  intro h
  have h1 := (h.image continuous_subtype_val).isBounded
  obtain ⟨R, hR⟩ := h1.subset_closedBall 0
  have h2 : ((|R| + 2 : ℝ) : ℂ) ∈ (prototypeChart.1 : Set ℂ) := by
    rw [chart_eq]
    have := abs_nonneg R
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · exact_mod_cast (by linarith : (0:ℝ) < |R| + 2).ne'
    · exact_mod_cast (by linarith : (1:ℝ) < |R| + 2).ne'
  have h3 := hR ⟨⟨_, h2⟩, mem_univ _, rfl⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  linarith [le_abs_self R]

theorem exit_finite {v : S18.Witness prototypeChart.1} (hs : v.Safe) {d : P02.Distance prototypeChart.1}
    (hd : P02.IsLocalLengthMetric d) {p : prototypeChart.1} (hp : p ∈ v.K) : v.exit d p < ∞ := by
  obtain ⟨-, hW, -, hUW, hK, hKU, -⟩ := hs
  have hKW : v.K ⊆ v.W := hKU.trans (subset_closure.trans hUW)
  have : LocallyConnectedSpace prototypeChart.1 := prototypeChart.1.isOpen.locallyConnectedSpace
  set A := connectedComponentIn v.W p
  have hA : IsOpen A := hW.connectedComponentIn
  have hpA : p ∈ A := mem_connectedComponentIn (hKW hp)
  obtain ⟨q, hq, hqK⟩ : ∃ q ∈ A, q ∉ v.K := by
    by_contra hn
    push Not at hn
    have hcl : IsClosed A := by
      refine isClosed_of_closure_subset ?_
      have h1 : closure A ⊆ v.W := (closure_minimal hn hK.isClosed).trans hKW
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hpA) h1
    have h2 : A = univ := by
      have := chart_preconnected
      have : PreconnectedSpace prototypeChart.1 := ⟨this⟩
      exact IsClopen.eq_univ ⟨hcl, hA⟩ ⟨p, hpA⟩
    exact chart_noncompact (hK.of_isClosed_subset isClosed_univ (h2 ▸ hn))
  obtain ⟨c, h0, h1, h2, h3⟩ := P372.exists_finite_curve hd hA isPreconnected_connectedComponentIn hpA hq
  refine lt_of_le_of_lt (iInf₂_le q ⟨connectedComponentIn_subset _ _ hq, hqK⟩) ?_
  exact lt_of_le_of_lt (iInf_le_of_le c (iInf_le_of_le h0 (iInf_le_of_le h1
    (iInf_le_of_le (fun t => connectedComponentIn_subset _ _ (h2 t)) le_rfl)))) h3

#print axioms exit_finite
end CriticalFK.P569
