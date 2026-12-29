import CriticalFK.P491ChildComparison

/-! Stability of small or unresolved loops under a chart and a small loop distance. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

def LoopSmall (ε : ℝ) (𝒦 : Set (Set ℂ)) (a : Loop) : Prop :=
  a.diameter < ε ∨ InsideOne ε 𝒦 a.trace

lemma inside_family_mono {𝒦 𝒦' : Set (Set ℂ)} (h : 𝒦 ⊆ 𝒦') {ε : ℝ} {S : Set Sphere} :
    InsideOne ε 𝒦 S → InsideOne ε 𝒦' S := by
  rintro ⟨K,hK,hs⟩
  exact ⟨K,h hK,hs⟩

lemma loopSmall_near {a b : Loop} {δ τ ε : ℝ} {𝒦 : Set (Set ℂ)}
    (hδ : 0 ≤ δ) (hbound : τ+2*δ ≤ ε) (hd : dLoop a b < δ)
    (hb : LoopSmall τ 𝒦 b) : LoopSmall ε 𝒦 a := by
  rcases hb with hsmall | hin
  · left
    have hh := (abs_le.mp (diameter_lipschitz a b)).2
    linarith
  · right
    obtain ⟨η,rfl⟩ := Quot.exists_rep a
    obtain ⟨ζ,rfl⟩ := Quot.exists_rep b
    change InsideOne τ 𝒦 (loopOf ζ).trace at hin
    change InsideOne ε 𝒦 (loopOf η).trace
    change dLoop (loopOf η) (loopOf ζ) < δ at hd
    rw [trace_loopOf] at hin ⊢
    exact LoopMatching.inside_mono (by linarith) (inside_of_loop_near η ζ hd hin)

lemma chart_loopSmall (φ : S07.ClosureMap) {τ : ℝ} (hτ : 0 < τ) :
    ∃ κ > 0, ∀ (𝒦 : Set (Set ℂ)), (∀ K ∈ 𝒦, K ⊆ closedBall 0 1) →
      ∀ (η : ParametrizedLoop) (hη : range η ⊆ closedDisc),
      LoopSmall κ 𝒦 (loopOf η) →
      LoopSmall τ ((fun K => ext φ '' K) '' 𝒦) (loopOf (chartTour φ η hη)) := by
  obtain ⟨κ,hκ,hκ'⟩ := chart_diameter_uniform φ hτ
  obtain ⟨ρ,hρ,hρ'⟩ := chart_inside_uniform φ hτ
  refine ⟨min κ ρ,lt_min hκ hρ,fun 𝒦 hK η hη hh => ?_⟩
  rcases hh with hh | hh
  · exact .inl (hκ' η hη (hh.trans_le (min_le_left _ _)))
  · right
    rw [trace_loopOf] at hh ⊢
    exact hρ' 𝒦 hK η hη (LoopMatching.inside_mono (min_le_right _ _) hh)

end CriticalFK.P491
