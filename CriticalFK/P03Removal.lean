import CriticalFK.P03PathPieces

noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

theorem avoid_finite {X : Type*} [MetricSpace X] (F : Set X) (hF : F.Finite)
    (hloop : ∀ p ∈ F, HasShortSeparatingLoops p)
    {x y : X} (hx : x ∉ F) (hy : y ∉ F) (γ : Path x y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : Path x y, (∀ t, δ t ∉ F) ∧
      pathLength δ ≤ pathLength γ + ENNReal.ofReal ε := by
  classical
  induction F, hF using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨γ, by simp, le_add_of_nonneg_right bot_le⟩
  | @insert p F hp hF ih =>
    have hxF : x ∉ F := fun h => hx (mem_insert_of_mem p h)
    have hyF : y ∉ F := fun h => hy (mem_insert_of_mem p h)
    obtain ⟨δ, hδ, hlen⟩ := ih (fun q hq => hloop q (mem_insert_of_mem p hq))
      hxF hyF (ε / 2) (by positivity)
    let U : Set X := (insert x (insert y F))ᶜ
    have hpU : p ∈ U := by
      simp only [U, mem_compl_iff, mem_insert_iff, not_or]
      exact ⟨fun h => hx (by simp [← h]), fun h => hy (by simp [← h]), hp⟩
    have hU : U ∈ 𝓝 p := ((hF.insert y).insert x).isClosed.isOpen_compl.mem_nhds hpU
    obtain ⟨z, β, hβU, hβlen, hsep⟩ := hloop p (mem_insert p F) U hU
      (ε / 2) (by positivity)
    have hβ : range β ⊆ (insert p F)ᶜ := by
      intro q hq
      obtain ⟨hUq, hqp⟩ := hβU hq
      simp only [mem_compl_iff, mem_insert_iff] at hUq ⊢
      exact fun h => h.elim hqp (fun hFq => hUq (Or.inr (Or.inr hFq)))
    obtain ⟨η, hη, hηlen⟩ := bypass_one δ β F hδ hβ
      (hsep x (by simp [U])) (hsep y (by simp [U]))
    refine ⟨η, hη, hηlen.trans ?_⟩
    calc
      pathLength δ + pathLength β ≤
          (pathLength γ + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) :=
        add_le_add hlen hβlen.le
      _ = pathLength γ + ENNReal.ofReal ε := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

theorem finite_removal {X : Type*} [MetricSpace X]
    (hX : IsLengthSpace X) (F : Set X) (hF : F.Finite)
    (hloop : ∀ p ∈ F, HasShortSeparatingLoops p)
    {x y : X} (hx : x ∉ F) (hy : y ∉ F) :
    internalEDist Fᶜ x y = edist x y := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    (edist_le_internalEDist _ x y)
  have he : 0 < (ε : ℝ) / 2 := by positivity
  obtain ⟨γ, hγ⟩ := hX x y ((ε : ℝ) / 2) he
  obtain ⟨δ, hδ, hlen⟩ := avoid_finite F hF hloop hx hy γ ((ε : ℝ) / 2) he
  refine (internalEDist_le_pathLength δ hδ).trans (hlen.trans ?_)
  calc
    pathLength γ + ENNReal.ofReal ((ε : ℝ) / 2) ≤
        (edist x y + ENNReal.ofReal ((ε : ℝ) / 2)) + ENNReal.ofReal ((ε : ℝ) / 2) :=
      add_le_add hγ le_rfl
    _ = edist x y + ε := by
      rw [add_assoc, ← ENNReal.ofReal_add he.le he.le,
        add_halves, ENNReal.ofReal_coe_nnreal]

end CriticalFK.P03
