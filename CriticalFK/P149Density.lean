import CriticalFK.P149NowhereDense

/-! Density of the regular source pieces. Only the source sphere and the
three injectivity clauses of L5.5b are used; no physical-map regularity or
physical skeleton dimension is assumed. -/

noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P149
open S07

theorem boundaryImage_interior {v : CornerPath} {A : AuxiliaryModel v}
    (hT : TangentConfiguration v A)
    (e : AuxiliaryQuotient v A ≃ₜ AuxiliarySphere)
    (hout : InjOn (auxiliaryProjection v A ∘ OnePoint.some) (sphere (0 : ℂ) 1))
    (hdiam : InjOn (auxiliaryProjection v A ∘ OnePoint.some ∘ diameterPoint v)
      (Icc 0 v.1.toNNReal))
    (hdisk : ∀ n, InjOn (auxiliaryProjection v A ∘ OnePoint.some)
      (frontier (tangentDisk v A n))) (n : ℕ) :
    interior (boundaryImage v A n) = ∅ := by
  suffices he : interior (e '' boundaryImage v A n) = ∅ by
    rw [← e.image_interior] at he
    exact image_eq_empty.mp he
  let f : ℂ → AuxiliarySphere := e ∘ auxiliaryProjection v A ∘ OnePoint.some
  have hf : Continuous f := e.continuous.comp
    ((auxiliaryProjection_continuous v A).comp OnePoint.continuous_coe)
  change interior (e '' (auxiliaryProjection v A ''
    (OnePoint.some '' boundaryPiece v A n))) = ∅
  rw [image_image, image_image]
  change interior (f '' boundaryPiece v A n) = ∅
  rcases n with _ | _ | n
  · exact circle_image_interior zero_lt_one hf.continuousOn
      (fun _ hx _ hy hxy => hout hx hy (e.injective hxy))
  · change interior (f '' (diameterPoint v '' Icc 0 v.1.toNNReal)) = ∅
    rw [← image_comp]
    have hc : Continuous (diameterPoint v) := by
      unfold diameterPoint
      fun_prop
    apply compact_real_image_interior isCompact_Icc (hf.comp hc).continuousOn
      (fun _ hx _ hy hxy => hdiam hx hy (e.injective hxy))
      (fun t : NNReal => (t : ℝ)) NNReal.continuous_coe.continuousOn
    exact NNReal.coe_injective.injOn
  · change interior (f '' frontier (tangentDisk v A n)) = ∅
    cases hj : jumpEnumeration v n with
    | none => simp [tangentDisk, hj]
    | some j =>
      have hr := (hT.1 n j hj).1
      have hbd : frontier (tangentDisk v A n) =
          sphere (tangentCenter v A n) (A.radius n) := by
        simp only [tangentDisk, hj, Option.isSome_some, ↓reduceIte]
        exact frontier_closedBall _ hr.ne'
      rw [hbd]
      apply circle_image_interior hr hf.continuousOn
      intro x hx y hy he
      apply hdisk n (hbd ▸ hx) (hbd ▸ hy)
      exact e.injective he

/-- Baire's theorem applied to the embedded source boundary pieces proves
the density required by the regular-fiber theorem. -/
theorem regularImage_dense {v : CornerPath} {A : AuxiliaryModel v}
    (hT : TangentConfiguration v A) (hM : MooreDecomposition v A)
    (e : AuxiliaryQuotient v A ≃ₜ AuxiliarySphere)
    (hout : InjOn (auxiliaryProjection v A ∘ OnePoint.some) (sphere (0 : ℂ) 1))
    (hdiam : InjOn (auxiliaryProjection v A ∘ OnePoint.some ∘ diameterPoint v)
      (Icc 0 v.1.toNNReal))
    (hdisk : ∀ n, InjOn (auxiliaryProjection v A ∘ OnePoint.some)
      (frontier (tangentDisk v A n))) : Dense (regularImage v A) := by
  letI : T2Space (AuxiliaryQuotient v A) := e.symm.t2Space
  letI : BaireSpace (AuxiliaryQuotient v A) := e.symm.baireSpace
  have hD : Dense (⋂ n, (boundaryImage v A n)ᶜ) :=
    dense_iInter_of_isOpen (fun n => (boundaryImage_isClosed v A n).isOpen_compl)
      (fun n => interior_eq_empty_iff_dense_compl.mp
        (boundaryImage_interior hT e hout hdiam hdisk n))
  apply hD.mono
  intro x hx
  by_contra hn
  obtain ⟨n, hnx⟩ := mem_iUnion.mp (nonregular_covered hM hn)
  exact mem_iInter.mp hx n hnx

end CriticalFK.P149
