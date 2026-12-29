import CriticalFK.P1014Plan
import CriticalFK.P1019Lattice
import CriticalFK.S02StatementsFinal

/-! Nonemptiness and the physical same-parity height lattice. No use of
the arbitrary-phase unequal-height STAR premise is made here. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1080
open S10 P801

theorem occurs_of_unmarked_ne_empty {S : WallSystem}
    (h : unmarked S ≠ ST3.emptyCollection) : ∃ W, Occurs S W := by
  by_contra hn
  have he : S = fun _ => none := by
    funext n
    cases hs : S n with
    | none => rfl
    | some W => exact (hn ⟨W, n, hs⟩).elim
  exact h (he ▸ P203.empty_unmarked)

theorem ae_nonempty_of_loop_marginal {Q : Measure WallSample}
    {ν : Measure ST3.LoopCollection}
    (hm : Measurable (fun x : WallSample => unmarked x.2))
    (he : Q.map (fun x => unmarked x.2) = ν)
    (hn : ∀ᵐ Γ ∂ν, Nonempty (ST3.Occurrence Γ)) :
    ∀ᵐ x ∂Q, ∃ W, Occurs x.2 W := by
  rw [← he] at hn
  filter_upwards [ae_of_ae_map hm.aemeasurable hn] with x hx
  exact occurs_of_unmarked_ne_empty ((P38.occurrence_nonempty_iff _).1 hx)

theorem preliminary43_nonempty (hW : S43.WholePlane) {p : Bool}
    {Q : Measure WallSample} (hQ : P203.PreliminaryCoupling43 p Q) :
    ∀ᵐ x ∂Q, ∃ W, Occurs x.2 W := by
  obtain ⟨ν, hν, he⟩ := hQ.2.2.2.2.1
  exact ae_nonempty_of_loop_marginal hQ.2.2.2.1 he (hW.2 ν hν).2.2

/-- The earlier named sphere-law statement supplies nonemptiness for
the old predicate without identifying it with the S43 predicate. -/
theorem preliminary_nonempty (hC : S02.CLE4SphereLaw) {p : Bool}
    {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    ∀ᵐ x ∂Q, ∃ W, Occurs x.2 W := by
  obtain ⟨ν, hν, he⟩ := hQ.2.2.2.2.1
  have hn : ∀ᵐ Γ ∂(ST3.cle4Law : Measure ST3.LoopCollection),
      Nonempty (ST3.Occurrence Γ) := by
    simp only [P38.occurrence_nonempty_iff]
    exact measure_eq_zero_iff_ae_notMem.1 hC.2.2.2.2
  rw [hC.2.1 ν hν] at he
  exact ae_nonempty_of_loop_marginal hQ.2.2.2.1 he hn

theorem product_nonempty {Q R : Measure WallSample}
    (K L : Kernel AuxiliaryField WallSystem) [IsMarkovKernel K] [IsMarkovKernel L]
    (heK : auxiliaryLaw.compProd K = Q) (heL : auxiliaryLaw.compProd L = R)
    (hQ : ∀ᵐ x ∂Q, ∃ W, Occurs x.2 W)
    (hR : ∀ᵐ x ∂ R, ∃ W, Occurs x.2 W) :
    ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L),
      (∃ W, Occurs x.2.1 W) ∧ (∃ V, Occurs x.2.2 V) := by
  rw [← heK] at hQ
  rw [← heL] at hR
  exact (P206.ae_conditional_product_left (η := L) hQ).and
    (P206.ae_conditional_product_right (κ := K) hR)

/-- Equal residue parity gives an even integer difference. -/
theorem wall_level_difference {p : Bool} {W V : S10.Wall}
    (hW : WallParity p W) (hV : WallParity p V) :
    ∃ n : ℤ, W.level - V.level = 2 * n := by
  refine ⟨W.level / 2 - V.level / 2, ?_⟩
  unfold WallParity at hW hV
  omega

theorem side_mean_difference {p : Bool} {h : PlaneField} {W V : S10.Wall}
    (hW : WallParity p W) (hV : WallParity p V)
    (hlW : IsActualLevel h W (actualLevel h W))
    (hlV : IsActualLevel h V (actualLevel h V)) (s t : Side) :
    ∃ n : ℤ, realSideMean h W s - realSideMean h V t =
      (n : ℝ) * (2 * heightGap) := by
  obtain ⟨n, hn⟩ := wall_level_difference hW hV
  obtain ⟨i, hi⟩ := hlW.1
  obtain ⟨j, hj⟩ := hlV.1
  have he : (W.level : ℝ) - (V.level : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast hn
  have hem := congrArg (fun x : ℝ => x * heightGap) he
  cases s <;> cases t
  · refine ⟨n + 2 * (i - j), ?_⟩
    simp only [realSideMean, sideHeight, Side.sign, hi, hj, integerHeight,
      commonPeriod, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub]
    nlinarith only [hem]
  · refine ⟨n + 2 * (i - j) - 1, ?_⟩
    simp only [realSideMean, sideHeight, Side.sign, hi, hj, integerHeight,
      commonPeriod, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_one]
    nlinarith only [hem]
  · refine ⟨n + 2 * (i - j) + 1, ?_⟩
    simp only [realSideMean, sideHeight, Side.sign, hi, hj, integerHeight,
      commonPeriod, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_one]
    nlinarith only [hem]
  · refine ⟨n + 2 * (i - j), ?_⟩
    simp only [realSideMean, sideHeight, Side.sign, hi, hj, integerHeight,
      commonPeriod, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub]
    nlinarith only [hem]

theorem side_mean_gap {p : Bool} {h : PlaneField} {S T : WallSystem}
    (hvS : ValidSystem p S) (hvT : ValidSystem p T)
    (hgS : SphericalHierarchy h S) (hgT : SphericalHierarchy h T)
    {W V : S10.Wall} (hW : Occurs S W) (hV : Occurs T V) (s t : Side)
    (hne : realSideMean h W s ≠ realSideMean h V t) :
    2 * heightGap ≤ |realSideMean h W s - realSideMean h V t| :=
  P1019.height_gap_of_multiple
    (side_mean_difference (hvS.1 W hW).2.1 (hvT.1 V hV).2.1
      (hgS.1 W hW) (hgT.1 V hV) s t) hne

end CriticalFK.P1080
