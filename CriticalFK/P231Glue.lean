import CriticalFK.P231Cut
import CriticalFK.P100Cov

/-! P231: the parts of `P231Cut.lean` give C6.15-future. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11
open S04 (DiskAut autMap)

theorem internal_mono {C D : UnroutedCaller} {U : Set ℂ} (h : InternalCaller C U)
    (hs : points D.node.domain ⊆ points C.node.domain) : InternalCaller D U :=
  (closure_mono hs).trans h

/-- Equal physical marks are marks which correspond under the automorphism. -/
theorem mark_eq {f g : ℂ → Sph} {A : DiskAut} (h : ChartsVia A f g)
    (hf : InjOn f (closure IGBlueprint.D)) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (e : f x = g y) : autMap A y = x := by
  have hc : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := P112.closureD
  have hA : ‖autMap A y‖ ≤ 1 := P100.aut_le A hy
  refine hf ?_ ?_ ?_
  · rw [hc]; exact mem_closedBall_zero_iff.2 hA
  · rw [hc]; exact mem_closedBall_zero_iff.2 hx
  · rw [← h.2.2 y (mem_closedBall_zero_iff.2 hy), e]

theorem C6_15_future_of_parts (h1 : CommonCallers) (h2 : CommonCharts) (h3 : CallerInputs)
    (h4 : BranchEquivariance) (h5 : TreeEquivariance) : S11.C6_15_future := by
  intro d hd K U p q P hP Q hQ hPQ
  choose Gb mb fb nb eb using h4
  choose Gt mt ft nt et using h5
  have back : ∀ {R : ComparisonBase → Prop}, (∀ᵐ b ∂P, R b) → ∀ᵐ w ∂Q, R w.1 := by
    intro R hR
    rw [← hPQ.1] at hR
    exact ae_of_ae_map measurable_fst.aemeasurable hR
  have i1 : ∀ᵐ w ∂Q, ∀ k : ℤ, ∀ s n, Present d w.1 s n →
      (slotCaller d w.1 s n).node.mean * S10.heightGap = k * S10.heightGap →
      ((((w.1.quantum s n).disk, (w.2 s n).1), unitScalar d w.1 s n) :
        S05.D × Fld dWin) ∈ Gt (k * S10.heightGap) :=
    ae_all_iff.2 fun k => (h3 d K U p q P hP Q hQ hPQ _).1 _ (mt _) (ft _)
  have i2 : ∀ᵐ w ∂Q, ∀ k : ℤ, ∀ s n j, Present d w.1 s n →
      (slotCaller d w.1 s n).node.mean * S10.heightGap = k * S10.heightGap →
      (((((w.1.quantum s n).disk, (w.2 s n).1), (w.2 s n).2 j), unitScalar d w.1 s n) :
        S05.MarkedD × Fld dWin) ∈ Gb (k * S10.heightGap) :=
    ae_all_iff.2 fun k => (h3 d K U p q P hP Q hQ hPQ _).2 _ (mb _) (fb _)
  filter_upwards [back (h1 d hd K U p q P hP), back (h2 d hd K U p q P hP),
    back hP.2.2.2.1, i1, i2] with w w1 w2 w3 w4 w5 V hV
  constructor
  · intro s n r m hs hr hi he i hsi hsub hdes
    obtain ⟨k, hrk, hk⟩ := w1.2 s n r m hs hr hi he i hsi hsub hdes
    have hii := internal_mono hi hsub
    obtain ⟨hx, hy⟩ := hV.2 s i r k hsi hrk hii hk
    refine ⟨k, hrk, hk, hx, hy, fun j l ht => ?_⟩
    obtain ⟨A, hA, hM⟩ := w2 s i r k hsi hrk hii hk
    obtain ⟨a, ha⟩ := w1.1 s i hsi
    have ga := w5 a s i j hsi (by rw [ha])
    have gb := w5 a r k l hrk (by rw [← hk.2.1, ha])
    have hf := (w3.2.2 s i hsi).2.1
    have na := nb _ _ ga
    have nb' := nb _ _ gb
    unfold fullBranch
    rw [← hk.2.1, ha]
    exact eb _ _ ga _ gb A (hM _ _) (mark_eq hA hf na.1 nb'.1 hx)
      (mark_eq hA hf na.2 nb'.2 ht) _ _ hA
  · have key : ∀ s n r m, Present d w.1 s n → Present d w.1 r m →
        InternalCaller (slotCaller d w.1 s n) (points U) →
        SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 r m) →
        sourcePoint w s n = sourcePoint w r m →
        ∀ᵐ u ∂S07.freshTreeUniforms, callerFuture d w s n u = callerFuture d w r m u := by
      intro s n r m hs hr hi he hx
      obtain ⟨A, hA, hM⟩ := w2 s n r m hs hr hi he
      obtain ⟨a, ha⟩ := w1.1 s n hs
      have ga := w4 a s n hs (by rw [ha])
      have gb := w4 a r m hr (by rw [← he.2.1, ha])
      filter_upwards [et _ _ ga _ gb A (hM _ _)
        (mark_eq hA (w3.2.2 s n hs).2.1 (nt _ _ ga) (nt _ _ gb) hx) _ _ hA] with u hu
      funext v
      unfold callerFuture
      rw [← he.2.1, ha]
      exact hu v
    simp only [SharedInternalFutures, ae_all_iff, eventually_imp_distrib_left]
    exact key

end CriticalFK.P231
