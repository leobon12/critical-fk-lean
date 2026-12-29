import CriticalFK.F01TwoChartExhaustion

/-! Actual nested disk charts, ready for the normal-family argument. -/

noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

structure DiskExhaustion (q : P.Space) (U : Set P.Space) where
  chart : ℕ → OpenPartialHomeomorph P.Space ℂ
  holomorphic : ∀ m, P.IsHolomorphicChart (chart m)
  target : ∀ m, (chart m).target = ball 0 1
  source_mono : Monotone (fun m => (chart m).source)
  base_mem : ∀ m, q ∈ (chart m).source
  base_zero : ∀ m, chart m q = 0
  cover : (⋃ m, (chart m).source) = U

theorem diskExhaustion_of_exteriors (S : P.Space ≃ₜ Sph)
    (c : OpenPartialHomeomorph P.Space ℂ) (hct : c.target = ball 0 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {q : P.Space} (hq : q ∉ c.source)
    (G : ℕ → P.Space → ℂ) (hG : ∀ m, P.ExteriorDiskMap c (exteriorRadius r m) q (G m)) :
    Nonempty (P.DiskExhaustion q {c.symm 0}ᶜ) := by
  let : T2Space P.Space := S.isEmbedding.t2Space
  have hop (m : ℕ) : IsOpen (chartExterior c (exteriorRadius r m)) := by
    apply chartExterior_open c
    rw [hct]
    exact closedBall_subset_ball ((exteriorRadius_le hr hr1 m).trans_lt hr1)
  let C (m : ℕ) := P.chartFromInjection S (hop m) (hG m).holomorphic.1 (hG m).bij_open.injOn
  have hCs (m : ℕ) : (C m).source = chartExterior c (exteriorRadius r m) := rfl
  refine ⟨{
    chart := C
    holomorphic := fun m => P.chartFromInjection_holomorphic S (hop m) (hG m).holomorphic (hG m).bij_open.injOn
    target := ?_
    source_mono := ?_
    base_mem := fun m => chartExterior_contains_outside c _ hq
    base_zero := fun m => (hG m).base
    cover := ?_
  }⟩
  · intro m
    exact (hG m).bij_open.image_eq
  · intro k m hkm
    exact chartExterior_antitone c (exteriorRadius_antitone hr hr1 hkm)
  · simpa only [hCs] using iUnion_chartExterior c hct hr hr1

theorem two_charts_diskExhaustion (S : P.Space ≃ₜ Sph)
    (c d : OpenPartialHomeomorph P.Space ℂ)
    (hc : P.IsHolomorphicChart c) (hd : P.IsHolomorphicChart d)
    (hct : c.target = ball 0 1) (hcover : c.source ∪ d.source = univ) :
    ∃ q : P.Space, Nonempty (P.DiskExhaustion q {c.symm 0}ᶜ) := by
  obtain ⟨r, q, G, hr, hr1, hq, hG⟩ := P.two_charts_exterior_exhaustion S c d hc hd hct hcover
  exact ⟨q, P.diskExhaustion_of_exteriors S c hct hr hr1 hq G hG⟩

end CriticalFK.F01.SidePairing
