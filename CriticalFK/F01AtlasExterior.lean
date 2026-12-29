import CriticalFK.F01AtlasReflection
import CriticalFK.F01TwoChartExhaustion

/-! The analytic construction on a complete complex atlas. -/
noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph pt)
namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (A : ComplexAtlas X)
include A


structure ExteriorDiskMap (c : OpenPartialHomeomorph X ℂ) (r : ℝ)
    (q : X) (G : X → ℂ) : Prop where
  continuous_closed : ContinuousOn G (chartClosedExterior c r)
  holomorphic : A.IsHolomorphicOn G (chartExterior c r)
  bij_closed : BijOn G (chartClosedExterior c r) (closedBall 0 1)
  bij_open : BijOn G (chartExterior c r) (ball 0 1)
  base : G q = 0

theorem exists_exteriorDiskMap_of_chart (S : X ≃ₜ Sph)
    (c d : OpenPartialHomeomorph X ℂ)
    (hct : c.target = ball 0 1) (hd : A.IsHolomorphicChart d)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hsub : chartClosedExterior c r ⊆ d.source) (q : X) (hq : q ∈ chartExterior c r) :
    ∃ G : X → ℂ, A.ExteriorDiskMap c r q G := by
  obtain ⟨E, hEB, hEK⟩ := exists_exterior_model S c hct hr hr1
  let v : ℂ → ℂ := fun z => d (E (pt z))
  have hKmap {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : E (pt z) ∈ chartClosedExterior c r :=
    hEK ▸ mem_image_of_mem E (mem_image_of_mem pt hz)
  have hvc : ContinuousOn v (closedBall 0 1) :=
    d.continuousOn.comp (E.continuous.comp OnePoint.continuous_coe).continuousOn
      (fun _ hz => hsub (hKmap hz))
  have hvi : InjOn v (closedBall 0 1) := by
    intro z hz w hw he
    exact OnePoint.coe_injective (E.injective (d.injOn (hsub (hKmap hz)) (hsub (hKmap hw)) he))
  have hvB : v '' ball (0 : ℂ) 1 = d '' chartExterior c r := by
    calc
      _ = d '' (E '' (pt '' ball (0 : ℂ) 1)) := by simp only [image_image]; rfl
      _ = _ := by rw [hEB]
  have hvK : v '' closedBall (0 : ℂ) 1 = d '' chartClosedExterior c r := by
    calc
      _ = d '' (E '' (pt '' closedBall (0 : ℂ) 1)) := by simp only [image_image]; rfl
      _ = _ := by rw [hEK]
  have hp : d q ∈ v '' ball (0 : ℂ) 1 := hvB.symm ▸ mem_image_of_mem d hq
  obtain ⟨ψ, hψc, hψK, hψd, hψB, hψ0⟩ := exists_inverse_disk_map_for_embedding hvc hvi hp
  have hV : IsOpen (v '' ball (0 : ℂ) 1) := IGBlueprint.Lib.N11_4Tfr.isOpen_image isOpen_ball
    (hvc.mono ball_subset_closedBall) (hvi.mono ball_subset_closedBall)
  have hdK : BijOn d (chartClosedExterior c r) (v '' closedBall (0 : ℂ) 1) := by
    rw [hvK]
    exact ⟨mapsTo_image _ _, d.injOn.mono hsub, surjOn_image _ _⟩
  have hdB : BijOn d (chartExterior c r) (v '' ball (0 : ℂ) 1) := by
    rw [hvB]
    exact ⟨mapsTo_image _ _, d.injOn.mono ((chartExterior_subset_closedExterior c r).trans hsub),
      surjOn_image _ _⟩
  refine ⟨ψ ∘ d, ?_⟩
  refine ⟨hψc.comp (d.continuousOn.mono hsub) hdK.mapsTo, ?_, hψK.comp hdK, hψB.comp hdB, hψ0⟩
  have hdh : A.IsHolomorphicOn d (chartExterior c r) :=
    IsHolomorphicOn.mono A (hd.isHolomorphicOn A S)
      ((chartExterior_subset_closedExterior c r).trans hsub)
  exact IsHolomorphicOn.comp A hdh hV hψd hdB.mapsTo

theorem ExteriorDiskMap.norm_boundary {c : OpenPartialHomeomorph X ℂ} {r : ℝ}
    {q : X} {G : X → ℂ} (hG : A.ExteriorDiskMap c r q G)
    {x : X} (hx : x ∈ c.source) (hxr : ‖c x‖ = r) : ‖G x‖ = 1 := by
  have hxC : x ∈ chartClosedExterior c r := (mem_chartClosedExterior_of_source c hx).mpr hxr.ge
  have hle : ‖G x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hG.bij_closed.mapsTo hxC)
  apply le_antisymm hle
  by_contra hn
  have hlt : G x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_not_ge hn)
  obtain ⟨y, hy, he⟩ := hG.bij_open.surjOn hlt
  have hyx : y = x := hG.bij_closed.injOn (chartExterior_subset_closedExterior c r hy) hxC he
  have hxE : x ∈ chartExterior c r := hyx ▸ hy
  exact ((mem_chartExterior_of_source c hx).mp hxE).ne hxr.symm

theorem ExteriorDiskMap.nonzero_in_chart {c : OpenPartialHomeomorph X ℂ} {r : ℝ}
    {q : X} {G : X → ℂ} (hG : A.ExteriorDiskMap c r q G)
    (hq : q ∉ c.source) {x : X} (hx : x ∈ c.source ∩ chartExterior c r) : G x ≠ 0 := by
  intro he
  have hqE : q ∈ chartExterior c r := chartExterior_contains_outside c r hq
  have hxq : x = q := hG.bij_open.injOn hx.2 hqE (he.trans hG.base.symm)
  exact hq (hxq ▸ hx.1)


theorem ExteriorDiskMap.enlarge (S : X ≃ₜ Sph)
    {c : OpenPartialHomeomorph X ℂ} (hc : A.IsHolomorphicChart c)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {q : X} (hq : q ∉ c.source) {G : X → ℂ} (hG : A.ExteriorDiskMap c r q G)
    {t : ℝ} (hrt : r ^ 2 < t) (ht1 : t < 1) :
    ∃ F : X → ℂ, A.ExteriorDiskMap c t q F := by
  let : T2Space X := S.isEmbedding.t2Space
  have hsr : r ^ 2 < 1 := by nlinarith
  have hclosed : closedBall (0 : ℂ) (r ^ 2) ⊆ c.target := by
    rw [hct]
    exact closedBall_subset_ball hsr
  obtain ⟨hFh, hFi⟩ := A.reflected_exterior_function S c hc hct hr hr1 G
    hG.continuous_closed hG.holomorphic hG.bij_closed.injOn
    (fun _ hx hxr => hG.norm_boundary A hx hxr)
    (fun _ hx => mem_ball_zero_iff.mp (hG.bij_open.mapsTo hx))
    (fun _ hx => hG.nonzero_in_chart A hq hx)
  let d := A.chartFromInjection S (chartExterior_open c hclosed) hFh.1 hFi
  have hd : A.IsHolomorphicChart d :=
    A.chartFromInjection_holomorphic S (chartExterior_open c hclosed) hFh hFi
  have hsub : chartClosedExterior c t ⊆ d.source := chartClosedExterior_subset_exterior c hrt
  exact A.exists_exteriorDiskMap_of_chart S c d hct hd
    ((sq_nonneg r).trans_lt hrt) ht1 hsub q (chartExterior_contains_outside c t hq)


theorem exists_exterior_exhaustion (S : X ≃ₜ Sph)
    {c : OpenPartialHomeomorph X ℂ} (hc : A.IsHolomorphicChart c)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {q : X} (hq : q ∉ c.source) {G₀ : X → ℂ} (hG₀ : A.ExteriorDiskMap c r q G₀) :
    ∃ G : ℕ → X → ℂ, ∀ m, A.ExteriorDiskMap c (exteriorRadius r m) q (G m) := by
  have hex : ∀ m, ∃ G : X → ℂ, A.ExteriorDiskMap c (exteriorRadius r m) q G := by
    intro m
    induction m with
    | zero => exact ⟨G₀, by simpa only [exteriorRadius_zero] using hG₀⟩
    | succ m ih =>
        obtain ⟨G, hG⟩ := ih
        exact hG.enlarge A S hc hct (exteriorRadius_pos hr m)
          ((exteriorRadius_le hr hr1 m).trans_lt hr1) hq
          (exteriorRadius_sq_lt_succ hr hr1 m)
          ((exteriorRadius_le hr hr1 (m + 1)).trans_lt hr1)
  choose G hG using hex
  exact ⟨G, hG⟩


theorem two_charts_exterior_exhaustion (S : X ≃ₜ Sph)
    (c d : OpenPartialHomeomorph X ℂ)
    (hc : A.IsHolomorphicChart c) (hd : A.IsHolomorphicChart d)
    (hct : c.target = ball 0 1) (hcover : c.source ∪ d.source = univ) :
    ∃ (r : ℝ) (q : X) (G : ℕ → X → ℂ),
      0 < r ∧ r < 1 ∧ q ∉ c.source ∧
      ∀ m, A.ExteriorDiskMap c (exteriorRadius r m) q (G m) := by
  obtain ⟨q, hq⟩ := exists_outside_disk_chart c hct
  obtain ⟨r, hr, hr1, hsub⟩ := exists_radius_closedExterior_subset c hct d.open_source hcover
  obtain ⟨G₀, hG₀⟩ := A.exists_exteriorDiskMap_of_chart S c d hct hd hr hr1 hsub q
    (chartExterior_contains_outside c r hq)
  obtain ⟨G, hG⟩ := A.exists_exterior_exhaustion S hc hct hr hr1 hq hG₀
  exact ⟨r, q, G, hr, hr1, hq, hG⟩


structure DiskExhaustion (q : X) (U : Set X) where
  chart : ℕ → OpenPartialHomeomorph X ℂ
  holomorphic : ∀ m, A.IsHolomorphicChart (chart m)
  target : ∀ m, (chart m).target = ball 0 1
  source_mono : Monotone (fun m => (chart m).source)
  base_mem : ∀ m, q ∈ (chart m).source
  base_zero : ∀ m, chart m q = 0
  cover : (⋃ m, (chart m).source) = U

theorem diskExhaustion_of_exteriors (S : X ≃ₜ Sph)
    (c : OpenPartialHomeomorph X ℂ) (hct : c.target = ball 0 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {q : X} (hq : q ∉ c.source)
    (G : ℕ → X → ℂ) (hG : ∀ m, A.ExteriorDiskMap c (exteriorRadius r m) q (G m)) :
    Nonempty (A.DiskExhaustion q {c.symm 0}ᶜ) := by
  let : T2Space X := S.isEmbedding.t2Space
  have hop (m : ℕ) : IsOpen (chartExterior c (exteriorRadius r m)) := by
    apply chartExterior_open c
    rw [hct]
    exact closedBall_subset_ball ((exteriorRadius_le hr hr1 m).trans_lt hr1)
  let C (m : ℕ) := A.chartFromInjection S (hop m) (hG m).holomorphic.1 (hG m).bij_open.injOn
  have hCs (m : ℕ) : (C m).source = chartExterior c (exteriorRadius r m) := rfl
  refine ⟨{
    chart := C
    holomorphic := fun m => A.chartFromInjection_holomorphic S (hop m) (hG m).holomorphic (hG m).bij_open.injOn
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

theorem two_charts_diskExhaustion (S : X ≃ₜ Sph)
    (c d : OpenPartialHomeomorph X ℂ)
    (hc : A.IsHolomorphicChart c) (hd : A.IsHolomorphicChart d)
    (hct : c.target = ball 0 1) (hcover : c.source ∪ d.source = univ) :
    ∃ q : X, Nonempty (A.DiskExhaustion q {c.symm 0}ᶜ) := by
  obtain ⟨r, q, G, hr, hr1, hq, hG⟩ := A.two_charts_exterior_exhaustion S c d hc hd hct hcover
  exact ⟨q, A.diskExhaustion_of_exteriors S c hct hr hr1 hq G hG⟩

end CriticalFK.F01.ComplexAtlas
