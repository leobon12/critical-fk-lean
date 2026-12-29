import CriticalFK.P705Moved
import CriticalFK.P557Family

/-! P1603. A moved profile reads only the tests with support in any given neighbourhood of the image of K
(`P705.MovedCompact_holds` gives a large ball only). Hence the reading of a shell depends on the profiles near its ring. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1603
open I01 P705

/-- If the closed code, without slack, lies in a compact subset of U, so do its closed buffers in the end. -/
theorem buffers_near {c : RegionCode} {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (h : (⋂ k : ℕ, closure (pt ⁻¹' region c (slack k))) ⊆ K) :
    ∀ᶠ k in atTop, closedRegion c (slack k) ⊆ pt '' U := by
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨k0, h0⟩ := eventually_atTop.1 (buffers_bounded (h.trans hρ))
  have hanti : Antitone fun k => closedRegion c (slack k) := fun k l hkl =>
    iUnion₂_mono fun v _ => Metric.closedBall_subset_closedBall (by linarith [slack_anti hkl])
  have hO : IsOpen (pt '' U : Set ST1.Sphere) := OnePoint.isOpenMap_coe _ hU
  have hcap : ∀ y ∈ ⋂ k, closedRegion c (slack k), y ∈ pt '' U := by
    intro y hy
    obtain ⟨w, _, rfl⟩ := h0 k0 le_rfl (mem_iInter.1 hy k0)
    refine ⟨w, hKU (h (mem_iInter.2 fun k => subset_closure ?_)), rfl⟩
    obtain ⟨v, hv, hw⟩ := mem_iUnion₂.1 (mem_iInter.1 hy (k + 1))
    exact mem_iUnion₂.2 ⟨v, hv, Metric.closedBall_subset_ball (by linarith [slack_lt k]) hw⟩
  obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' (directed_of_isDirected_le hanti)
    (fun k => closedRegion_compact c _) (fun k => (closedRegion_compact c _).isClosed)
    (U := pt '' U) (hO.mem_nhdsSet.2 hcap)
  exact eventually_atTop.2 ⟨k, fun l hl => (hanti hl).trans hk⟩

/-- A code between the image of a small test and the region of a larger one, inside of O. -/
theorem region_near {z a : ℂ} {c c' : RegionCode} (h : RegionInto z a c c') {K O : Set ℂ} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : ∀ w ∈ K, z + a * w ∈ O)
    (hc : (⋂ k : ℕ, closure (pt ⁻¹' region c (slack k))) ⊆ K) :
    ∃ (d : RegionCode) (l : ℕ), RegionInto z a c d ∧ ∀ k, l ≤ k → region d (slack k) ⊆ region c' 0 ∧
      pt ⁻¹' region d (slack k) ⊆ O := by
  obtain ⟨k0, h0⟩ := h
  have hψ : Continuous fun w : ℂ => z + a * w := by fun_prop
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨k, ⟨hk, hk'⟩, hkk⟩ := (((buffers_near hK (hO.preimage hψ) hKO hc).and
    (buffers_bounded (hc.trans hρ))).and (eventually_ge_atTop (k0 + 1))).exists
  have hsub : closedRegion c (slack k) ⊆ region c (slack k0) := iUnion₂_mono fun v _ =>
    Metric.closedBall_subset_ball (by linarith [slack_anti hkk, slack_lt k0])
  have hin : ∀ {S : Set ℂ}, closedRegion c (slack k) ⊆ pt '' S → (pt ⁻¹' closedRegion c (slack k) : Set ℂ) ⊆ S := by
    intro S hS w hw
    obtain ⟨u, hu, he⟩ := hS hw
    rwa [← OnePoint.coe_injective he]
  have hC : IsCompact (pt ⁻¹' closedRegion c (slack k) : Set ℂ) := Metric.isCompact_of_isClosed_isBounded
    ((closedRegion_compact c _).isClosed.preimage OnePoint.continuous_coe) (Metric.isBounded_ball.subset (hin hk'))
  have hφ : Continuous fun w : ℂ => (pt (z + a * w) : ST1.Sphere) := OnePoint.continuous_coe.comp hψ
  obtain ⟨d, l, h1, h2⟩ := P571.exists_code (hC.image hφ)
    ((P571.region_open c' 0).inter (OnePoint.isOpenMap_coe _ hO)) (by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨h0 w (hsub hw), z + a * w, hin hk hw, rfl⟩)
  refine ⟨d, l, ⟨k, fun w hw => h1 ⟨w, ?_, rfl⟩⟩, fun j hj => ⟨fun y hy => (h2 j hj hy).1, fun w hw => ?_⟩⟩
  · obtain ⟨v, hv, hv'⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨v, hv, Metric.ball_subset_closedBall hv'⟩
  · obtain ⟨u, hu, he⟩ := (h2 j hj hw).2
    rwa [← OnePoint.coe_injective he]

/-- The moved reading with tests in K' only. -/
def nearMoved (z a : ℂ) (K K' : Set ℂ) (v : SurfaceProfiles) : SurfaceProfiles := fun l q =>
  ⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K q)) (testCode q') ∧ testSupport q' ⊆ K'), v l q'

theorem nearMoved_measurable (z a : ℂ) (K K' : Set ℂ) : Measurable (nearMoved z a K K') := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun q => ?_
  have h : ∀ q' : ℕ, Measurable fun v : SurfaceProfiles => v l q' := fun q' =>
    (measurable_pi_apply q').comp (measurable_pi_apply l)
  unfold nearMoved
  refine Measurable.prod (Measurable.prod ?_ ?_) (Measurable.prod ?_ ?_) <;>
    simp only [Prod.fst_iSup, Prod.snd_iSup]
  · exact Measurable.iSup fun q' => Measurable.iSup fun _ => (h q').fst.fst
  · exact Measurable.iSup fun q' => Measurable.iSup fun _ => (h q').fst.snd
  · exact Measurable.iSup fun q' => Measurable.iSup fun _ => (h q').snd.fst
  · exact Measurable.iSup fun q' => Measurable.iSup fun _ => (h q').snd.snd

theorem nearMoved_restrict (z a : ℂ) (K K' : Set ℂ) (v : SurfaceProfiles) :
    nearMoved z a K K' (restrictProfiles K' v) = nearMoved z a K K' v := by
  funext l q
  refine iSup_congr fun q' => iSup_congr fun h => ?_
  rw [restrictProfiles, supportCoordinate_exact _ _ h.2]

/-- Only the tests in a closed neighbourhood K' of the image count. -/
theorem moved_near {z a : ℂ} {K O K' : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : ∀ w ∈ K, z + a * w ∈ O)
    (hK' : IsClosed K') (hOK : O ⊆ K') {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (T : CostUnits)
    (g : ReadChart) (ω : Ω) : movedProfiles z a K (surfaceProfiles g y T ω) =
      nearMoved z a K K' (restrictProfiles K' (surfaceProfiles g y T ω)) := by
  rw [nearMoved_restrict]
  funext l q
  refine le_antisymm (iSup₂_le fun q' h => ?_) (iSup_mono fun q' => iSup_mono' fun h => ⟨h.1, le_rfl⟩)
  obtain ⟨d, m, h1, h2⟩ := region_near h.2.1 hK hO hKO (support_coordinate K q)
  let q2 := Encodable.encode (((testCode q').1,d,(testCode q').2.2) : TestCode)
  have hq2 : testCode q2 = ((testCode q').1,d,(testCode q').2.2) := testCode_encode _
  refine le_iSup_of_le q2 (le_iSup_of_le ⟨by rw [hq2]; exact ⟨h.1, h1, h.2.2⟩, ?_⟩ ?_)
  · refine (iInter_subset _ m).trans (closure_minimal ?_ hK')
    rw [tests, hq2]
    exact (h2 m le_rfl).2.trans hOK
  · have key : ∀ k p, (tests q2 (max k m)).Accepts p → (tests q' k).Accepts p := fun k p hp => by
      rw [tests, hq2] at hp
      exact accepts_mono (le_max_left k m)
        ((h2 _ (le_max_right k m)).1.trans (P571.region_mono _ (slack_pos k).le)) hp
    exact profiles_mono (fun k => ⟨max k m, fun p => ⟨key k p, fun hp => ⟨key k p hp.1,
      P546.loops_mono (slack_anti (le_max_left k m)) (by rw [hq2]) (by rw [hq2]) hp.2⟩⟩⟩) _ _ T l

/-! The shells. -/
open S15 P557

/-- Compact ring which contains a neighbourhood of all tests of the shell c. -/
def shellCore (c : GridCode) : Set ℂ :=
  {w | 9/16 * (ringAt c).radius ≤ dist w (ringAt c).center ∧ dist w (ringAt c).center ≤ 23/8 * (ringAt c).radius}

theorem shellCore_compact (c : GridCode) : IsCompact (shellCore c) :=
  (isCompact_closedBall (ringAt c).center _).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
    fun _ hw => Metric.mem_closedBall.2 hw.2

theorem shellCore_sub (c : GridCode) : shellCore c ⊆ shellBand ringGeometry (ringAt c) := by
  intro w hw
  have h0 := radius_pos c
  change 1/2 * (ringAt c).radius < _ ∧ _ < 3 * (ringAt c).radius
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- Borel function which gives the reading of the shell c from the profiles in its core. -/
def shellRead (c : GridCode) (v : SurfaceProfiles) : LocalProfiles :=
  nearMoved ((ringAt c).center - (ringAt c).radius * 10) (ringAt c).radius protoBand (shellCore c) v 0

theorem shellRead_measurable (c : GridCode) : Measurable (shellRead c) :=
  (measurable_pi_apply 0).comp (nearMoved_measurable _ _ _ _)

theorem shellReading_eq {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (c : GridCode)
    (s : Ω × S10.WallSample) :
    shellReading x T c s = shellRead c (restrictProfiles (shellCore c) (surfaceProfiles .marks x T s.1)) := by
  have h0 := radius_pos c
  set r := (ringAt c).radius with hr
  set z := (ringAt c).center with hz
  let O : Set ℂ := {w | 9/16 * r < dist w z ∧ dist w z < 23/8 * r}
  have hO : IsOpen O := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hKO : ∀ w ∈ protoBand, (z - r * 10) + r * w ∈ O := by
    intro w hw
    have hd : dist ((z - r * 10) + r * w) z = r * dist w 10 := by
      rw [dist_eq_norm, dist_eq_norm, show (z - r * 10) + r * w - z = r * (w - 10) by ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    constructor
    · rw [hd]; nlinarith [hw.1]
    · rw [hd]; nlinarith [hw.2]
  exact congrFun (moved_near (norm_ring_compact (5/8) (11/4)) hO hKO (shellCore_compact c).isClosed
    (fun w hw => ⟨hw.1.le, hw.2.le⟩) x T .marks s.1) 0

#print axioms shellReading_eq

end CriticalFK.P1603
