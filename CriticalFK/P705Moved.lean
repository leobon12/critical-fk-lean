import CriticalFK.P705Defs
import CriticalFK.P571Codes
import CriticalFK.P665
import CriticalFK.P546Reads

/-! P705: in a moved profile only the tests in one compact set count (`MovedCompact`). The confinement of a test may be
replaced by finitely many rational balls near the image of the smaller test; the cost can only grow. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

/-- The slack of buffer k. -/
def slack (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem slack_pos (k : ℕ) : 0 < slack k := by unfold slack; positivity

theorem slack_anti {k l : ℕ} (h : k ≤ l) : slack l ≤ slack k :=
  one_div_le_one_div_of_le (by positivity) (by simpa using h)

theorem slack_lt (k : ℕ) : slack (k + 1) < slack k :=
  one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)

theorem slack_tendsto : Tendsto slack atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- A test with a smaller confinement accepts fewer curves. -/
theorem accepts_mono {A : List RegionCode} {R R' : RegionCode} {S : List (ℕ × ℕ × RegionCode)} {k l : ℕ} (hkl : k ≤ l)
    (hR : region R' (slack l) ⊆ region R (slack k)) {p : ℝ → ST1.Sphere}
    (h : (bufferedTest (A,R',S) l).Accepts p) : (bufferedTest (A,R,S) k).Accepts p := by
  obtain ⟨v, h1, h2, h3, h4⟩ := h
  have hs := slack_anti hkl
  refine ⟨v, h1, fun i => ⟨(h2 i).1, P571.region_mono _ hs (h2 i).2⟩, h3.trans hR, fun q hq => ?_⟩
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.1 hq
  by_cases hc : t.1 < A.length ∧ t.2.1 < A.length
  · have he' : ((⟨t.1, hc.1⟩, ⟨t.2.1, hc.2⟩, region t.2.2 (slack k)) : Fin A.length × Fin A.length × Set ST1.Sphere) = q := by
      have he2 := (dif_pos hc).symm.trans he
      exact Option.some.inj he2
    subst he'
    have h5 := h4 (⟨t.1, hc.1⟩, ⟨t.2.1, hc.2⟩, region t.2.2 (slack l))
      (List.mem_filterMap.2 ⟨t, ht, dif_pos hc⟩)
    exact ⟨h5.1, h5.2.trans (P571.region_mono _ hs)⟩
  · simp [hc] at he

/-- Fewer accepted curves, larger profiles. -/
theorem profiles_mono {q q' : ℕ} (h : ∀ k, ∃ l, ∀ p, ((tests q' l).Accepts p → (tests q k).Accepts p) ∧
      ((tests q' l).Reads p → (tests q k).Reads p))
    (x : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere)) (T : CostUnits) (a : ℕ) :
    profilesOf x f T a q ≤ profilesOf x f T a q' := by
  have h1 (k : ℕ) : ∃ l, ∀ j, (placedPassage x f (T.passage a)).value j q k ≤
      (placedPassage x f (T.passage a)).value j q' l := by
    obtain ⟨l, hl⟩ := h k
    exact ⟨l, fun j => le_iInf fun w => iInf_le_of_le ⟨w.1, w.2.1, (hl _).2 w.2.2⟩ le_rfl⟩
  have h2 (k : ℕ) : ∃ l, ∀ j, (placedLength f (T.length a)).value j q k ≤
      (placedLength f (T.length a)).value j q' l := by
    obtain ⟨l, hl⟩ := h k
    exact ⟨l, fun j => P665.extremalLength_anti _ fun γ hγ => (hl _).1 hγ⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact iSup_mono' fun k => (h1 k).imp fun l hl => liminf_le_liminf (Eventually.of_forall hl)
  · exact iSup_mono' fun k => (h1 k).imp fun l hl => limsup_le_limsup (Eventually.of_forall hl)
  · exact iSup_mono' fun k => (h2 k).imp fun l hl => liminf_le_liminf (Eventually.of_forall hl)
  · exact iSup_mono' fun k => (h2 k).imp fun l hl => limsup_le_limsup (Eventually.of_forall hl)

/-- A cap which touches ∞ holds points as far as one likes. -/
theorem far_point (c : ℂ) (ρ : ℝ) : ∃ w : ℂ, ρ < ‖w‖ ∧
    dist (pt w : ST1.Sphere) (pt c) ≤ dist (pt c : ST1.Sphere) pole := by
  obtain ⟨w, h1, h2⟩ : ∃ w : ℂ, ρ < ‖w‖ ∧ ‖w - c‖ ≤ ‖w‖ := by
    by_cases hc : c = 0
    · refine ⟨((|ρ| + 1 : ℝ) : ℂ), ?_, by simp [hc]⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_abs_self ρ]
    · have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
      let t : ℝ := 1 + (|ρ| + 1) / ‖c‖
      have ht : 1 ≤ t := by simp only [t]; linarith [show 0 ≤ (|ρ| + 1) / ‖c‖ by positivity]
      refine ⟨(t : ℂ) * c, ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have : t * ‖c‖ = ‖c‖ + (|ρ| + 1) := by simp only [t]; field_simp
        rw [this]
        linarith [le_abs_self ρ]
      · have h3 : (t : ℂ) * c - c = ((t - 1 : ℝ) : ℂ) * c := by push_cast; ring
        rw [h3, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_right (by linarith) hn.le
  refine ⟨w, h1, ?_⟩
  have h4 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h5 : 0 < 1 + ‖c‖ ^ 2 := by positivity
  have h6 : ‖w - c‖ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := h2.trans (Real.le_sqrt_of_sq_le (by linarith))
  have a1 := Real.sqrt_pos.2 h4
  have a2 := Real.sqrt_pos.2 h5
  have h7 : IGBlueprint.Lib.CurveBorel.sarg (pt w) (pt c) ≤ IGBlueprint.Lib.CurveBorel.sarg (pt c) pole := by
    change ‖w - c‖ / (Real.sqrt (1 + ‖w‖ ^ 2) * Real.sqrt (1 + ‖c‖ ^ 2)) ≤ 1 / Real.sqrt (1 + ‖c‖ ^ 2)
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one a1).2 h6) a2.le
  change IGBlueprint.sdist (pt w) (pt c) ≤ IGBlueprint.sdist (pt c) pole
  exact mul_le_mul_of_nonneg_left (Real.monotone_arcsin h7) zero_le_two

/-- The closed balls of a code. -/
def closedRegion (c : RegionCode) (s : ℝ) : Set ST1.Sphere :=
  ⋃ v ∈ c, Metric.closedBall (rationalCenter v) ((v.2.2 : ℝ) + s)

theorem closedRegion_compact (c : RegionCode) (s : ℝ) : IsCompact (closedRegion c s) :=
  ((List.finite_toSet c).isClosed_biUnion fun _ _ => Metric.isClosed_closedBall).isCompact

/-- If the closed code, without slack, lies in a bounded set, so do its closed buffers in the end. -/
theorem buffers_bounded {c : RegionCode} {ρ : ℝ}
    (h : (⋂ k : ℕ, closure (pt ⁻¹' region c (slack k))) ⊆ Metric.closedBall (0:ℂ) ρ) :
    ∀ᶠ k in atTop, closedRegion c (slack k) ⊆ pt '' Metric.ball (0:ℂ) (ρ + 1) := by
  have hin {w : ℂ} {v : RationalBall} (hv : v ∈ c) (hw : dist (pt w : ST1.Sphere) (rationalCenter v) ≤ v.2.2) :
      w ∈ Metric.closedBall (0:ℂ) ρ :=
    h (mem_iInter.2 fun k => subset_closure (mem_iUnion₂.2 ⟨v, hv, Metric.mem_ball.2 (by linarith [slack_pos k])⟩))
  have h1 : ∀ v ∈ {v | v ∈ c}, ∀ᶠ k in atTop,
      Metric.closedBall (rationalCenter v) ((v.2.2 : ℝ) + slack k) ⊆ pt '' Metric.ball (0:ℂ) (ρ + 1) := by
    intro v hv
    have hO : IsOpen (pt '' Metric.ball (0:ℂ) (ρ + 1) : Set ST1.Sphere) :=
      OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    have hanti : Antitone fun k => Metric.closedBall (rationalCenter v) ((v.2.2 : ℝ) + slack k) :=
      fun k l hkl => Metric.closedBall_subset_closedBall (by linarith [slack_anti hkl])
    have hcap : ∀ y ∈ ⋂ k, Metric.closedBall (rationalCenter v) ((v.2.2 : ℝ) + slack k),
        y ∈ pt '' Metric.ball (0:ℂ) (ρ + 1) := by
      intro y hy
      have hy' : dist y (rationalCenter v) ≤ v.2.2 := by
        refine ge_of_tendsto' (x := atTop) (f := fun k => (v.2.2 : ℝ) + slack k) ?_ fun k => mem_iInter.1 hy k
        simpa using slack_tendsto.const_add (v.2.2 : ℝ)
      induction y using OnePoint.rec with
      | infty =>
        obtain ⟨w, hw, hd⟩ := far_point ((v.1 : ℂ) + Complex.I * (v.2.1 : ℂ)) ρ
        have h2 := hin hv (hd.trans ((dist_comm _ _).trans_le hy'))
        rw [mem_closedBall_zero_iff] at h2
        exact absurd h2 (not_le.2 hw)
      | coe w =>
        have h2 := hin hv hy'
        rw [mem_closedBall_zero_iff] at h2
        exact ⟨w, mem_ball_zero_iff.2 (by linarith), rfl⟩
    obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' (directed_of_isDirected_le hanti)
      (fun k => Metric.isClosed_closedBall.isCompact) (fun k => Metric.isClosed_closedBall)
      (U := pt '' Metric.ball (0:ℂ) (ρ + 1)) (hO.mem_nhdsSet.2 hcap)
    exact eventually_atTop.2 ⟨k, fun l hl => (hanti hl).trans hk⟩
  filter_upwards [(eventually_all_finite (List.finite_toSet c)).2 h1] with k hk
  exact iUnion₂_subset hk

/-- A code between the image of a small test and the region of a larger one, near the image. -/
theorem region_between {z a : ℂ} {c c' : RegionCode} (h : RegionInto z a c c') {ρ : ℝ}
    (hc : (⋂ k : ℕ, closure (pt ⁻¹' region c (slack k))) ⊆ Metric.closedBall (0:ℂ) ρ) :
    ∃ (d : RegionCode) (l : ℕ), RegionInto z a c d ∧ ∀ k, l ≤ k → region d (slack k) ⊆ region c' 0 ∧
      pt ⁻¹' region d (slack k) ⊆ Metric.closedBall (0:ℂ) (‖z‖ + ‖a‖ * (ρ + 1) + 1) := by
  obtain ⟨k0, h0⟩ := h
  obtain ⟨k, hk, hkk⟩ := ((buffers_bounded hc).and (eventually_ge_atTop (k0 + 1))).exists
  have hsub : closedRegion c (slack k) ⊆ region c (slack k0) := iUnion₂_mono fun v _ =>
    Metric.closedBall_subset_ball (by linarith [slack_anti hkk, slack_lt k0])
  have hball : (pt ⁻¹' closedRegion c (slack k) : Set ℂ) ⊆ Metric.ball (0:ℂ) (ρ + 1) := by
    intro w hw
    obtain ⟨u, hu, he⟩ := hk hw
    rwa [← OnePoint.coe_injective he]
  have hC : IsCompact (pt ⁻¹' closedRegion c (slack k) : Set ℂ) := Metric.isCompact_of_isClosed_isBounded
    ((closedRegion_compact c _).isClosed.preimage OnePoint.continuous_coe) (Metric.isBounded_ball.subset hball)
  have hφ : Continuous fun w : ℂ => (pt (z + a * w) : ST1.Sphere) := OnePoint.continuous_coe.comp (by fun_prop)
  have hO : IsOpen (region c' 0 ∩ (pt '' Metric.ball (0:ℂ) (‖z‖ + ‖a‖ * (ρ + 1) + 1))) :=
    (P571.region_open _ _).inter (OnePoint.isOpenMap_coe _ Metric.isOpen_ball)
  obtain ⟨d, l, h1, h2⟩ := P571.exists_code (hC.image hφ) hO (by
    rintro _ ⟨w, hw, rfl⟩
    have h3 := hball hw
    rw [mem_ball_zero_iff] at h3
    refine ⟨h0 w (hsub hw), z + a * w, mem_ball_zero_iff.2 ?_, rfl⟩
    have h4 := norm_add_le z (a * w)
    rw [norm_mul] at h4
    have := mul_le_mul_of_nonneg_left h3.le (norm_nonneg a)
    linarith)
  refine ⟨d, l, ⟨k, fun w hw => h1 ⟨w, ?_, rfl⟩⟩, fun j hj => ⟨fun y hy => (h2 j hj hy).1, fun w hw => ?_⟩⟩
  · obtain ⟨v, hv, hv'⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨v, hv, Metric.ball_subset_closedBall hv'⟩
  · obtain ⟨u, hu, he⟩ := (h2 j hj hw).2
    rw [← OnePoint.coe_injective he]
    exact Metric.ball_subset_closedBall hu

theorem testCode_encode (c : TestCode) : testCode (Encodable.encode c) = c := by simp [testCode]

theorem support_coordinate (K : Set ℂ) (q : ℕ) : testSupport (supportCoordinate K q) ⊆ K := by
  unfold supportCoordinate
  split_ifs with h
  · exact h
  · refine (iInter_subset _ 0).trans ?_
    have he : (tests emptyTestIndex 0).confinement = ∅ := by
      simp [tests, bufferedTest, emptyTestIndex, testCode, region]
    rw [he, preimage_empty, closure_empty]
    exact empty_subset _

theorem MovedCompact_holds : MovedCompact := by
  intro z a K _ hK
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  refine ⟨Metric.closedBall (0:ℂ) (‖z‖ + ‖a‖ * (ρ + 1) + 1), isCompact_closedBall _ _, ?_⟩
  intro Ω _ y T g ω l q
  refine le_antisymm (iSup₂_le fun q' h => ?_) (iSup_mono fun q' => iSup_mono fun _ => iSup_le fun _ => le_rfl)
  obtain ⟨d, m, h1, h2⟩ := region_between h.2.1 ((support_coordinate K q).trans hρ)
  let q2 := Encodable.encode (((testCode q').1,d,(testCode q').2.2) : TestCode)
  have hq2 : testCode q2 = ((testCode q').1,d,(testCode q').2.2) := testCode_encode _
  refine le_iSup_of_le q2 (le_iSup₂_of_le (by rw [hq2]; exact ⟨h.1, h1, h.2.2⟩) ?_ ?_)
  · refine (iInter_subset _ m).trans (closure_minimal ?_ Metric.isClosed_closedBall)
    rw [tests, hq2]
    exact (h2 m le_rfl).2
  · have key : ∀ k p, (tests q2 (max k m)).Accepts p → (tests q' k).Accepts p := fun k p hp => by
      rw [tests, hq2] at hp
      exact accepts_mono (le_max_left k m)
        ((h2 _ (le_max_right k m)).1.trans (P571.region_mono _ (slack_pos k).le)) hp
    exact profiles_mono (fun k => ⟨max k m, fun p => ⟨key k p, fun hp => ⟨key k p hp.1,
      P546.loops_mono (slack_anti (le_max_left k m)) (by rw [hq2]) (by rw [hq2]) hp.2⟩⟩⟩) _ _ T l

end CriticalFK.P705
