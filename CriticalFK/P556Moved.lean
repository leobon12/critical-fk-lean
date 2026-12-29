import CriticalFK.I01StatementsActual8
import CriticalFK.I01StatementsActualConversion
import CriticalFK.P1432Plan
import CriticalFK.P704Gauge
import CriticalFK.P705Readouts
import CriticalFK.P705Moved

/-! P556: the profiles in a chart moved by w ↦ z + a w are the moved profiles, and a test with support in K reads only
tests near the image of K. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P556
open I01 P705

/-- The closed buffers end up near the support. -/
theorem buffers_near {c : RegionCode} {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (h : (⋂ k : ℕ, closure (pt ⁻¹' region c (slack k))) ⊆ K) :
    ∀ᶠ k in atTop, closedRegion c (slack k) ⊆ pt '' U := by
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  have hb := buffers_bounded (h.trans hρ)
  have h1 : ∀ v ∈ {v | v ∈ c}, ∀ᶠ k in atTop,
      Metric.closedBall (rationalCenter v) ((v.2.2 : ℝ) + slack k) ⊆ pt '' U := by
    intro v hv
    have hO : IsOpen (pt '' U : Set ST1.Sphere) := OnePoint.isOpenMap_coe _ hU
    have hanti : Antitone fun k => Metric.closedBall (rationalCenter v) ((v.2.2 : ℝ) + slack k) :=
      fun k l hkl => Metric.closedBall_subset_closedBall (by linarith [slack_anti hkl])
    have hcap : ∀ y ∈ ⋂ k, Metric.closedBall (rationalCenter v) ((v.2.2 : ℝ) + slack k), y ∈ pt '' U := by
      intro y hy
      have hy' : dist y (rationalCenter v) ≤ v.2.2 := by
        refine ge_of_tendsto' (x := atTop) (f := fun k => (v.2.2 : ℝ) + slack k) ?_ fun k => mem_iInter.1 hy k
        simpa using slack_tendsto.const_add (v.2.2 : ℝ)
      obtain ⟨k, hk⟩ := hb.exists
      obtain ⟨w, -, rfl⟩ := hk (mem_iUnion₂.2 ⟨v, hv, mem_iInter.1 hy k⟩)
      exact ⟨w, hKU (h (mem_iInter.2 fun k => subset_closure (mem_iUnion₂.2 ⟨v, hv,
        Metric.mem_ball.2 (hy'.trans_lt (by linarith [slack_pos k]))⟩))), rfl⟩
    obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' (directed_of_isDirected_le hanti)
      (fun k => Metric.isClosed_closedBall.isCompact) (fun k => Metric.isClosed_closedBall)
      (U := pt '' U) (hO.mem_nhdsSet.2 hcap)
    exact eventually_atTop.2 ⟨k, fun l hl => (hanti hl).trans hk⟩
  filter_upwards [(eventually_all_finite (List.finite_toSet c)).2 h1] with k hk
  exact iUnion₂_subset hk

/-- As `P705.region_between`, with the new code inside a given neighbourhood of the image. -/
theorem region_near {z a : ℂ} {c c' : RegionCode} (h : RegionInto z a c c') {K V : Set ℂ} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : ∀ w ∈ K, z + a * w ∈ V) (hc : (⋂ k : ℕ, closure (pt ⁻¹' region c (slack k))) ⊆ K) :
    ∃ (d : RegionCode) (l : ℕ), RegionInto z a c d ∧ ∀ k, l ≤ k → region d (slack k) ⊆ region c' 0 ∧
      pt ⁻¹' region d (slack k) ⊆ V := by
  have hcont : Continuous fun w : ℂ => z + a * w := by fun_prop
  obtain ⟨k0, h0⟩ := h
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨k, ⟨hk, hkb⟩, hkk⟩ := (((buffers_near hK (hV.preimage hcont) hKV hc).and
    (buffers_bounded (hc.trans hρ))).and (eventually_ge_atTop (k0 + 1))).exists
  have hsub : closedRegion c (slack k) ⊆ region c (slack k0) := iUnion₂_mono fun v _ =>
    Metric.closedBall_subset_ball (by linarith [slack_anti hkk, slack_lt k0])
  have hball : (pt ⁻¹' closedRegion c (slack k) : Set ℂ) ⊆ Metric.ball (0:ℂ) (ρ + 1) := by
    intro w hw
    obtain ⟨u, hu, he⟩ := hkb hw
    rwa [← OnePoint.coe_injective he]
  have hC : IsCompact (pt ⁻¹' closedRegion c (slack k) : Set ℂ) := Metric.isCompact_of_isClosed_isBounded
    ((closedRegion_compact c _).isClosed.preimage OnePoint.continuous_coe) (Metric.isBounded_ball.subset hball)
  have hφ : Continuous fun w : ℂ => (pt (z + a * w) : ST1.Sphere) := OnePoint.continuous_coe.comp hcont
  have hO : IsOpen (region c' 0 ∩ (pt '' V)) := (P571.region_open _ _).inter (OnePoint.isOpenMap_coe _ hV)
  obtain ⟨d, l, h1, h2⟩ := P571.exists_code (hC.image hφ) hO (by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, he⟩ := hk hw
    exact ⟨h0 w (hsub hw), z + a * w, by rw [← OnePoint.coe_injective he]; exact hu, rfl⟩)
  refine ⟨d, l, ⟨k, fun w hw => h1 ⟨w, ?_, rfl⟩⟩, fun j hj => ⟨fun y hy => (h2 j hj hy).1, fun w hw => ?_⟩⟩
  · obtain ⟨v, hv, hv'⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨v, hv, Metric.ball_subset_closedBall hv'⟩
  · obtain ⟨u, hu, he⟩ := (h2 j hj hw).2
    rw [← OnePoint.coe_injective he]
    exact hu

/-- In a moved profile only the tests near the image count. -/
theorem moved_near {z a : ℂ} {K V K' : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : ∀ w ∈ K, z + a * w ∈ V)
    (hK' : closure V ⊆ K') (x : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere)) (T : CostUnits) :
    movedProfiles z a K (profilesOf x f T) = readCompact z a K K' (profilesOf x f T) := by
  funext l q
  refine le_antisymm (iSup₂_le fun q' h => ?_) (iSup_mono fun q' => iSup_mono fun _ => iSup_le fun _ => le_rfl)
  obtain ⟨d, m, h1, h2⟩ := region_near h.2.1 hK hV hKV (support_coordinate K q)
  let q2 := Encodable.encode (((testCode q').1,d,(testCode q').2.2) : TestCode)
  have hq2 : testCode q2 = ((testCode q').1,d,(testCode q').2.2) := testCode_encode _
  refine le_iSup_of_le q2 (le_iSup₂_of_le (by rw [hq2]; exact ⟨h.1, h1, h.2.2⟩) ?_ ?_)
  · refine (iInter_subset _ m).trans ((closure_mono ?_).trans hK')
    rw [tests, hq2]
    exact (h2 m le_rfl).2
  · refine profiles_mono (fun k => ⟨max k m, fun p => ?_⟩) _ _ T l
    have h3 {p : ℝ → ST1.Sphere} (hp : (bufferedTest ((testCode q').1,d,(testCode q').2.2) (max k m)).Accepts p) :
        (tests q' k).Accepts p := accepts_mono (le_max_left k m)
      ((h2 _ (le_max_right k m)).1.trans (P571.region_mono _ (slack_pos k).le)) hp
    rw [tests, hq2]
    exact ⟨h3, fun hp => ⟨h3 hp.1, P546.loops_mono (slack_anti (le_max_left k m)) rfl rfl hp.2⟩⟩

/-- A curve in the test q goes over to a curve in every test which contains the image of q. The image of ∞ lies in the closure
of the smaller region. -/
theorem into_fits {z a : ℂ} {B : ST1.Sphere ≃ₜ ST1.Sphere} (hB : ∀ w : ℂ, B (pt w) = pt (z + a * w)) {q r : ℕ}
    (h : TestInto z a (testCode q) (testCode r)) :
    ∃ m : ℕ, ∀ k : ℕ, P704.Fits B (testCode q) (slack m) (testCode r) (slack k) := by
  have up {c c' : RegionCode} (h : RegionInto z a c c') : ∀ᶠ m in atTop, ∀ k : ℕ,
      MapsTo B (region c (slack m)) (region c' (slack k)) := by
    obtain ⟨m, hm⟩ := h
    filter_upwards [eventually_ge_atTop m] with j hj k p hp
    have hd : Dense (range (pt : ℂ → ST1.Sphere)) := OnePoint.denseRange_coe
    have h1 : p ∈ closure (region c (slack j) ∩ range (pt : ℂ → ST1.Sphere)) :=
      hd.open_subset_closure_inter (P571.region_open _ _) hp
    refine P704.region_closure c' (slack_pos k) (closure_mono ?_ (image_closure_subset_closure_image B.continuous ⟨p, h1, rfl⟩))
    rintro _ ⟨_, ⟨hw, w, rfl⟩, rfl⟩
    rw [hB]
    exact hm w (P571.region_mono _ (slack_anti hj) hw)
  have ups {l l' : List RegionCode} (h : List.Forall₂ (RegionInto z a) l l') : ∀ᶠ m in atTop, ∀ k : ℕ,
      List.Forall₂ (fun c c' => MapsTo B (region c (slack m)) (region c' (slack k))) l l' := by
    induction h with
    | nil => exact Eventually.of_forall fun _ _ => .nil
    | cons h _ ih => filter_upwards [up h, ih] with m u v k using .cons (u k) (v k)
  have ups' {l l' : List (ℕ × ℕ × RegionCode)}
      (h : List.Forall₂ (fun t t' => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ RegionInto z a t.2.2 t'.2.2) l l') : ∀ᶠ m in atTop,
      ∀ k : ℕ, List.Forall₂ (fun t t' => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
        MapsTo B (region t.2.2 (slack m)) (region t'.2.2 (slack k))) l l' := by
    induction h with
    | nil => exact Eventually.of_forall fun _ _ => .nil
    | cons h _ ih => filter_upwards [up h.2.2, ih] with m u v k using .cons ⟨h.1, h.2.1, u k⟩ (v k)
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := (((ups h.1).and (up h.2.1)).and (ups' h.2.2)).exists
  exact ⟨m, fun k => ⟨h1 k, h2 k, h3 k⟩⟩

/-- The profile of q in the moved chart f' is the moved profile. -/
theorem moved_eq {z a : ℂ} (B : ST1.Sphere ≃ₜ ST1.Sphere) (hB : ∀ w : ℂ, B (pt w) = pt (z + a * w))
    {K : Set ℂ} (_hK : IsCompact K) (x : ℕ → Σ k : ℕ, FiniteSample k) (f f' : ℕ → C(ST1.Sphere,ST1.Sphere))
    (hf : ∀ j p, f j p = B (f' j p)) (T : CostUnits) :
    restrictProfiles K (profilesOf x f' T) = movedProfiles z a K (profilesOf x f T) := by
  funext l q
  refine le_antisymm ?_ (iSup₂_le fun r h => ?_)
  · change profilesOf x f' T l (supportCoordinate K q) ≤ _
    rw [P704.profiles_gauge B.symm x f f' (fun j p => by rw [hf]; simp) T]
    have key (r : ℕ) (hr : P704.Covers B.symm (supportCoordinate K q) r) : profilesOf x f T l r ≤
        movedProfiles z a K (profilesOf x f T) l q := by
      obtain ⟨m, h1, h2, h3⟩ := hr
      have go {c c' : RegionCode} (h : MapsTo B.symm.symm (region c (1 / ((m : ℝ) + 1))) (region c' 0)) :
          RegionInto z a c c' := ⟨m, fun w hw => by simpa [hB] using h hw⟩
      exact le_iSup₂_of_le (f := fun q' (_ : TestInto z a (testCode (supportCoordinate K q)) (testCode q')) =>
        profilesOf x f T l q') r ⟨h1.imp fun _ _ h => go h, go h2, h3.imp fun _ _ h => ⟨h.1, h.2.1, go h.2.2⟩⟩ le_rfl
    simp only [P704.gaugeRead, P589.homeoCode_homeo]
    refine ⟨⟨iSup_le fun r => ?_, iSup_le fun r => ?_⟩, ⟨iSup_le fun r => ?_, iSup_le fun r => ?_⟩⟩ <;>
      split_ifs with hr
    · exact (key r hr).1.1
    · exact bot_le
    · exact (key r hr).1.2
    · exact bot_le
    · exact (key r hr).2.1
    · exact bot_le
    · exact (key r hr).2.2
    · exact bot_le
  · obtain ⟨m, hm⟩ := into_fits hB h
    change profilesOf x f T l r ≤ profilesOf x f' T l (supportCoordinate K q)
    set q' := supportCoordinate K q
    have h1 (k j : ℕ) : (placedPassage x f (T.passage l)).value j r k ≤ (placedPassage x f' (T.passage l)).value j q' m :=
      le_iInf fun w => iInf_le_of_le ⟨w.1, w.2.1, by
        have : (tests r k).Reads fun t => B (f' j (walkPoint (x j).2 w.1 t)) := P704.fits_reads B (hm k) w.2.2
        simpa only [hf] using this⟩ le_rfl
    have h2 (k j : ℕ) : (placedLength f (T.length l)).value j r k ≤ (placedLength f' (T.length l)).value j q' m :=
      P665.extremalLength_anti _ fun γ hγ => by
        have : (tests r k).Accepts fun t => B (S12.curveRead ((f' j).comp γ) t) := P704.fits_accepts (hm k) hγ
        have e : (fun t => B (S12.curveRead ((f' j).comp γ) t)) = S12.curveRead ((f j).comp γ) := by
          funext t
          unfold S12.curveRead
          split_ifs <;> simp [hf]
        rwa [e] at this
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact iSup_mono' fun k => ⟨m, liminf_le_liminf (Eventually.of_forall (h1 k))⟩
    · exact iSup_mono' fun k => ⟨m, limsup_le_limsup (Eventually.of_forall (h1 k))⟩
    · exact iSup_mono' fun k => ⟨m, liminf_le_liminf (Eventually.of_forall (h2 k))⟩
    · exact iSup_mono' fun k => ⟨m, limsup_le_limsup (Eventually.of_forall (h2 k))⟩

end CriticalFK.P556
