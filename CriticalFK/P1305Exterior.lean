import CriticalFK.P1305Cut
import CriticalFK.P1180Conv
import CriticalFK.P1222Noise

/-! P1305: the kept part of the field in a stable window `D` is read by tests off `D` in any given
neighbourhood of its closure. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Metric
open IGBlueprint hiding Wall
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N37_4Fin (lapT)
open IGBlueprint.Lib.N25_1Fin
open scoped RealInnerProductSpace ContDiff
namespace CriticalFK.P1305
open S10 P206 P1180
open P201 (gv adm)
open P801 (StableWindow)
open P1222 (Off offS tv tv_eq tv_sq)

/-- A harmonic function tested by tests in one compact set whose variance tends to zero. -/
theorem harmonic_small {M : Window} (hM : ZBAdmissible M) {g : ℂ → ℝ} (hg : Harmonic (points M) g)
    {K : Set ℂ} (hK : IsCompact K) (hKM : K ⊆ points M) {χ : ℕ → PlaneTest}
    (hχ : ∀ k, tsupport (χ k) ⊆ K)
    (h0 : Tendsto (fun k => greenCov (points M) (χ k) (χ k)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, g z * χ k z) atTop (𝓝 0) := by
  obtain ⟨θ, c1, c2, -, -, c4, c5, -⟩ := P1155.exists_theta hK M.isOpen hKM
  have hs : ContDiff ℝ ∞ fun z => θ z * g z := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport θ
    · exact c1.contDiffAt.mul ((HarmonicAt.analyticAt (hg z (c4 hz))).contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  let F : zsSub (points M) := ⟨fun z => θ z * g z, hs, c2.mul_right, tsupport_mul_subset_left.trans c4⟩
  have h1 : ∀ k, ∫ z, g z * χ k z = ⟪rv M (χ k), gd (up F)⟫ := fun k => by
    refine Eq.trans ?_ (inner_rv_gd hM (χ k) F).symm
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show g z * χ k z = χ k z * (θ z * g z)
    by_cases hz : z ∈ tsupport (χ k)
    · rw [c5 z (hχ k hz)]; ring
    · rw [image_eq_zero_of_notMem_tsupport hz]; ring
  simp only [h1]
  have h2 : Tendsto (fun k => rv M (χ k)) atTop (𝓝 0) :=
    P1222.norm_zero_of_sq (h0.congr fun k => (norm_rv_sq hM _).symm)
  have h3 := h2.inner (tendsto_const_nhds (x := gd (up F))) (𝕜 := ℝ)
  rwa [inner_zero_left] at h3

/-- A test of a window as a test of the plane. -/
def toPlane {M : Window} (ψ : Test M) : PlaneTest := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩

/-- Pythagoras for a projection. -/
theorem dist_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Submodule ℝ E)
    [p.HasOrthogonalProjection] (v : E) {x : E} (hx : x ∈ p) :
    ‖x - p.starProjection v‖ ^ 2 = ‖v - x‖ ^ 2 - (‖v‖ ^ 2 - ‖p.starProjection v‖ ^ 2) := by
  have key : ∀ y ∈ p, ⟪v - p.starProjection v, y⟫ = 0 := fun y hy => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal v) _ hy
  have hb : p.starProjection v ∈ p := Submodule.starProjection_apply_mem _ v
  set b := p.starProjection v
  have e3 : ‖v - x‖ ^ 2 = ‖v - b‖ ^ 2 + ‖b - x‖ ^ 2 := by
    rw [show v - x = (v - b) + (b - x) by abel, norm_add_sq_real, key _ (p.sub_mem hb hx)]; ring
  have e4 : ‖v‖ ^ 2 = ‖v - b‖ ^ 2 + ‖b‖ ^ 2 := by
    conv_lhs => rw [show v = (v - b) + b by abel]
    rw [norm_add_sq_real, key _ hb]; ring
  rw [norm_sub_rev]
  linarith

/-- A Dirichlet function of `D` as a test of `M`. -/
def dirTest {D M : Window} (hDM : D ≤ M) (f : zsSub (points D)) : Test M :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hDM⟩

theorem lapT_dirTest {D M : Window} (hDM : D ≤ M) (f : zsSub (points D)) (z : ℂ) :
    lapT M (dirTest hDM f) z = lap f z := Lib.N37_4Fin.lapT_apply _ z

theorem lap_mem {D M : Window} (hM : Bornology.IsBounded (points M)) (hDM : D ≤ M)
    (f : zsSub (points D)) : tv hM (lapT M (dirTest hDM f)) ∈ part (M := M) D := by
  rw [tv_lap]
  refine Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem ?_)
  exact ⟨f.2.1, f.2.2.1, fun z hz => ⟨hDM (f.2.2.2 hz), f.2.2.2 hz⟩⟩

theorem lap_dist {D M : Window} (hM : Bornology.IsBounded (points M)) (hDM : D ≤ M) (φ : Test M)
    (φ₀ : PlaneTest) (he : ∀ z, φ z = φ₀ z) (f : zsSub (points D)) :
    ‖tv hM (lapT M (dirTest hDM f)) - (part D).starProjection (tv hM φ)‖ ^ 2 =
      greenCov (points D) φ₀ φ₀ - 2 * (∫ w, φ₀ w * f.1 w) + ‖gd (up f)‖ ^ 2 := by
  have he' : (φ : ℂ → ℝ) = φ₀ := funext he
  rw [dist_proj _ _ (lap_mem hM hDM f), part_sq hM hDM, tv_sq, ← map_sub, tv_sq]
  let fM : zsSub (points M) := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hDM⟩
  have h1 : gv (M : Set ℂ) (φ - lapT M (dirTest hDM f)) =
      greenCov (points M) φ₀ φ₀ - 2 * (∫ w, φ₀ w * f.1 w) + ‖gd (up f)‖ ^ 2 := by
    refine Eq.trans ?_ (green_sub_lap (adm hM) φ₀ fM)
    have e : ((φ - lapT M (dirTest hDM f) : Test M) : ℂ → ℝ) = (φ₀ - lap fM : PlaneTest) := by
      funext z
      show φ z - lapT M (dirTest hDM f) z = φ₀ z - lap fM z
      rw [he, lapT_dirTest]; rfl
    show greenCov (points M) _ _ = _
    rw [e]
  rw [h1]
  show greenCov (points M) φ₀ φ₀ - _ + _ - (greenCov (points M) φ φ - greenCov (points D) φ φ) = _
  rw [he']; ring

/-- Tests off `D` near `D` which, together with Dirichlet tests in `D`, exhaust `φ`. -/
theorem exists_off {D O M : Window} (hs : StableWindow D) (hDO : closure (points D) ⊆ points O)
    (hOM : closure (points O) ⊆ points M) (hM : Bornology.IsBounded (points M))
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points D) (hne : (points D).Nonempty)
    {f : ℕ → zsSub (points D)}
    (h1 : Tendsto (fun n => ∫ w, φ w * (f n).1 w) atTop (𝓝 (greenCov (points D) φ φ)))
    (h2 : Tendsto (fun n => ‖gd (up (f n))‖ ^ 2) atTop (𝓝 (greenCov (points D) φ φ))) :
    ∃ ψ : ℕ → PlaneTest, (∀ k, Disjoint (tsupport (ψ k)) (points D) ∧ tsupport (ψ k) ⊆ points O) ∧
      Tendsto (fun k => greenCov (points M) (φ - ψ k - lap (f k) : PlaneTest)
        (φ - ψ k - lap (f k) : PlaneTest)) atTop (𝓝 0) := by
  have hDM' : closure (points D) ⊆ points M := (hDO.trans subset_closure).trans hOM
  have hDM : D ≤ M := subset_closure.trans hDM'
  have hneM : (points M).Nonempty := hne.mono hDM
  let φ' : Test M := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ.trans hDM⟩
  set v := tv hM φ'
  set b := (part D).starProjection v
  let u : ℕ → Test M := fun k => dirTest hDM (f k)
  have k2 : Tendsto (fun k => tv hM (lapT M (u k)) - b) atTop (𝓝 0) := by
    refine P1222.norm_zero_of_sq ?_
    have h := ((tendsto_const_nhds (x := greenCov (points D) φ φ)).sub (h1.const_mul 2)).add h2
    rw [show greenCov (points D) φ φ - 2 * greenCov (points D) φ φ + greenCov (points D) φ φ = 0 by
      ring] at h
    exact h.congr fun k => (lap_dist hM hDM φ' φ (fun _ => rfl) (f k)).symm
  have hm := outer_mem hM hneM hs hDM' O.isOpen hDO φ' hφ
  have k3 : ∀ k : ℕ, ∃ ψ : Test M, ψ ∈ ring M D (points O) ∧ ‖(v - b) - tv hM ψ‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    have hm' : v - b ∈ closure (((ring M D (points O)).map (tv hM) :
        Submodule ℝ _) : Set (gradClosure (M : Set ℂ) (zeroSpace M))) := by
      rw [← Submodule.topologicalClosure_coe]; exact hm
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, h⟩ := Metric.mem_closure_iff.1 hm' _ (Nat.one_div_pos_of_nat (n := k) (α := ℝ))
    exact ⟨ψ, hψ, by rwa [dist_eq_norm] at h⟩
  choose ψ hψ hψ' using k3
  have k4 : Tendsto (fun k => (v - b) - tv hM (ψ k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hψ' k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun k => toPlane (ψ k), fun k => ⟨P1222.mem_offS.1 (hψ k).1, (hψ k).2⟩, ?_⟩
  have k5 := (k4.sub k2).norm.pow 2
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at k5
  refine k5.congr fun k => ?_
  have e : v - b - tv hM (ψ k) - (tv hM (lapT M (u k)) - b) = tv hM (φ' - ψ k - lapT M (u k)) := by
    rw [map_sub, map_sub]; abel
  rw [e, tv_sq]
  have e' : ((φ' - ψ k - lapT M (u k) : Test M) : ℂ → ℝ) =
      (φ - toPlane (ψ k) - lap (f k) : PlaneTest) := by
    funext z
    show φ z - ψ k z - lapT M (u k) z = φ z - ψ k z - lap (f k) z
    rw [lapT_dirTest]
  show greenCov (points M) _ _ = _
  rw [e']

/-- **The kept part is read off `D`, near `D`.** -/
theorem exterior_tests {D O : Window} (hs : StableWindow D) (hO : Bornology.IsBounded (points O))
    (hDO : closure (points D) ⊆ points O) (P : AuxiliaryProjection D)
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points D) :
    ∃ ψ : ℕ → PlaneTest, (∀ k, Disjoint (tsupport (ψ k)) (points D) ∧ tsupport (ψ k) ⊆ points O) ∧
      ∀ᵐ J ∂auxiliaryLaw, ∀ T, IsRealLift J T →
        Tendsto (fun k => T (ψ k)) atTop (𝓝 (T φ - P.map T φ)) := by
  by_cases hne : (points D).Nonempty
  swap
  · have hφ0 : φ = 0 := by
      ext z
      exact image_eq_zero_of_notMem_tsupport fun hz => hne ⟨z, hφ hz⟩
    refine ⟨fun _ => 0, fun k => ?_, ae_of_all _ fun J T _ => ?_⟩
    · have : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
      rw [this]; exact ⟨disjoint_bot_left, empty_subset _⟩
    · rw [hφ0]; simp only [map_zero, sub_zero]; exact tendsto_const_nhds
  obtain ⟨R, hR⟩ := hO.isCompact_closure.isBounded.subset_ball 0
  let M : Window := ⟨ball 0 R, isOpen_ball⟩
  have hM : Bornology.IsBounded (points M) := isBounded_ball
  obtain ⟨f, h1, h2, h3⟩ := exists_tests (zbAdmissible_of_isBounded hs.bounded) P φ
  obtain ⟨ψ, h4, h5⟩ := exists_off (M := M) hs hDO hR hM φ hφ hne h1 h2
  obtain ⟨PM⟩ := exists_auxiliaryProjection M (adm hM)
  obtain ⟨s, hs', h6⟩ := noise_tends PM.noise
    (PM.measurable.comp (Lib.N21_2Fin.measurable_rep commonPeriod_pos)) _ h5
  refine ⟨fun k => ψ (s k), fun k => h4 _, ?_⟩
  filter_upwards [h3, h6, PM.harmonic] with J a1 a2 a3 T hT
  obtain ⟨c, hc, hG⟩ := lift_sub PM hT
  obtain ⟨g, hg, hr⟩ := a3
  set χ : ℕ → PlaneTest := fun k => φ - ψ (s k) - lap (f (s k)) with hχ
  have hDO' : points D ⊆ closure (points O) := (subset_closure.trans hDO).trans subset_closure
  have hsup : ∀ k, tsupport (χ k) ⊆ closure (points O) := fun k => by
    refine (tsupport_sub _ _).trans (union_subset ((tsupport_sub _ _).trans (union_subset ?_ ?_)) ?_)
    · exact hφ.trans hDO'
    · exact (h4 _).2.trans subset_closure
    · exact ((tsupport_lap _).trans (f (s k)).2.2.2).trans hDO'
  have hg' : Harmonic (points M) fun z => g z + c * commonPeriod := fun z hz =>
    (hg z hz).add (InnerProductSpace.harmonicAt_const _)
  have k1 := harmonic_small (adm hM) hg' hO.isCompact_closure hR hsup (h5.comp hs'.tendsto_atTop)
  have k2 : ∀ k, T (χ k) = PM.map J.rep (χ k) + ∫ z, (g z + c * commonPeriod) * χ k z := by
    intro k
    have e1 : J.rep (χ k) - PM.map J.rep (χ k) = ∫ z, g z * χ k z := hr (χ k) ((hsup k).trans hR)
    have e2 : ∫ z, (g z + c * commonPeriod) * χ k z =
        (∫ z, g z * χ k z) + c * commonPeriod * mass (χ k) := by
      have i1 : Integrable fun z => g z * χ k z := by
        refine Continuous.integrable_of_hasCompactSupport ?_ (χ k).hasCompactSupport.mul_left
        refine continuous_iff_continuousAt.2 fun z => ?_
        by_cases hz : z ∈ tsupport (χ k)
        · exact (HarmonicAt.analyticAt (hg z (hR (hsup k hz)))).continuousAt.mul (χ k).continuous.continuousAt
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport (χ k)).isOpen_compl.mem_nhds hz] with y hy
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      simp only [add_mul]
      rw [integral_add i1 (((χ k).continuous.integrable_of_hasCompactSupport
        (χ k).hasCompactSupport).const_mul _), integral_const_mul]
      rfl
    rw [e2, hc, Lib.N25_2Pin.shift_apply, ← e1]; ring
  have k3 : Tendsto (fun k => T (χ k)) atTop (𝓝 0) := by
    have h := a2.add k1
    rw [add_zero] at h
    exact h.congr fun k => (k2 k).symm
  have k4 := ((tendsto_const_nhds (x := T φ)).sub ((a1 T hT).comp hs'.tendsto_atTop)).sub k3
  rw [sub_zero] at k4
  refine k4.congr fun k => ?_
  show T φ - T (lap (f (s k))) - T (φ - ψ (s k) - lap (f (s k))) = T (ψ (s k))
  rw [map_sub, map_sub]; ring

end CriticalFK.P1305
