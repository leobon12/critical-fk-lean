import CriticalFK.P25Chart
import CriticalFK.S43Defs
import CriticalFK.P201Window
import IGBlueprint.Lib.N29_1BankPush
import IGBlueprint.Lib.N42_1ComponentCutoff
import IGBlueprint.Lib.N4_1NoiseTransport
import InteractingSLE.WangWu.UnboundedComponent

/-! P1136: tests pushed through a random chart, the image window, cutoffs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.Reversal
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped Classical ENNReal
namespace CriticalFK.P1136
open IGBlueprint.Lib S10

variable {U W : Window} {f : ℂ → ℂ}

/-- A test of the half-plane, pushed by a chart of a part of the window. -/
def up (U : Window) (hf : IsConformalBijection f (points hWin) (points W)) (ψ : HTest) : Test U :=
  testIncl W U (confPushTest (U := hWin) (V := W) hf ψ)

theorem coe_up (hW : W ≤ U) (hf : IsConformalBijection f (points hWin) (points W)) (ψ : HTest) :
    (up U hf ψ : ℂ → ℝ) = confPushTest (U := hWin) (V := W) hf ψ := coe_testIncl hW _

theorem up_smul (hf : IsConformalBijection f (points hWin) (points W)) (t : ℝ) (ψ : HTest) :
    up U hf (t • ψ) = t • up U hf ψ := by
  unfold up; rw [map_smul, map_smul]

theorem integral_up (hW : W ≤ U) (hf : IsConformalBijection f (points hWin) (points W))
    (ψ : HTest) (u : ℂ → ℝ) : ∫ y, u y * up U hf ψ y = ∫ x, u (f x) * ψ x := by
  rw [coe_up hW]
  exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest
    (U := hWin) (V := W) hf ψ u

/-- Every test supported in the image domain is a pushed test. -/
theorem exists_up (hW : W ≤ U) (hf : IsConformalBijection f (points hWin) (points W)) (φ : Test U)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points W) : ∃ ψ : HTest, up U hf ψ = φ ∧
      tsupport (ψ : ℂ → ℝ) ⊆ H ∩ f ⁻¹' tsupport (φ : ℂ → ℝ) := by
  let φ' : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hi := inverse_conformal (U := hWin) (V := W) hf
  refine ⟨confPushTest hi φ', ?_, ?_⟩
  · refine DFunLike.coe_injective ?_
    rw [coe_up hW, confPushTest_inverse_right (U := hWin) (V := W) hf φ']
    rfl
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := InteractingSLE.WangWu.tsupport_confPushTest_subset hi φ' hz
    have hwW : w ∈ points W := hφ hw
    have hzH : Function.invFunOn f (hWin : Set ℂ) w ∈ (hWin : Set ℂ) := hi.2.mapsTo hwW
    refine ⟨hzH, ?_⟩
    have h1 : w ∈ f '' (hWin : Set ℂ) := hf.2.image_eq.symm ▸ hwW
    change f (Function.invFunOn f (hWin : Set ℂ) w) ∈ tsupport (φ : ℂ → ℝ)
    rw [Function.invFunOn_eq h1]
    exact hw

theorem image_isOpen (hf : IsConformalBijection f (points hWin) (points W)) {V : Set ℂ}
    (hV : IsOpen V) (hVH : V ⊆ H) : IsOpen (f '' V) :=
  P25.Disc.isOpen_image hV (hf.1.mono hVH) (hf.2.injOn.mono hVH)

theorem cov_up (hW : W ≤ U) (hf : IsConformalBijection f (points hWin) (points W)) {V : Set ℂ}
    (hV : IsOpen V) (hVH : V ⊆ H) (ψ : HTest) :
    greenCov (f '' V) (up U hf ψ) (up U hf ψ) = greenCov V ψ ψ := by
  rw [coe_up hW]
  exact N4_1.greenCov_subdomain_transport (U := hWin) (V := W) hf hVH hV (image_isOpen hf hV hVH) rfl ψ ψ

/-- The image of a window in the half-plane under a chart. -/
def img (f : ℂ → ℂ) (V : Window) : Window :=
  if h : IsOpen (f '' (points V ∩ H)) then ⟨f '' (points V ∩ H), h⟩ else ⊥

theorem points_img (hf : IsConformalBijection f (points hWin) (points W)) (V : Window) :
    points (img f V) = f '' (points V ∩ H) := by
  have h := image_isOpen hf (V.isOpen.inter QuantumZipper.isOpen_H) inter_subset_right
  have e : img f V = ⟨f '' (points V ∩ H), h⟩ := dite_eq_left h
  rw [e]; rfl

theorem img_le (hf : IsConformalBijection f (points hWin) (points W)) (V : Window) :
    img f V ≤ W := by
  change points (img f V) ⊆ points W
  rw [points_img hf]
  rintro _ ⟨z, hz, rfl⟩
  exact hf.2.mapsTo hz.2

theorem bl_ball (n : ℕ) : ∃ (z : ℂ) (r : ℝ), 0 < r ∧ (P201.bl n : Set ℂ) = Metric.ball z r := by
  have h := P201.bl_pair (Nat.unpair n).1 (Nat.unpair n).2
  rw [Nat.pair_unpair] at h
  exact ⟨_, _, by positivity, h⟩

section Family
variable {X : Type} [MeasurableSpace X] {W : X → Window} {f : X → ℂ → ℂ}
  (hf : ∀ x, IsConformalBijection (f x) (points hWin) (points (W x)))
  (hm : ∀ z ∈ H, Measurable fun x => f x z)
include hf hm

/-- The image window is a Borel function of the chart and the window. -/
theorem measurable_img (hWm : Measurable W) :
    Measurable fun q : X × Window => img (f q.1) q.2 := by
  refine P201.meas_win_iff fun n => ?_
  let A (m : ℕ) : Set X := {x | ∀ k : ℕ, rationalPoint k ∈ P201.bl m →
    f x (rationalPoint k) ∈ (P201.bl n : Set ℂ)}
  have hA (m : ℕ) (hmH : (P201.bl m : Set ℂ) ⊆ H) : MeasurableSet (A m) := by
    refine measurableSet_setOfPred.2 (Measurable.forall fun k => ?_)
    by_cases hk : rationalPoint k ∈ P201.bl m
    · simp only [hk, forall_true_left]
      exact measurableSet_setOfPred.1 ((hm _ (hmH hk)) (P201.bl n).isOpen.measurableSet)
    · simp only [hk, false_imp_iff]; exact measurable_const
  have e : {q : X × Window | (P201.bl n : Set ℂ) ⊆ points (img (f q.1) q.2)} =
      (Prod.fst ⁻¹' {x | (P201.bl n : Set ℂ) ⊆ points (W x)}) ∩
        ⋂ m : {m : ℕ // (P201.bl m : Set ℂ) ⊆ H},
          ((A m)ᶜ ×ˢ univ) ∪ (univ ×ˢ {V : Window | (P201.bl m : Set ℂ) ⊆ points V}) := by
    ext ⟨x, V⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_union, mem_prod,
      mem_univ, and_true, true_and, mem_compl_iff, Subtype.forall]
    rw [points_img (hf x)]
    constructor
    · intro h
      refine ⟨h.trans ?_, fun m hmH => ?_⟩
      · rintro _ ⟨z, hz, rfl⟩; exact (hf x).2.mapsTo hz.2
      by_cases hx : x ∈ A m
      · refine Or.inr fun w hw => ?_
        -- the image of the ball is an open part of the closed ball
        have hcl : f x '' (P201.bl m : Set ℂ) ⊆ closure (P201.bl n : Set ℂ) := by
          rintro _ ⟨v, hv, rfl⟩
          have hc : ContinuousWithinAt (f x) (P201.bl m : Set ℂ) v :=
            ((hf x).1.continuousOn.mono hmH) v hv
          have hd : v ∈ closure ((P201.bl m : Set ℂ) ∩ range rationalPoint) := by
            refine mem_closure_iff_nhds.2 fun t ht => ?_
            obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
              (Filter.inter_mem ht ((P201.bl m).isOpen.mem_nhds hv))
            obtain ⟨k, hk⟩ := P201.rat_dense (z := v) hε
            exact ⟨rationalPoint k, (hb hk).1, (hb hk).2, k, rfl⟩
          have h1 := (hc.mono (inter_subset_left (t := range rationalPoint))).mem_closure_image hd
          refine closure_mono ?_ h1
          rintro _ ⟨_, ⟨hk1, k, rfl⟩, rfl⟩
          exact hx k hk1
        have ho := image_isOpen (hf x) (P201.bl m).isOpen hmH
        have hin := ho.subset_interior_iff.2 hcl
        obtain ⟨c, r, hr, hbe⟩ := bl_ball n
        rw [hbe, closure_ball _ hr.ne', interior_closedBall _ hr.ne', ← hbe] at hin
        obtain ⟨u, hu, he⟩ := h (hin ⟨w, hw, rfl⟩)
        exact (hf x).2.injOn hu.2 (hmH hw) he ▸ hu.1
      · exact Or.inl hx
    · rintro ⟨h1, h2⟩ y hy
      obtain ⟨w, hw, rfl⟩ := (hf x).2.surjOn (h1 hy)
      have ho : IsOpen (H ∩ f x ⁻¹' (P201.bl n : Set ℂ)) :=
        (hf x).1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H (P201.bl n).isOpen
      obtain ⟨m, hm1, hm2⟩ := P201.exists_bl ho ⟨hw, hy⟩
      have hA' : x ∈ A m := fun k hk => (hm2 hk).2
      rcases h2 m (hm2.trans inter_subset_left) with h | h
      · exact (h hA').elim
      · exact ⟨w, ⟨h hm1, hw⟩, rfl⟩
  rw [e]
  refine (measurable_fst (hWm (P201.meas_sub (P201.bl n).isOpen))).inter
    (MeasurableSet.iInter fun m => ?_)
  exact ((hA m m.2).compl.prod MeasurableSet.univ).union
    (MeasurableSet.univ.prod (P201.meas_sub (P201.bl m).isOpen))

/-- The value of a pushed test at a fixed point is measurable in the chart. -/
theorem measurable_up_eval (hWm : Measurable W) (hW : ∀ x, W x ≤ U) (ψ : HTest) (y : ℂ) :
    Measurable fun x => up U (hf x) ψ y := by
  let I := fun x => Function.invFunOn (f x) (points hWin)
  have hI : Measurable I := Measurable.of_eval fun z =>
    N29_2.measurable_invFunOn_chart (V := hWin) (fun x => (hf x).1.continuousOn)
      (fun x => (hf x).2.injOn) hm z
  have hS : MeasurableSet {x | y ∈ points (W x)} := hWm (P201.meas_mem y)
  have hE : (fun x => up U (hf x) ψ y) = {x | y ∈ points (W x)}.indicator
      fun x => ‖N29_2.derivativeRead (I x) y‖ ^ 2 * ψ (I x y) := by
    funext x
    rw [coe_up (hW x)]
    by_cases hy : y ∈ points (W x)
    · rw [indicator_of_mem (show x ∈ {x | y ∈ points (W x)} from hy)]
      have hd : N29_2.derivativeRead (I x) y = deriv (I x) y :=
        N29_2.derivativeRead_eq ((inverse_conformal (U := hWin) (V := W x)
          (hf x)).1.differentiableAt ((W x).isOpen.mem_nhds hy))
      rw [hd]
      exact SmallGammaGeodesics.CC.confPullFun_of_mem hy
    · rw [indicator_of_notMem (show x ∉ {x | y ∈ points (W x)} from hy)]
      exact SmallGammaGeodesics.CC.confPullFun_of_notMem hy
  rw [hE]
  exact ((((N29_2.measurable_derivativeRead y).comp hI).norm.pow_const 2).mul
    (ψ.continuous.measurable.comp ((measurable_pi_apply y).comp hI))).indicator hS

end Family

/-- Tests of the window are approximated by tests of an open part in the
Green form of every smaller open set. -/
theorem exists_cut (hU : S43.BoundedDisk U) (hW : W ≤ U) (φ : Test U) :
    ∃ φn : ℕ → Test U, (∀ n, tsupport (φn n : ℂ → ℝ) ⊆ points W) ∧
      ∀ V : Window, V ≤ W →
        Tendsto (fun n => greenCov (points V) (φn n - φ : Test U) (φn n - φ : Test U)) atTop (𝓝 0) ∧
        Tendsto (fun n => greenCov (points V) (φn n) (φn n)) atTop (𝓝 (greenCov (points V) φ φ)) := by
  obtain ⟨q, hq⟩ := P25.exists_chart hU
  obtain ⟨ψ, hψ, -⟩ := exists_up le_rfl hq φ φ.tsupport_subset
  have ho (V : Window) : IsOpen (H ∩ q ⁻¹' points V) :=
    hq.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H V.isOpen
  let C : Window := ⟨H ∩ q ⁻¹' points W, ho W⟩
  obtain ⟨a, b, ha, hb, hab⟩ := N42_1ComponentCutoff.exists_component_tests C ⊥
    inter_subset_left bot_le (by simp [points]) ψ
  have hb0 (n : ℕ) : b n = 0 := by
    refine DFunLike.coe_injective (funext fun z => ?_)
    exact image_eq_zero_of_notMem_tsupport fun h => (hb n h).elim
  have hz (θ : HTest) : (θ : ℂ → ℝ) + ((0 : HTest) : ℂ → ℝ) = θ := add_zero _
  simp only [hb0, hz] at hab
  have him (V : Window) (hV : V ≤ U) : q '' (H ∩ q ⁻¹' points V) = points V := by
    rw [image_inter_preimage, show q '' H = points U from hq.2.image_eq]
    exact inter_eq_right.2 hV
  refine ⟨fun n => up U hq (a n), fun n => ?_, fun V hV => ?_⟩
  · rw [coe_up le_rfl]
    refine (InteractingSLE.WangWu.tsupport_confPushTest_subset (U := hWin) (V := U) hq (a n)).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (ha n hz).2
  · obtain ⟨h1, h2⟩ := hab (H ∩ q ⁻¹' points V) (ho V)
      (fun z hz => Or.inl ⟨hz.1, hV hz.2⟩)
    have hc (θ : HTest) : greenCov (points V) (up U hq θ) (up U hq θ) =
        greenCov (H ∩ q ⁻¹' points V) θ θ := by
      rw [← cov_up le_rfl hq (ho V) inter_subset_left, him V (hV.trans hW)]
    have hs (n : ℕ) : up U hq (a n) - φ = up U hq (a n - ψ) := by
      rw [← hψ]; unfold up; rw [map_sub, map_sub]
    constructor
    · simp only [hs, hc]; exact h1
    · simp only [hc]; rw [← hψ, hc]; exact h2

end CriticalFK.P1136
