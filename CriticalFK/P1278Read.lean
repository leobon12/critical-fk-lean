import CriticalFK.P1205Tests
import CriticalFK.P1205Code
import CriticalFK.P38NullTransfer
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-! P1278: measurability up to null sets. A function of the field on a random window is read from
the values of the field on countably many tests which are cut off inside this window. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1278
open S10 P38 P203 P1205

/-- The record `ℰ` up to null sets of `M`. -/
abbrev ev {X : Type} [mX : MeasurableSpace X] (ℰ : MeasurableSpace X) (M : @Measure X mX) :
    MeasurableSpace X := eventuallyMeasurableSpace ℰ (ae M)

section Ev
variable {X Y : Type} {ℰ : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace Y]
  {M : Measure X}

theorem ev_congr {f g : X → Y} (hg : Measurable[ev ℰ M] g) (h : f =ᵐ[M] g) :
    Measurable[ev ℰ M] f :=
  EventuallyMeasurable.congr (m := ℰ) (l := ae M) hg h

theorem ev_of {f g : X → Y} (hg : Measurable[ℰ] g) (h : f =ᵐ[M] g) : Measurable[ev ℰ M] f :=
  ev_congr (hg.mono le_eventuallyMeasurableSpace le_rfl) h

/-- **A saturated function is read from the code.** -/
theorem read_code [StandardBorelSpace X] {T : Type} [TopologicalSpace T] [T2Space T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] {Φ : X → T}
    (hΦ : Measurable Φ) {G : X → Y} (hG : Measurable G) {A : Set X} (hA : ∀ᵐ x ∂M, x ∈ A)
    (hs : ∀ x ∈ A, ∀ y ∈ A, Φ x = Φ y → G x = G y) (hE : Measurable[ev ℰ M] Φ) :
    Measurable[ev ℰ M] G := by
  let B : Set X := (toMeasurable M Aᶜ)ᶜ
  have hB : MeasurableSet B := (measurableSet_toMeasurable _ _).compl
  have hBA : B ⊆ A := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  have hBM : ∀ᵐ x ∂M, x ∈ B := by
    have h1 : M (toMeasurable M Aᶜ) = 0 := (measure_toMeasurable _).trans hA
    refine mem_ae_iff.2 ?_
    show M Bᶜ = 0
    rwa [compl_compl]
  intro C hC
  have h1 : AnalyticSet (Φ '' (G ⁻¹' C ∩ B)) := ((hG hC).inter hB).analyticSet_image hΦ
  have h2 : AnalyticSet (Φ '' ((G ⁻¹' C)ᶜ ∩ B)) := ((hG hC).compl.inter hB).analyticSet_image hΦ
  obtain ⟨u, hu1, hu2, hu⟩ := h1.measurablySeparable h2 (by
    rw [disjoint_left]
    rintro _ ⟨x, ⟨hx, hxB⟩, rfl⟩ ⟨y, ⟨hy, hyB⟩, he⟩
    refine hy ?_
    show G y ∈ C
    rw [hs y (hBA hyB) x (hBA hxB) he]
    exact hx)
  refine EventuallyMeasurableSet.congr (m := ℰ) (l := ae M) (hE hu) ?_
  filter_upwards [hBM] with x hx
  refine propext ⟨fun h => hu1 (mem_image_of_mem _ ⟨h, hx⟩), fun h => ?_⟩
  by_contra h'
  exact hu2.le_bot ⟨mem_image_of_mem _ ⟨h', hx⟩, h⟩

end Ev

/-- Multiplication by a smooth function is continuous on tests of any window. -/
def mulU (U : Window) (χ : PlaneTest) : Test U →L[ℝ] Test U :=
  TestFunction.limitCLM ℝ (fun φ => cutT φ χ)
    (fun _ hK => (TestFunction.ofSupportedInCLM ℝ hK).comp
      (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) χ.contDiff))
    (fun _ _ _ => by ext; rfl)

theorem mulU_apply (U : Window) (χ : PlaneTest) (φ : Test U) : mulU U χ φ = cutT φ χ := rfl

/-- The test number `j`, cut off inside `V`. -/
def tst (χ : ℕ → Window → PlaneTest) (U V : Window) (j : LQGMetric.CoordJ) (k : ℕ) : Test U :=
  cutT (LQGMetric.comb U j) (χ k V)

/-- The cut-off tests determine the field in the window. -/
theorem restrict_eq {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {U V : Window} (hV : V ≤ U)
    (hb : Bornology.IsBounded (points V)) {h k : Fld U}
    (he : ∀ j n, h (tst χ U V j n) = k (tst χ U V j n)) :
    restrictField V h = restrictField V k := by
  apply Lib.N25_2.fld_ext
  intro φ
  rw [Lib.N2_3R.restrictField_apply hV, Lib.N2_3R.restrictField_apply hV]
  have hs : tsupport (asTest U φ) ⊆ points V := by
    rw [Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hV)]
    exact φ.tsupport_subset
  obtain ⟨n, hn⟩ := (hχ.compact V hb _ (asTest U φ).hasCompactSupport.isCompact hs).exists
  obtain ⟨c, hc⟩ := Lib.N21_2.exists_comb_tendsto_all (asTest U φ)
  have h1 := ((mulU U (χ n V)).continuous.tendsto (asTest U φ)).comp hc
  rw [mulU_apply, cutT_eq hn] at h1
  have h2 := (h.continuous.tendsto _).comp h1
  have h3 := (k.continuous.tendsto _).comp h1
  exact tendsto_nhds_unique h2 (h3.congr fun m => (he (c m) n).symm)

/-- A family of variables evaluated at a random cut-off test. -/
theorem measurable_at {X : Type} {ℰ : MeasurableSpace X} {χ : ℕ → Window → PlaneTest}
    (hχ : IsCut χ) {U : Window} {O : X → Window} (hO : Measurable[ℰ] O) {F : Test U → X → ℝ}
    (hF : ∀ ψ, Measurable[ℰ] (F ψ)) (φ : Test U) (k : ℕ) :
    Measurable[ℰ] fun x => F (cutT φ (χ k (O x))) x := by
  intro E hE
  have he : (fun x => F (cutT φ (χ k (O x))) x) ⁻¹' E =
      ⋃ f ∈ range (χ k), (O ⁻¹' {D | χ k D = f}) ∩ F (cutT φ f) ⁻¹' E := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, mem_range]
    constructor
    · exact fun h => ⟨_, ⟨O x, rfl⟩, rfl, h⟩
    · rintro ⟨f, -, h1, h2⟩
      rwa [h1]
  rw [he]
  exact MeasurableSet.biUnion (hχ.countable k) fun f _ =>
    (hO (hχ.measurable k f)).inter (hF (cutT φ f) hE)

/-- The part of the field in a random window is observable. -/
theorem measurable_innU {X : Type} {ℰ : MeasurableSpace X} {χ : ℕ → Window → PlaneTest}
    (hχ : IsCut χ) {U : Window} {O : X → Window} (hO : Measurable[ℰ] O) {L : X → Fld U}
    (hL : Measurable[ℰ] L) (φ : Test U) : Measurable[ℰ] fun x => inn χ (O x) φ (L x) :=
  measurable_limUnder fun k => measurable_at hχ hO (F := fun ψ x => L x ψ)
    (fun ψ => (LQGMetric.measurable_distOn_apply ψ).comp hL) φ k

/-- On a window which does not meet `D` the part of the field in `D` vanishes. -/
theorem inn_off {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {U D V : Window}
    (hd : Disjoint (points V) (points D)) {ψ : Test U} (hψ : ∀ z ∉ points V, ψ z = 0) (h : Fld U) :
    inn χ D ψ h = 0 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun k => ?_)
  have h0 : cutT ψ (χ k D) = 0 := by
    refine TestFunction.ext fun z => ?_
    show ψ z * χ k D z = 0
    by_cases hz : z ∈ points V
    · rw [image_eq_zero_of_notMem_tsupport fun h => hd.le_bot ⟨hz, hχ.sub k D h⟩, mul_zero]
    · rw [hψ z hz, zero_mul]
  rw [h0, map_zero]

theorem tst_off {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (U V : Window) (j : LQGMetric.CoordJ)
    (k : ℕ) : ∀ z ∉ points V, tst χ U V j k z = 0 := fun z hz => by
  show LQGMetric.comb U j z * χ k V z = 0
  rw [image_eq_zero_of_notMem_tsupport fun h => hz (hχ.sub k V h), mul_zero]

/-- A real code of a window. -/
def wcode (V : Window) (n : ℕ) : ℝ := if (P201.bl n : Set ℂ) ⊆ points V then 1 else 0

theorem measurable_wcode : Measurable wcode := measurable_pi_iff.2 fun n =>
  Measurable.ite (P201.meas_sub (P201.bl n).isOpen) measurable_const measurable_const

theorem wcode_inj {V W : Window} (h : wcode V = wcode W) : V = W := by
  have h1 (n : ℕ) : (P201.bl n : Set ℂ) ⊆ points V ↔ (P201.bl n : Set ℂ) ⊆ points W := by
    have := congrFun h n
    unfold wcode at this
    split_ifs at this with a b b
    · exact ⟨fun _ => b, fun _ => a⟩
    · norm_num at this
    · norm_num at this
    · exact ⟨fun h => (a h).elim, fun h => (b h).elim⟩
  refine TopologicalSpace.Opens.ext (Subset.antisymm (fun z hz => ?_) fun z hz => ?_)
  · obtain ⟨i, hi, hs⟩ := P201.exists_bl V.isOpen hz
    exact (h1 i).1 hs hi
  · obtain ⟨i, hi, hs⟩ := P201.exists_bl W.isOpen hz
    exact (h1 i).2 hs hi

end CriticalFK.P1278
