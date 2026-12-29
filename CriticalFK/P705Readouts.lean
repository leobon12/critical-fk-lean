import CriticalFK.P705Fields

/-! P705: small readouts for the conversion: kernels of readouts, moved profiles, zoomed fields, ratio of scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

section Kernels
variable {A V F Y Y' : Type*} [MeasurableSpace A] [MeasurableSpace V] [MeasurableSpace F] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Y'] [StandardBorelSpace Y'] [Nonempty Y']
  {S : Measure A} [IsFiniteMeasure S] {v : A → V} {Z : A → Y} {f : V → F} {H : Y → Y'}

/-- A readout of an output whose kernel is a function of the fields has the same property. -/
theorem kernel_readout (hv : AEMeasurable v S) (hZ : AEMeasurable Z S) (hf : Measurable f) (hH : Measurable H)
    (hk : ∀ᵐ a ∂S, condDistrib Z v S (v a) = condDistrib Z (f ∘ v) S (f (v a))) :
    ∀ᵐ a ∂S, condDistrib (H ∘ Z) v S (v a) = condDistrib (H ∘ Z) (f ∘ v) S (f (v a)) := by
  have hfv : AEMeasurable (f ∘ v) S := hf.comp_aemeasurable hv
  filter_upwards [hk, ae_of_ae_map hv (condDistrib_comp hv hZ hH), ae_of_ae_map hfv (condDistrib_comp hfv hZ hH)]
    with a h1 h2 h3
  rw [h2, Kernel.map_apply _ hH, h1, ← Kernel.map_apply _ hH]
  exact h3.symm

/-- The same on the law of the input. -/
theorem kernel_on_law (hv : AEMeasurable v S) (hf : Measurable f)
    (hk : ∀ᵐ a ∂S, condDistrib Z v S (v a) = condDistrib Z (f ∘ v) S (f (v a))) :
    ∀ᵐ p ∂S.map v, condDistrib Z v S p = condDistrib Z (f ∘ v) S (f p) :=
  (ae_map_iff hv (measurableSet_kernel_eq (condDistrib Z v S).measurable
    ((condDistrib Z (f ∘ v) S).comap f hf).measurable)).2 hk

end Kernels

/-- Passage profiles at the first unit. -/
def firstPassage (v : SurfaceProfiles) : PassageProfiles := (fun q => (v 0 q).1.1,fun q => (v 0 q).1.2)

theorem firstPassage_measurable : Measurable firstPassage := by
  have h (q : ℕ) : Measurable fun v : SurfaceProfiles => v 0 q := by
    have h1 : Measurable fun v : SurfaceProfiles => v 0 := measurable_pi_apply 0
    exact (measurable_pi_apply q).comp h1
  exact (Measurable.of_eval fun q => (h q).fst.fst).prodMk (Measurable.of_eval fun q => (h q).fst.snd)

/-- Profiles of the tests in K. -/
def readTests (K : Set ℂ) (p : PassageProfiles) : PassageProfiles :=
  (fun q => p.1 (supportCoordinate K q),fun q => p.2 (supportCoordinate K q))

/-- Moved profiles of the tests in K, in other units. -/
def readMoved (z a : ℂ) (K : Set ℂ) (u : ℝ≥0∞) (p : PassageProfiles) : PassageProfiles :=
  (fun q => movedTest z a p.1 (supportCoordinate K q) / u,fun q => movedTest z a p.2 (supportCoordinate K q) / u)

theorem readTests_measurable (K : Set ℂ) : Measurable (readTests K) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

theorem readMoved_measurable (z a : ℂ) (K : Set ℂ) (u : ℝ≥0∞) : Measurable (readMoved z a K u) := by
  have h (q : ℕ) : Measurable fun p : ℕ → ℝ≥0∞ => movedTest z a p q :=
    Measurable.iSup fun q' => Measurable.iSup fun _ => measurable_pi_apply q'
  exact (Measurable.of_eval fun _ => ((h _).comp measurable_fst).div_const u).prodMk
    (Measurable.of_eval fun _ => ((h _).comp measurable_snd).div_const u)

/-- Moved profiles, read from the profiles of the tests in K'. -/
def readCompact (z a : ℂ) (K K' : Set ℂ) (v : SurfaceProfiles) : SurfaceProfiles := fun l q =>
  ⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K q)) (testCode q')) (_ : testSupport q' ⊆ K'), v l q'

theorem iSup_pair_measurable {ι : Sort*} [Countable ι] {f : ι → SurfaceProfiles → (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)}
    (hf : ∀ i, Measurable (f i)) : Measurable fun v => ⨆ i, f i v := by
  have h1 : (fun v => ⨆ i, f i v) = fun v =>
      ((⨆ i, (f i v).1.1,⨆ i, (f i v).1.2),(⨆ i, (f i v).2.1,⨆ i, (f i v).2.2)) := by
    funext v
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only [Prod.fst_iSup, Prod.snd_iSup]
  rw [h1]
  exact ((Measurable.iSup fun i => (hf i).fst.fst).prodMk (Measurable.iSup fun i => (hf i).fst.snd)).prodMk
    ((Measurable.iSup fun i => (hf i).snd.fst).prodMk (Measurable.iSup fun i => (hf i).snd.snd))

theorem readCompact_measurable (z a : ℂ) (K K' : Set ℂ) : Measurable (readCompact z a K K') := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun q => ?_
  refine iSup_pair_measurable fun q' => iSup_pair_measurable fun _ => iSup_pair_measurable fun _ => ?_
  have h1 : Measurable fun v : SurfaceProfiles => v l := measurable_pi_apply l
  exact (measurable_pi_apply q').comp h1

section Readings
variable {Ω : Type} [MeasurableSpace Ω]

theorem moved_reading {T T' : CostUnits} {l : ℝ} (hl : 0 < l) (h : Rescaled T T' l) (y : RawSurfaceData Ω)
    (z a : ℂ) (K : Set ℂ) (ω : Ω) :
    firstPassage (movedProfiles z a K (surfaceProfiles .marks y T' ω)) =
      readMoved z a K (ENNReal.ofReal l) (surfacePassage .marks y T ω) := by
  refine Prod.ext ?_ ?_ <;> funext q <;>
    simp only [firstPassage, movedProfiles, readMoved, movedTest, surfacePassage, Prod.fst_iSup, Prod.snd_iSup,
      profiles_rescaled hl h, ENNReal.iSup_div]

theorem compact_reading {z a : ℂ} {K K' : Set ℂ} {y : RawSurfaceData Ω} {T : CostUnits} {ω : Ω}
    (h : ∀ l q, movedProfiles z a K (surfaceProfiles .marks y T ω) l q =
      ⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K q)) (testCode q')) (_ : testSupport q' ⊆ K'),
        surfaceProfiles .marks y T ω l q') :
    movedProfiles z a K (surfaceProfiles .marks y T ω) =
      readCompact z a K K' (restrictProfiles K' (surfaceProfiles .marks y T ω)) := by
  funext l q
  rw [h l q]
  refine iSup_congr fun q' => iSup_congr fun _ => iSup_congr fun h3 => ?_
  rw [restrictProfiles, supportCoordinate_exact K' q' h3]

end Readings

theorem affine_conf (U : Window) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : MoT.Conf (fun w => z + a * w) U ⊤ :=
  ⟨by fun_prop, fun _ _ _ _ h => mul_left_cancel₀ ha (add_left_cancel h), fun _ _ => trivial⟩

theorem zoomFields_measurable (hW : WallsLocal) (z : ℂ) {a : ℂ} (ha : a ≠ 0) (τ : ℝ) :
    Measurable (zoomFields z a τ) :=
  (P02.measurable_shift.comp (((MoT.S03F1.measurable_comp (affine_conf ⊤ z ha)).comp measurable_fst).prodMk
    measurable_const)).prodMk ((hW.1 z a ha).1.comp measurable_snd)

/-- Scales of two offsets have a constant ratio in the end. -/
theorem perimeter_ratio {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (hx : StrictMono x.index) (m i : ℤ)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    Tendsto (fun j => x.perimeter i (r j) / x.perimeter m (r j)) atTop (𝓝 ((2 : ℝ) ^ (m - i))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hx.tendsto_atTop.comp hr.tendsto_atTop).eventually_ge_atTop (m.toNat + i.toNat)] with j hj
  have h1 := Int.self_le_toNat i
  have h2 := Int.self_le_toNat m
  simp only [Function.comp_apply] at hj
  unfold OrdinaryData.perimeter
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero, Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega)]
  congr 1
  ring

end CriticalFK.P705
