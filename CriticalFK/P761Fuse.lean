import CriticalFK.S08DefsPalm
import IGBlueprint.Lib.N25_1PlaneMarkov
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! P761: general measure theory. Two independent samples are put together; a coordinate which
was forgotten is found again through a conditional kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P761

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem shuffle (α : Measure A) (β : Measure B) [SFinite α] [SFinite β] :
    ((α.prod β).prod (α.prod β)).map (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))) =
      (α.prod α).prod (β.prod β) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hm : Measurable fun x : (A × B) × (A × B) => ((x.1.1, x.2.1), (x.1.2, x.2.2)) := by fun_prop
  have h1 : Measurable fun s : A × B => ∫⁻ t, g ((s.1, t.1), (s.2, t.2)) ∂α.prod β :=
    (hg.comp hm).lintegral_prod_right'
  have h2 : Measurable fun s : A × A => ∫⁻ t, g (s, t) ∂β.prod β := hg.lintegral_prod_right'
  have h0 : Measurable fun x : (A × B) × (A × B) => g ((x.1.1, x.2.1), (x.1.2, x.2.2)) := hg.comp hm
  rw [lintegral_map hg hm, lintegral_prod _ h0.aemeasurable,
    lintegral_prod _ h1.aemeasurable, lintegral_prod _ hg.aemeasurable,
    lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h3 : Measurable fun q : (B × A) × B => g ((a, q.1.2), (q.1.1, q.2)) :=
    hg.comp (by fun_prop)
  calc
    _ = ∫⁻ b, ∫⁻ a', ∫⁻ b', g ((a, a'), (b, b')) ∂β ∂α ∂β := by
      refine lintegral_congr fun b => ?_
      exact lintegral_prod _ (hg.comp (by fun_prop :
        Measurable fun t : A × B => ((a, t.1), (b, t.2)))).aemeasurable
    _ = ∫⁻ a', ∫⁻ b, ∫⁻ b', g ((a, a'), (b, b')) ∂β ∂β ∂α :=
      lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable
    _ = _ := by
      refine lintegral_congr fun a' => ?_
      exact (lintegral_prod _ (hg.comp measurable_prodMk_left).aemeasurable).symm

theorem phase_reflect (a : ℝ) :
    S08.phaseLaw.map (fun u => Int.fract (-(a + u))) = S08.phaseLaw := by
  have h0 : S08.phaseLaw = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc
  have hr : MeasurePreserving (fun u : ℝ => 1 - u) (volume.restrict (Icc 0 1))
      (volume.restrict (Icc 0 1)) := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    have e : (fun u : ℝ => 1 - u) ⁻¹' Icc 0 1 = Icc 0 1 := by
      ext u; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
    rwa [e] at h
  have hm : Measurable fun v : ℝ => Int.fract (-a - 1 + v) :=
    measurable_fract.comp (measurable_const.add measurable_id)
  have e : (fun u : ℝ => Int.fract (-(a + u))) = (fun v => Int.fract (-a - 1 + v)) ∘ fun u => 1 - u := by
    funext u; simp only [Function.comp_apply]; congr 1; ring
  rw [e, h0, ← Measure.map_map hm hr.measurable, hr.map_eq,
    IGBlueprint.Lib.N25_1.map_fract_add_Icc, Measure.restrict_congr_set Ico_ae_eq_Icc]

theorem phase_sum : (S08.phaseLaw.prod S08.phaseLaw).map (fun p => Int.fract (-(p.1 + p.2))) =
    S08.phaseLaw := by
  have : IsProbabilityMeasure S08.phaseLaw := ⟨by simp [S08.phaseLaw]⟩
  have hm : Measurable fun p : ℝ × ℝ => Int.fract (-(p.1 + p.2)) :=
    measurable_fract.comp (by fun_prop)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have h0 : Measurable fun p : ℝ × ℝ => g (Int.fract (-(p.1 + p.2))) := hg.comp hm
  rw [lintegral_map hg hm, lintegral_prod _ h0.aemeasurable]
  have h : ∀ a : ℝ, ∫⁻ u, g (Int.fract (-(a + u))) ∂S08.phaseLaw = ∫⁻ u, g u ∂S08.phaseLaw := by
    intro a
    conv_rhs => rw [← phase_reflect a]
    exact (lintegral_map hg (hm.comp measurable_prodMk_left)).symm
  simp only [h, lintegral_const, measure_univ, mul_one]

def two (p : B × B) (b : Bool) : B := cond b p.2 p.1

theorem measurable_two : Measurable (two : B × B → Bool → B) := by
  refine measurable_pi_iff.2 fun b => ?_
  cases b
  · exact measurable_fst
  · exact measurable_snd

theorem two_law (n : Measure B) [SigmaFinite n] :
    (n.prod n).map two = Measure.pi (fun _ : Bool => n) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : two ⁻¹' univ.pi s = s false ×ˢ s true := by
    ext p; simp [two, Set.mem_pi]
  rw [Measure.map_apply measurable_two (MeasurableSet.univ_pi hs), e, Measure.prod_prod,
    Fintype.prod_bool, mul_comm]

/-- Two samples `(disk, root, loops)` become the two disks, the phase, the two loop collections. -/
def fuse (s : (A × ℝ × B) × (A × ℝ × B)) : (A × A) × ℝ × (Bool → B) :=
  ((s.1.1, s.2.1), Int.fract (-(s.1.2.1 + s.2.2.1)), two (s.1.2.2, s.2.2.2))

theorem measurable_fuse : Measurable (fuse : (A × ℝ × B) × (A × ℝ × B) → _) := by
  unfold fuse
  exact (by fun_prop : Measurable fun s : (A × ℝ × B) × (A × ℝ × B) => (s.1.1, s.2.1)).prodMk
    ((measurable_fract.comp (by fun_prop)).prodMk (measurable_two.comp (by fun_prop)))

theorem fuse_law (α : Measure A) (n : Measure B) [SFinite α] [IsProbabilityMeasure n] :
    ((α.prod (S08.phaseLaw.prod n)).prod (α.prod (S08.phaseLaw.prod n))).map fuse =
      (α.prod α).prod (S08.phaseLaw.prod (Measure.pi (fun _ : Bool => n))) := by
  have : IsProbabilityMeasure S08.phaseLaw := ⟨by simp [S08.phaseLaw]⟩
  have hf : Measurable fun p : ℝ × ℝ => Int.fract (-(p.1 + p.2)) :=
    measurable_fract.comp (by fun_prop)
  have h1 : (S08.phaseLaw.prod n |>.prod (S08.phaseLaw.prod n)).map
      (fun x => (Int.fract (-(x.1.1 + x.2.1)), two (x.1.2, x.2.2))) =
      S08.phaseLaw.prod (Measure.pi (fun _ : Bool => n)) := by
    rw [← two_law n]
    conv_rhs => rw [← phase_sum]
    rw [Measure.map_prod_map _ _ hf measurable_two, ← shuffle S08.phaseLaw n,
      Measure.map_map (hf.prodMap measurable_two) (by fun_prop)]
    rfl
  have hq : Measurable fun x : (ℝ × B) × (ℝ × B) =>
      (Int.fract (-(x.1.1 + x.2.1)), two (x.1.2, x.2.2)) :=
    (measurable_fract.comp (by fun_prop)).prodMk (measurable_two.comp (by fun_prop))
  rw [← h1]
  conv_rhs => rw [← Measure.map_id (μ := α.prod α)]
  rw [Measure.map_prod_map _ _ measurable_id hq, ← shuffle α (S08.phaseLaw.prod n),
    Measure.map_map (measurable_id.prodMap hq) (by fun_prop)]
  rfl

/-- A kernel applied independently to two independent points. -/
theorem kernel_two (κ : Measure A) [SFinite κ] (K : Kernel A B) [IsMarkovKernel K]
    {g : B × B → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, ∫⁻ s, g s ∂(K y.1).prod (K y.2) ∂κ.prod κ =
      ∫⁻ s, g s ∂((κ ⊗ₘ K).map Prod.snd).prod ((κ ⊗ₘ K).map Prod.snd) := by
  have m1 : Measurable fun q : B × A => ∫⁻ t, g (q.1, t) ∂K q.2 := by
    have : Measurable fun p : (B × A) × B => g (p.1.1, p.2) := hg.comp (by fun_prop)
    simpa only [Kernel.comap_apply] using
      this.lintegral_kernel_prod_right' (κ := K.comap Prod.snd measurable_snd)
  have m2 : Measurable fun b : B => ∫⁻ y, ∫⁻ t, g (b, t) ∂K y ∂κ := m1.lintegral_prod_right'
  have e1 : ∀ b, ∫⁻ t, g (b, t) ∂(κ ⊗ₘ K).map Prod.snd = ∫⁻ y, ∫⁻ t, g (b, t) ∂K y ∂κ := by
    intro b
    have hb : Measurable fun t => g (b, t) := hg.comp measurable_prodMk_left
    have hb' : Measurable fun x : A × B => g (b, x.2) := hb.comp measurable_snd
    rw [lintegral_map hb measurable_snd, Measure.lintegral_compProd hb']
  have m3 : Measurable fun p : A × A => ∫⁻ s, g s ∂(K p.1).prod (K p.2) := by
    have := (hg.comp measurable_snd : Measurable fun q : (A × A) × (B × B) => g q.2)
      |>.lintegral_kernel_prod_right'
        (κ := (K.comap Prod.fst measurable_fst) ×ₖ (K.comap Prod.snd measurable_snd))
    simpa only [Kernel.prod_apply, Kernel.comap_apply, Function.comp_apply] using this
  rw [lintegral_prod _ hg.aemeasurable]
  simp only [e1]
  have m4 : Measurable fun x : A × B => ∫⁻ y, ∫⁻ t, g (x.2, t) ∂K y ∂κ := m2.comp measurable_snd
  rw [lintegral_map m2 measurable_snd, Measure.lintegral_compProd m4,
    lintegral_prod _ m3.aemeasurable]
  refine lintegral_congr fun x => ?_
  calc
    _ = ∫⁻ y, ∫⁻ b, ∫⁻ t, g (b, t) ∂K y ∂K x ∂κ :=
      lintegral_congr fun y => lintegral_prod _ hg.aemeasurable
    _ = _ := lintegral_lintegral_swap (m1.comp measurable_swap).aemeasurable

/-- If a measurable relation holds almost surely, then for almost every first coordinate there is
a second one. No measurability of the projection is needed. -/
theorem ae_exists {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (A × Ω)) [SFinite ρ] {T : Set (A × Ω)}
    (h : ∀ᵐ x ∂ρ, x ∈ T) : ∀ᵐ a ∂ρ.map Prod.fst, ∃ w, (a, w) ∈ T := by
  have h1 : ∀ᵐ x ∂ρ.toFinite, x ∈ T := (toFinite_absolutelyContinuous ρ).ae_le h
  rw [← ρ.toFinite.disintegrate ρ.toFinite.condKernel] at h1
  have h2 := Measure.ae_ae_of_ae_compProd h1
  have h3 : ρ.map Prod.fst ≪ ρ.toFinite.fst :=
    (absolutelyContinuous_toFinite ρ).map measurable_fst
  filter_upwards [h3.ae_le h2] with a ha
  exact ha.exists

#print axioms fuse_law
#print axioms ae_exists
end CriticalFK.P761
