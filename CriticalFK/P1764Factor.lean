import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.CondDistrib

/-! P1764: two facts of measure theory. A Borel function which is constant on the fibres of a Borel map is a Borel function of
this map. If E does not look at U given T, the law of a function of (E,U,T) given (T,E) is found by drawing U from its law
given T. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P1764

theorem blackwell {A Z Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {X : A → Z} {g : A → Y} (hX : Measurable X) (hg : Measurable g)
    (h : ∀ a b, X a = X b → g a = g b) : ∃ Φ : Z → Y, Measurable Φ ∧ g = Φ ∘ X := by
  refine Measurable.exists_eq_measurable_comp (f := X) (g := g) fun B hB => ?_
  have e : X ⁻¹' (X '' (g ⁻¹' B)) = g ⁻¹' B := by
    ext a
    constructor
    · rintro ⟨b, hb, hab⟩; change g a ∈ B; rw [← h b a hab]; exact hb
    · exact fun ha => ⟨a, ha, rfl⟩
  obtain ⟨C, hC, hC'⟩ := (hX.measurableSet_preimage_iff_preimage_val (s := X '' (g ⁻¹' B))).1 (by rw [e]; exact hg hB)
  refine ⟨C, hC, ?_⟩
  rw [← e]
  ext a
  exact Set.ext_iff.1 hC' ⟨X a, a, rfl⟩

section swap
variable {Ω A E U Y W : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace W] {P : Measure Ω} [IsFiniteMeasure P]

/-- If E is drawn from q(T) without looking at U, then U is drawn from r(T) without looking at E. -/
theorem draw_swap {t : Ω → A} {u : Ω → U} {f : Ω → E} (ht : Measurable t) (hu : Measurable u) (hf : AEMeasurable f P)
    (q : Kernel A E) [IsMarkovKernel q] (r : Kernel A U) [IsMarkovKernel r]
    (hr : P.map (fun ω => (t ω, u ω)) = P.map t ⊗ₘ r)
    (hq : P.map (fun ω => ((t ω, u ω), f ω)) = P.map (fun ω => (t ω, u ω)) ⊗ₘ q.comap Prod.fst measurable_fst) :
    P.map (fun ω => ((t ω, f ω), u ω)) = P.map (fun ω => (t ω, f ω)) ⊗ₘ r.comap Prod.fst measurable_fst := by
  have m1 : AEMeasurable (fun ω => ((t ω, u ω), f ω)) P := (ht.prodMk hu).aemeasurable.prodMk hf
  -- integrals over the triple
  have key : ∀ F : (A × U) × E → ℝ≥0∞, Measurable F →
      ∫⁻ ω, F ((t ω, u ω), f ω) ∂P = ∫⁻ a, ∫⁻ b, ∫⁻ c, F ((a, b), c) ∂q a ∂r a ∂P.map t := fun F hF => by
    rw [← lintegral_map' hF.aemeasurable m1, hq, Measure.lintegral_compProd hF, hr,
      Measure.lintegral_compProd (Measurable.lintegral_kernel_prod_right' (κ := q.comap Prod.fst measurable_fst) hF)]
    rfl
  have pair : ∀ F : A × E → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂P.map (fun ω => (t ω, f ω)) = ∫⁻ a, ∫⁻ c, F (a, c) ∂q a ∂P.map t := fun F hF => by
    rw [lintegral_map' hF.aemeasurable (ht.aemeasurable.prodMk hf)]
    refine (key (fun x => F (x.1.1, x.2)) (by fun_prop)).trans ?_
    simp
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map' hF.aemeasurable ((ht.aemeasurable.prodMk hf).prodMk hu.aemeasurable), Measure.lintegral_compProd hF,
    pair _ (Measurable.lintegral_kernel_prod_right' (κ := r.comap Prod.fst measurable_fst) hF)]
  refine (key (fun x => F ((x.1.1, x.2), x.1.2)) (by fun_prop)).trans (lintegral_congr fun a => ?_)
  exact lintegral_lintegral_swap (f := fun b c => F ((a, c), b)) (by fun_prop)

/-- The kernel: draw U from its law given T, then apply Φ. -/
def drawn (r : Kernel A U) (pr : W → A) (hpr : Measurable pr) (Φ : U × W → Y) : Kernel W Y :=
  ((r.comap pr hpr) ×ₖ Kernel.id).map Φ

theorem drawn_markov {r : Kernel A U} [IsMarkovKernel r] {pr : W → A} (hpr : Measurable pr) {Φ : U × W → Y} (hΦ : Measurable Φ) :
    IsMarkovKernel (drawn r pr hpr Φ) := by
  unfold drawn; exact Kernel.IsMarkovKernel.map _ hΦ

/-- **The conditional law of a function of the input and of U.** -/
theorem drawn_law [StandardBorelSpace Y] [Nonempty Y] {v : Ω → W} {u : Ω → U} {y : Ω → Y} {V : Type*} [MeasurableSpace V] (hv : AEMeasurable v P)
    (hu : Measurable u) {r : Kernel A U} [IsMarkovKernel r] {pr : V → A} (hpr : Measurable pr) {view : W → V} (hw : Measurable view)
    {Φ : U × V → Y} (hΦ : Measurable Φ) (hy : ∀ᵐ ω ∂P, y ω = Φ (u ω, view (v ω)))
    (h : P.map (fun ω => (v ω, u ω)) = P.map v ⊗ₘ r.comap (pr ∘ view) (hpr.comp hw)) :
    ∀ᵐ w ∂P.map v, condDistrib y v P w = drawn r pr hpr Φ (view w) := by
  have := drawn_markov (r := r) hpr hΦ
  have mp : Measurable fun x : W × U => Φ (x.2, view x.1) := hΦ.comp (measurable_snd.prodMk (hw.comp measurable_fst))
  have hy' : AEMeasurable y P := (mp.comp_aemeasurable (hv.prodMk hu.aemeasurable)).congr (hy.mono fun ω h => h.symm)
  refine condDistrib_ae_eq_of_measure_eq_compProd hv hy' (κ := (drawn r pr hpr Φ).comap view hw) ?_
  have e1 : P.map (fun ω => (v ω, y ω)) = (P.map (fun ω => (v ω, u ω))).map (fun x => (x.1, Φ (x.2, view x.1))) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk mp).aemeasurable (hv.prodMk hu.aemeasurable)]
    exact Measure.map_congr (hy.mono fun ω h => Prod.ext rfl h)
  rw [e1, h]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable fun a : W × U => F (a.1, Φ (a.2, view a.1)) := hF.comp (measurable_fst.prodMk mp)
  rw [lintegral_map hF (measurable_fst.prodMk mp), Measure.lintegral_compProd hF',
    Measure.lintegral_compProd hF]
  refine lintegral_congr fun w => ?_
  have m2 : Measurable fun b => F (w, b) := hF.comp (measurable_const.prodMk measurable_id)
  have m3 : Measurable fun x : U × V => F (w, Φ x) := m2.comp hΦ
  rw [Kernel.comap_apply, Kernel.comap_apply, drawn, Kernel.map_apply _ hΦ, lintegral_map m2 hΦ, Kernel.prod_apply,
    lintegral_prod _ m3.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [Kernel.id_apply]
  exact (lintegral_dirac' _ (m3.comp (measurable_const.prodMk measurable_id))).symm

end swap
end CriticalFK.P1764
