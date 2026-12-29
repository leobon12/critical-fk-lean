import CriticalFK.P760Kernel

/-! P760: the law of the sampled side. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P760
open S04 S49 P621
open ST3 (LoopCollection Occurrence occurrenceLoop mapCollection)
attribute [local irreducible] chg
variable {T : ℝ × PField → DiskState × ℂ}

/-- The disk with its mark and the root fraction, when only the fields are integrated. -/
theorem disk_integral (hT : Measurable T) {l : ℝ} (hl : 0 < l)
    (hlaw : (S08.phaseLaw.prod (discLaw 2 l)).map T = markedDisk 2 l) (u : ℝ)
    {F : DiskState → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, ∫⁻ h, F (disk T h (t, u)).1 ∂discLaw 2 l ∂S08.phaseLaw =
      ∫⁻ d, F d ∂areaWeightedDisk l := by
  haveI := (P601.disc_basic hl).1
  have h1 : Measurable fun p : ℝ × PField => F (T p).1 := hF.comp hT.fst
  calc
    _ = ∫⁻ t, ∫⁻ h, F (T (t, h)).1 ∂discLaw 2 l ∂S08.phaseLaw := by
      refine lintegral_congr fun t => ?_
      have h2 := lintegral_map (μ := discLaw 2 l) (h1.comp (measurable_prodMk_left (x := t)))
        (P601.measurable_moveVersion u)
      rw [P601.moveVersion_law hl u] at h2
      exact h2.symm
    _ = ∫⁻ p, F (T p).1 ∂S08.phaseLaw.prod (discLaw 2 l) :=
      (lintegral_prod _ h1.aemeasurable).symm
    _ = ∫⁻ d, F d.1 ∂markedDisk 2 l := by
      have h2 : Measurable fun d : DiskState × ℂ => F d.1 := hF.comp measurable_fst
      rw [← hlaw, lintegral_map h2 hT]
    _ = _ := marked_forget hF

theorem side_law (hT : Measurable T) (hn : S43.NestedDisk) {l : ℝ} (hl : 0 < l)
    (hlaw : (S08.phaseLaw.prod (discLaw 2 l)).map T = markedDisk 2 l) :
    ((coreLaw l).prod seedLaw).map (side T) =
      (areaWeightedDisk l).prod (S08.phaseLaw.prod nest) := by
  haveI := (P601.disc_basic hl).1
  haveI : SFinite (coreLaw l) := by unfold coreLaw; infer_instance
  haveI : SFinite (areaWeightedDisk l) := by
    haveI := P101.disk_prob (γ := 2) (Or.inr rfl) l
    unfold areaWeightedDisk; infer_instance
  have hS := measurable_side hT
  apply Measure.ext_of_lintegral
  intro G hG
  let H : DiskState × ℝ → ℝ≥0∞ := fun p => ∫⁻ Γ, G (p.1, p.2, Γ) ∂nest
  have mH : Measurable H :=
    Measurable.lintegral_prod_right' (f := fun q : (DiskState × ℝ) × LoopCollection =>
      G (q.1.1, q.1.2, q.2)) (hG.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  have hloop : ∀ (h : PField) (s : Seed),
      ∫⁻ Γ, G (side T ((h, Γ), s)) ∂nest = H ((disk T h s).1, s.2) := fun h s => by
    have h1 := lintegral_map (μ := nest)
      (f := fun Γ => G ((disk T h s).1, s.2, Γ)) (g := fun Γ => carry (chart T h s, Γ))
      (hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (measurable_carry.comp measurable_prodMk_left)
    rw [nest_carry hn] at h1
    exact h1.symm
  have mD : Measurable fun p : Seed × PField => H ((disk T p.2 p.1).1, p.1.2) :=
    mH.comp ((((measurable_disk hT).comp measurable_swap).fst).prodMk measurable_fst.snd)
  calc
    _ = ∫⁻ x, G (side T x) ∂(coreLaw l).prod seedLaw := lintegral_map hG hS
    _ = ∫⁻ s, ∫⁻ x, G (side T (x, s)) ∂coreLaw l ∂seedLaw :=
      lintegral_prod_symm _ (hG.comp hS).aemeasurable
    _ = ∫⁻ s, ∫⁻ h, H ((disk T h s).1, s.2) ∂discLaw 2 l ∂seedLaw := by
      refine lintegral_congr fun s => ?_
      have h2 : Measurable fun x : Core => G (side T (x, s)) :=
        (hG.comp hS).comp measurable_prodMk_right
      rw [coreLaw, lintegral_prod _ h2.aemeasurable]
      exact lintegral_congr fun h => hloop h s
    _ = ∫⁻ u, ∫⁻ t, ∫⁻ h, H ((disk T h (t, u)).1, u) ∂discLaw 2 l ∂S08.phaseLaw ∂S08.phaseLaw :=
      lintegral_prod_symm _ (Measurable.lintegral_prod_right' mD).aemeasurable
    _ = ∫⁻ u, ∫⁻ d, H (d, u) ∂areaWeightedDisk l ∂S08.phaseLaw :=
      lintegral_congr fun u =>
        disk_integral hT hl hlaw u (F := fun d => H (d, u)) (mH.comp measurable_prodMk_right)
    _ = ∫⁻ d, ∫⁻ u, H (d, u) ∂S08.phaseLaw ∂areaWeightedDisk l :=
      lintegral_lintegral_swap (mH.comp measurable_swap).aemeasurable
    _ = _ := by
      rw [lintegral_prod _ hG.aemeasurable]
      refine lintegral_congr fun d => ?_
      exact (lintegral_prod _ (hG.comp measurable_prodMk_left).aemeasurable).symm

end CriticalFK.P760
