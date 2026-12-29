import CriticalFK.P1433Keep

/-! P1433: angle and scale separately, and the shift itself. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1433
open S01 MoT.S03S2 P54

abbrev Polar := (Unit × ℝ) × ℝ
abbrev unitLine : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
abbrev polarAll : Measure Polar := ((Measure.dirac ()).prod volume).prod volume
abbrev polarBox : Measure Polar := ((Measure.dirac ()).prod unitLine).prod unitLine
def box : Set Polar := (univ ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1

theorem polarBox_eq : polarBox = polarAll.restrict box := by
  unfold box
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]

def toPolar (s : ℂ) : Polar := (((), s.im), s.re)
def ofPolar (p : Polar) : ℂ := ⟨p.2, p.1.2⟩

theorem mp_unit : MeasurePreserving (fun b : ℝ => ((), b)) volume ((Measure.dirac ()).prod volume) :=
  ⟨measurable_prodMk_left, (Measure.dirac_prod ()).symm⟩

theorem mp_toPolar : MeasurePreserving toPolar volume polarAll :=
  (mp_unit.prod (MeasurePreserving.id volume)).comp
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp Complex.volume_preserving_equiv_real_prod)

theorem ae_toPolar {p : Polar → Prop} : (∀ᵐ x ∂polarAll, p x) ↔ ∀ᵐ s : ℂ, p (toPolar s) := by
  refine ⟨fun h => mp_toPolar.quasiMeasurePreserving.ae h, fun h => ?_⟩
  let e : ℂ ≃ᵐ Polar :=
    { toFun := toPolar, invFun := ofPolar, left_inv := fun s => rfl, right_inv := fun p => rfl
      measurable_toFun := mp_toPolar.measurable
      measurable_invFun := by
        have : Measurable fun p : Polar => Complex.measurableEquivRealProd.symm (p.2, p.1.2) :=
          Complex.measurableEquivRealProd.symm.measurable.comp (measurable_snd.prodMk measurable_fst.snd)
        exact this }
  have he : MeasurePreserving e volume polarAll := mp_toPolar
  have := (he.symm e).quasiMeasurePreserving.ae h
  exact this

/-- Null sets under the exponential map. -/
theorem to_plane {p : ℂ → Prop} (h : ∀ᵐ s : ℂ, p s) : ∀ᵐ u : ℂ, p (Complex.log u) := by
  have h1 : volume (Complex.exp '' {s | ¬ p s}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun s _ => ((Complex.hasDerivAt_exp s).differentiableAt.restrictScalars ℝ).differentiableWithinAt) (ae_iff.1 h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, Measure.ae_ne volume (0 : ℂ)] with u hu h0
  by_contra hp
  exact hu ⟨Complex.log u, hp, Complex.exp_log h0⟩

theorem from_plane {p : ℂ → Prop} (h : ∀ᵐ u : ℂ, p u) : ∀ᵐ s : ℂ, s.im ∈ Ioo (0 : ℝ) 1 → p (Complex.exp s) := by
  have h1 : volume (Complex.log '' ({u | ¬ p u} ∩ Complex.slitPlane)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun s hs => ((Complex.differentiableAt_log hs.2).restrictScalars ℝ).differentiableWithinAt)
      (measure_mono_null inter_subset_left (ae_iff.1 h))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with s hs him
  by_contra hp
  have hpi := Real.pi_gt_three
  have hl : Complex.log (Complex.exp s) = s := Complex.log_exp (by linarith [him.1]) (by linarith [him.2])
  refine hs ⟨Complex.exp s, ⟨hp, ?_⟩, hl⟩
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rw [← Complex.log_im, hl]
  linarith [him.2]

theorem keeps_polar : Keeps markedLaw polarBox
    fun p => 1 * Complex.exp (Complex.I * p.1.2) * Complex.exp (1 * p.2) := by
  intro g hg S hS h0
  have hbox : MeasurableSet box := (MeasurableSet.univ.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hL : Measurable fun u : ℂ => toPolar (Complex.log u) := mp_toPolar.measurable.comp Complex.measurable_log
  let S' : Set (CylinderField × ℂ) := {x | toPolar (Complex.log x.2) ∈ box ∧ (x.1, toPolar (Complex.log x.2)) ∈ S}
  have hS' : MeasurableSet S' := ((hL.comp measurable_snd) hbox).inter
    ((measurable_fst.prodMk (hL.comp measurable_snd)) hS)
  rw [polarBox_eq, ae_restrict_iff' hbox] at h0 ⊢
  have h1 := to_plane (ae_toPolar.1 h0)
  have h2 : ∀ᵐ u : ℂ, ∀ᵐ k ∂markedLaw, (k, u) ∉ S' := by
    filter_upwards [h1] with u hu
    by_cases hb : toPolar (Complex.log u) ∈ box
    · filter_upwards [hu hb] with k hk h3
      exact hk h3.2
    · exact ae_of_all _ fun k h3 => hb h3.1
  have h3 := from_plane (keeps_place g hg S' hS' h2)
  refine ae_toPolar.2 ?_
  filter_upwards [h3] with s hs hb
  have him : s.im ∈ Ioo (0 : ℝ) 1 := hb.1.2
  have hpi := Real.pi_gt_three
  have hl : Complex.log (Complex.exp s) = s := Complex.log_exp (by linarith [him.1]) (by linarith [him.2])
  have he : 1 * Complex.exp (Complex.I * ((toPolar s).1.2 : ℝ)) * Complex.exp (1 * ((toPolar s).2 : ℝ)) = Complex.exp s := by
    rw [one_mul, one_mul, ← Complex.exp_add]
    congr 1
    change Complex.I * (s.im : ℂ) + (s.re : ℂ) = s
    rw [mul_comm, add_comm]; exact Complex.re_add_im s
  filter_upwards [hs him] with k hk h4
  rw [he] at h4
  apply hk
  change toPolar (Complex.log (Complex.exp s)) ∈ box ∧ (_, toPolar (Complex.log (Complex.exp s))) ∈ S
  rw [hl]
  exact ⟨hb, h4⟩

/-- **The shift itself**, off 0. The third mark at 1 may lie in the support. -/
theorem off_zero {g : ℂ → ℝ} (hg : Smooth0 g) {N : Set CylinderField} (hN : MeasurableSet N)
    (h : ∀ᵐ k ∂markedLaw, k ∈ N) : ∀ᵐ k ∂markedLaw, k + regular deletedPlane g ∈ N := by
  have a1 : Keeps markedLaw ((Measure.dirac ()).prod unitLine) fun p : Unit × ℝ => 1 * Complex.exp (Complex.I * p.2) :=
    upgrade (by fun_prop) 1 keeps_polar
  have a2 : Keeps markedLaw (Measure.dirac ()) fun _ : Unit => (1 : ℂ) := upgrade measurable_const Complex.I a1
  have a3 := a2 g hg (Prod.fst ⁻¹' Nᶜ) (measurable_fst hN.compl) (ae_of_all _ fun _ => by
    filter_upwards [h] with k hk h'; exact h' hk)
  rw [ae_dirac_iff (MeasurableSet.of_discrete)] at a3
  filter_upwards [a3] with k hk
  have e : addq g 1 = regular deletedPlane g := by unfold addq; simp only [one_mul]
  rw [e] at hk
  exact not_not.1 hk

end CriticalFK.P1433
