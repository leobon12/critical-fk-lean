import CriticalFK.P724Outer
import CriticalFK.P616Sum
import CriticalFK.P603Free
import MoT.S06P3B

/-! P724, part 6: three Gaussian fields on the punctured disk which differ by independent continuous functions: the
lateral field of the plane, the lateral field of the disk, the Dirichlet field of the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P724
open MoT MoT.S03F1 MoT.S03F3 CriticalFK.S49 MoT.S06P3 P616 ST3

theorem p_le_u : pWin ≤ uW := fun _ hz => mem_uW.2 (P603.mem_p.1 hz).2

theorem gauss_exists {U : Window} {K : ℂ → ℂ → ℝ} (h : ∃ P, IsGaussField U K P) : IsGaussField U K (gaussField U K) := by
  unfold gaussField; rw [dite_eq_left h]; exact h.choose_spec

/-- The Dirichlet field on the unit disk. -/
def dirU : Measure (Fld uW) := gaussField uW gD

theorem gauss_dirU : IsGaussField uW gD dirU := by
  obtain ⟨Ω, _, P, Z, hP, hZ⟩ := exists_disk
  exact gauss_exists ⟨_, (isGauss_iff_law hZ.measurable.aemeasurable).1 (gauss_disk hZ)⟩

instance : IsProbabilityMeasure dirU := gauss_dirU.1

theorem dir_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld uW} (hZ : GFF P Z fun _ => 0) : P.map Z = dirU := by
  obtain ⟨_, h⟩ := S03S2.gff_iff_zb.1 hZ
  exact (gauss_disk h).map_eq

/-- The same field off the centre. -/
def dirP : Measure PField := dirU.map (restrictField pWin)
def latP : Measure PField := (gaussField ⊤ latC).map (restrictField pWin)

theorem meas_restP {U : Window} (h : pWin ≤ U) : Measurable (restrictField pWin : Fld U → PField) :=
  Lib.N2_3R.measurable_restrictField h

instance : IsProbabilityMeasure dirP := by
  unfold dirP; exact (Measure.isProbabilityMeasure_map_iff (meas_restP p_le_u).aemeasurable).2 inferInstance
instance : IsProbabilityMeasure latP := by
  unfold latP; exact (Measure.isProbabilityMeasure_map_iff (meas_restP le_top).aemeasurable).2 inferInstance

theorem gauss_dirP : IsGaussField pWin gD dirP :=
  (isGauss_iff_law (meas_restP p_le_u).aemeasurable).1 ((isGauss_id.2 gauss_dirU).restrict p_le_u)

/-- The harmonic part between the Dirichlet and the free field. -/
def harm2 (a : Mode → ℝ) (u : ℂ) : ℝ := √2 * harm a u

theorem ball_cont {f : ℂ → ℝ} (h : ContinuousOn f (Metric.ball 0 1)) : ContinuousOn f (points pWin) :=
  h.mono fun _ hu => mem_ball_zero_iff.2 (P603.mem_p.1 hu).2

theorem harm2_cont {a : Mode → ℝ} (h : Fine a) : ContinuousOn (harm2 a) (points pWin) :=
  continuousOn_const.mul (ball_cont h.cont)

theorem harm2_eval {a : Mode → ℝ} (h : Fine a) (φ : Test pWin) :
    regular pWin (harm2 a) φ = regular pWin (harm a) (√2 • φ : Test pWin) := by
  rw [S03S2.reg_apply (S03S2.loc_cont (harm2_cont h)), S03S2.reg_apply (S03S2.loc_cont (ball_cont h.cont))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show √2 * harm a z * φ z = harm a z * (√2 * φ z)
  ring

def dirSum (p : PField × (Mode → ℝ)) : PField := p.1 + regular pWin (harm2 p.2)

theorem harm2_meas : AEMeasurable (fun a => regular pWin (harm2 a)) (iidGauss Mode) := by
  have hm : Measurable fun h : PField => √2 • h := Lib.N2_3R.measurable_fld_iff.2 fun φ => (measurable_eval φ).const_mul _
  refine (hm.comp_aemeasurable harm_meas).congr ?_
  filter_upwards [ae_fine] with a ha
  refine S03S2.fext fun φ => ?_
  rw [harm2_eval ha, map_smul]; rfl

theorem dirSum_meas : AEMeasurable dirSum (dirP.prod (iidGauss Mode)) := by
  have h2 : AEMeasurable (fun p : PField × (Mode → ℝ) => regular pWin (harm2 p.2)) (dirP.prod (iidGauss Mode)) :=
    harm2_meas.comp_quasiMeasurePreserving (g := fun a => regular pWin (harm2 a)) Measure.quasiMeasurePreserving_snd
  have hm : Measurable fun p : PField × PField => p.1 + p.2 := Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    ((measurable_eval φ).comp measurable_fst).add ((measurable_eval φ).comp measurable_snd)
  exact hm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk h2)

/-- **Dirichlet field plus an independent harmonic function is the free field.** -/
theorem dirSum_law : (dirP.prod (iidGauss Mode)).map dirSum = P603.freeP := by
  refine P603.gauss_unique ((isGauss_iff_law dirSum_meas).1 ⟨inferInstance, dirSum_meas, fun φ => ?_⟩) P603.gauss_free
  have e1 : (fun p => cis (dirSum p φ)) =ᵐ[dirP.prod (iidGauss Mode)] fun p =>
      cis (p.1 φ) * cis (regular pWin (harm p.2) (√2 • φ : Test pWin)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_fine] with p hp
    rw [← cis_add, ← harm2_eval hp]; rfl
  have hk : S03F1.pair kerD φ φ = S03F1.pair gD φ φ + 2 * S03F1.pair P603.mixK φ φ := by
    have hg := P603.Ker.mono p_le_u ker_gD
    have h1 := P603.pair_add_ker (K := fun z w => gD z w + P603.mixK z w) hg P603.ker_mix (Eventually.of_forall fun _ _ _ => rfl) φ φ
    have hs : Ker pWin fun z w => gD z w + P603.mixK z w :=
      ⟨fun z w => by rw [hg.symm, P603.ker_mix.symm], fun φ ψ => ((hg.int φ ψ).add (P603.ker_mix.int φ ψ)).congr
        (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)⟩
    have h2 := P603.pair_add_ker (K := kerD) hs P603.ker_mix
      (Eventually.of_forall fun p _ _ => by rw [gD_eq]; unfold kerD P603.mixK; ring) φ φ
    rw [h2, h1]; ring
  rw [integral_congr_ae e1, integral_prod_mul (fun Y : PField => cis (Y φ)) fun a => cis (regular pWin (harm a) (√2 • φ : Test pWin)),
    harm_gauss.char, gauss_dirP.2 φ, charGaussian_mul, S03F1.pair_smul_smul P603.ker_mix, Real.sq_sqrt zero_le_two, hk]
  rfl

variable {E : Set (PField × LoopCollection)} {ρ : Measure LoopCollection} [SFinite ρ]

theorem std_mode : StandardBorelSpace (Mode → ℝ) := inferInstance

theorem lat_half (hE : Stable E) : latP.prod ρ E = halfLat.prod ρ E := by
  have h1 : latP = latLaw.map fun p => restrictField pWin p.1 := by
    have e : (latLaw.map Prod.fst).map (restrictField pWin) = latLaw.map fun p => restrictField pWin p.1 :=
      Measure.map_map (meas_restP le_top) measurable_fst
    rw [← e, latP, latLaw, Measure.map_fst_prod, measure_univ, one_smul]
  rw [h1, ← halfLat_eq]
  refine hE.eq ((meas_restP le_top).comp measurable_fst).aemeasurable latSum_meas ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_fine] with p hp
  exact ⟨_, ball_cont hp.cont, rfl⟩

theorem half_free (hE : Stable E) : halfLat.prod ρ E = P603.freeP.prod ρ E := by
  have h1 : halfLat = (MoT.wiener.prod halfLat).map Prod.snd := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  conv_lhs => rw [h1]
  exact hE.eq measurable_snd.aemeasurable P603.measurable_glue.aemeasurable
    (Eventually.of_forall fun p => ⟨_, P603.cont_radF p.1, rfl⟩)

theorem dir_free (hE : Stable E) : dirP.prod ρ E = P603.freeP.prod ρ E := by
  have h1 : dirP = (dirP.prod (iidGauss Mode)).map Prod.fst := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  conv_lhs => rw [h1]
  rw [← dirSum_law]
  refine hE.eq measurable_fst.aemeasurable dirSum_meas ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_fine] with p hp
  exact ⟨_, harm2_cont hp, rfl⟩

theorem lat_dir (hE : Stable E) : latP.prod ρ E = dirP.prod ρ E := by rw [lat_half hE, half_free hE, dir_free hE]

end CriticalFK.P724
