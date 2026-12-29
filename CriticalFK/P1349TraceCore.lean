import CriticalFK.P1206Fibre
import CriticalFK.P1206Move
import CriticalFK.P206SideFullKernel

/-! P1349: a field which has the Gaussian characters of the cell `(W, s)` for all tests inside the
cell has the height of the cell as trace, in all charts, as soon as the cell is a bounded disc. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1349
open S10 P206 IGBlueprint.Lib

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : MeasurableEq S10.Wall := P204.wall_measurableEq

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω}
  [IsFiniteMeasure P] {W : Ω → S10.Wall} {k : Ω → PlaneField} {s : Side}

/-- The Gaussian characters of the cells, for tests inside. -/
def InnerChar (P : Measure Ω) (W : Ω → S10.Wall) (k : Ω → PlaneField) (s : Side) : Prop :=
  ∀ E : Set S10.Wall, MeasurableSet E → ∀ φ : PlaneTest,
    (∀ V ∈ E, tsupport φ ⊆ points (sideWindow V s)) →
      (∫ ω in W ⁻¹' E, cis (k ω φ) ∂P) = ∫ ω in W ⁻¹' E,
        charGaussian ((W ω).datum s * mass φ) (greenCov (points (sideWindow (W ω) s)) φ φ) ∂P

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem local_character (hW : Measurable W) (hk : Measurable k) (hc : InnerChar P W k s)
    (V : Window) {E : Set S10.Wall} (hE : MeasurableSet E) (hEV : ∀ X ∈ E, V ≤ sideWindow X s)
    (K : Kernel S10.Wall (Fld V)) [IsMarkovKernel K]
    (hj : (P.restrict (W ⁻¹' E)).map (fun ω => (W ω, restrictField V (k ω))) =
      ((P.restrict (W ⁻¹' E)).map W).compProd K)
    (hgood : ∀ᵐ X ∂(P.restrict (W ⁻¹' E)).map W, X.Valid ∧ V ≤ sideWindow X s) (φ : Test V) :
    ∀ᵐ X ∂(P.restrict (W ⁻¹' E)).map W, (∫ T, cis (T φ) ∂K X) =
      charGaussian (X.datum s * mass φ) (greenCov (points (sideWindow X s)) φ φ) := by
  have hcm : Measurable (fun T : Fld V => cis (T φ)) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have hH : Measurable fun ω => restrictField V (k ω) :=
    (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top)).comp hk
  refine kernel_character_of_windows _ W _ hW hH.aemeasurable K hj (fun T => cis (T φ)) hcm
    (fun _ => (Lib.N27_1Fin.norm_cis_one _).le) _
    (measurable_side_character s φ (mass φ)).aestronglyMeasurable ?_ ?_
  · filter_upwards [hgood] with X hX
    apply P202.norm_charGaussian_le
    have he : (asTest (sideWindow X s) φ : ℂ → ℝ) = φ :=
      Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hX.2)
    have hv := Lib.N26_1Fin.greenCov_nonneg (side_admissible hX.1 s)
      le_rfl (asTest (sideWindow X s) φ)
    rwa [he] at hv
  · intro F hF _
    have he : (asTest ⊤ φ : ℂ → ℝ) = φ :=
      Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans le_top)
    have hmass : mass (asTest ⊤ φ) = mass φ := by unfold mass; rw [he]
    have hh := hc (F ∩ E) (hF.inter hE) (asTest ⊤ φ) fun X hX => by
      rw [he]; exact φ.tsupport_subset.trans (hEV X hX.2)
    simpa only [Measure.restrict_restrict (hW hF), ← preimage_inter,
      Lib.N2_3R.restrictField_apply le_top, hmass, he] using hh

/-- The conditional law of the field in the cell, given the wall. -/
theorem exists_kernel (hW : Measurable W) (hk : Measurable k) (hv : ∀ᵐ ω ∂P, (W ω).Valid)
    (hc : InnerChar P W k s) :
    ∃ K : Kernel S10.Wall PlaneField, IsMarkovKernel K ∧
      P.map (fun ω => (W ω, k ω)) = (P.map W).compProd K ∧
      ∀ᵐ X ∂P.map W, (K X).map (restrictField (sideWindow X s)) =
        gffLaw (sideWindow X s) fun _ => X.datum s := by
  let := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let : Nonempty PlaneField := ⟨0⟩
  obtain ⟨K, hK, hj⟩ := exists_record_kernel P W k hW hk.aemeasurable
  refine ⟨K, hK, hj, ?_⟩
  have hvalid : ∀ᵐ X ∂P.map W, X.Valid :=
    Lib.N22_1.ae_map_pred_source_sigmaFinite hW hv
  have hlocal : ∀ F : Lib.N27_3Fin.Rat3, ∀ᵐ X ∂P.map W,
      Lib.N27_3Fin.Bq F ≤ sideWindow X s →
        (K X).map (restrictField (Lib.N27_3Fin.Bq F)) =
          (gffLaw (sideWindow X s) (fun _ => X.datum s)).map
            (restrictField (Lib.N27_3Fin.Bq F)) := by
    intro F
    let V := Lib.N27_3Fin.Bq F
    let E : Set S10.Wall := {X | V ≤ sideWindow X s}
    have hE : MeasurableSet E := (measurable_sideWindow s) (measurableSet_window_le V)
    let K' := K.map (restrictField V)
    let : IsMarkovKernel K' := Kernel.IsMarkovKernel.map K
      (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top))
    have hr := record_kernel_restrict P W k hW hk.aemeasurable K hj hE
    have hν : (P.restrict (W ⁻¹' E)).map W = (P.map W).restrict E :=
      (Measure.restrict_map hW hE).symm
    have hj' := record_kernel_map (P.restrict (W ⁻¹' E)) W k hW hk.aemeasurable K hr
      (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top))
    have hg : ∀ᵐ X ∂(P.restrict (W ⁻¹' E)).map W, X.Valid ∧ V ≤ sideWindow X s := by
      rw [hν]
      filter_upwards [ae_restrict_of_ae hvalid, ae_restrict_mem hE] with X h1 h2
      exact ⟨h1, h2⟩
    have heq := kernel_eq_gff_restriction s V K' hg
      (local_character hW hk hc V hE (fun _ h => h) K' hj' hg)
    rw [hν] at heq
    filter_upwards [(ae_restrict_iff' hE).mp heq] with X hX hVX
    simpa only [K', Kernel.map_apply _ (Lib.N25_2.measurable_restrictField le_top)]
      using hX hVX
  filter_upwards [ae_all_iff.mpr hlocal, hvalid] with X hX hv
  let : IsProbabilityMeasure (gffLaw (sideWindow X s) (fun _ => X.datum s)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (side_admissible hv s)
      ((locallyIntegrable_const _).locallyIntegrableOn _)
  apply field_law_of_local_restrictions
  intro F hF
  rw [Measure.map_map (Lib.N25_2.measurable_restrictField hF)
    (Lib.N25_2.measurable_restrictField le_top)]
  have he : (restrictField (Lib.N27_3Fin.Bq F)) ∘
      (restrictField (sideWindow X s) : PlaneField → _) =
      (restrictField (Lib.N27_3Fin.Bq F) : PlaneField → _) := by
    funext T
    exact Lib.N27_3.restrictField_restrict hF le_top T
  rw [he]
  exact hX F hF

/-- **Traces exist**, in all charts. -/
theorem ae_trace_core (hW : Measurable W) (hk : Measurable k)
    (hv : ∀ᵐ ω ∂P, (W ω).Valid ∧ S43.BoundedDisk (sideWindow (W ω) s))
    (hc : InnerChar P W k s) :
    ∀ᵐ ω ∂P, ∀ f, Extended f disc (onSphere (sideWindow (W ω) s)) →
      AngularTrace (k ω) f ((W ω).datum s) := by
  obtain ⟨K, hK, hj, h1⟩ := exists_kernel hW hk (hv.mono fun _ h => h.1) hc
  have h2 : ∀ᵐ X ∂P.map W, S43.BoundedDisk (sideWindow X s) :=
    Lib.N22_1.ae_map_pred_source_sigmaFinite hW (hv.mono fun _ h => h.2)
  let S : Set (S10.Wall × PlaneField) := {z | sideWindow z.1 s ≤ ⊤ ∧
    P1194.CellEvent (sideWindow z.1 s) (z.1.datum s) (restrictField (sideWindow z.1 s) z.2)}
  have hS : MeasurableSet S :=
    (((measurable_sideWindow s).comp measurable_fst).prodMk
      (((P206.measurable_datum s).comp measurable_fst).prodMk measurable_snd))
      (P1194.measurableLocal_cellEvent ⊤)
  have h3 : ∀ᵐ X ∂P.map W, ∀ᵐ h ∂K X, (X, h) ∈ S := by
    filter_upwards [h1, h2] with X a1 a2
    have a3 := P1194.ae_cellEvent a2 (X.datum s)
    rw [← a1] at a3
    exact (ae_of_ae_map (N2_3R.measurable_restrictField (le_top : sideWindow X s ≤ ⊤)).aemeasurable
      a3).mono fun h hh => ⟨le_top, hh⟩
  have h4 := P1206.ae_joint hk hW hj hS h3
  filter_upwards [h4, hv] with ω b1 b2 f hf
  exact P1206.cell_trace b2.2 b1.2 hf

end CriticalFK.P1349
