import CriticalFK.P1641Cells
import CriticalFK.P1641Frame
import CriticalFK.P1599Defs
import CriticalFK.P969Restrict
import CriticalFK.P1513
import CriticalFK.P538NeutralContract

/-! P1641: the copy is an extraction over the same input with the same charts, as soon as the moduli, the requests, the
Cauchy clause and the spatial comparison hold on the record space. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1641
open I01 P557

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem embedded_cons {e : Rec} (h : Cons e) : embeddedPart (rebuilt x) e = e.2.1.2 :=
  Prod.ext rfl (funext h)

theorem embedded_record (ω : Ω) : embeddedPart (rebuilt x) (record x ω) = embeddedPart x ω :=
  embedded_cons (x := x) (cons_record ω)

theorem embedded_ae (hx : IsRawChartExtraction x) : embeddedPart (rebuilt x) =ᵐ[lawOf x] fun e => e.2.1.2 :=
  (cons_ae hx).mono fun _ h => embedded_cons h

theorem map_law {B : Type*} [MeasurableSpace B] (hx : IsRawChartExtraction x) {g : Rec → B} (hg : AEMeasurable g (lawOf x)) :
    (lawOf x).map g = x.primary.law.map (g ∘ record x) :=
  AEMeasurable.map_map_of_aemeasurable hg (record_aemeasurable hx)

theorem neutralPast_rebuilt : Measurable (neutralPast (rebuilt x)) :=
  tree_measurable.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp (finite_measurable j))

theorem rebuilt_neutral (hx : IsRawChartExtraction x) : IsNeutralEmbedding (rebuilt x) := by
  obtain ⟨q,hq,h⟩ := hx.2.2.1
  have hE : AEMeasurable (embeddedPart (rebuilt x)) (lawOf x) := ⟨_,measurable_snd.fst.snd,embedded_ae hx⟩
  refine ⟨q,hq,?_⟩
  change (lawOf x).map _ = ((lawOf x).map _) ⊗ₘ _
  rw [map_law hx (neutralPast_rebuilt.aemeasurable.prodMk hE), map_law hx neutralPast_rebuilt.aemeasurable,
    show (fun e => (neutralPast (rebuilt x) e,embeddedPart (rebuilt x) e)) ∘ record x =
      fun ω => (neutralPast x ω,embeddedPart x ω) from funext fun ω => Prod.ext rfl (embedded_record ω)]
  exact h

theorem rebuilt_input (hx : IsRawChartExtraction x) :
    (rebuilt x).primary.law.map (surfaceInput (rebuilt x)) = P1599.inputLaw x := by
  have hE : AEMeasurable (embeddedPart (rebuilt x)) (lawOf x) := ⟨_,measurable_snd.fst.snd,embedded_ae hx⟩
  refine (map_law hx (g := surfaceInput (rebuilt x)) (tree_measurable.aemeasurable.prodMk hE)).trans ?_
  exact congrArg (fun f => x.primary.law.map f) (funext fun ω => Prod.ext rfl (embedded_record ω))

theorem rebuilt_chart (hx : IsRawChartExtraction x) (j : ℕ) :
    (rebuilt x).primary.law.map (chartStage (rebuilt x) j) = x.primary.law.map (chartStage x j) :=
  (map_law hx (g := chartStage (rebuilt x) j) (copy_charts x.primary.scale (lawOf x) j).1.aemeasurable).trans
    (congrArg (fun f => x.primary.law.map f) (funext fun ω => chartStage_record x _ _ j ω))

theorem rebuilt_raw (hm : MosaicLimitsExist) (hx : IsRawChartExtraction x) (h1 : ExplorationMesh (rebuilt x).primary)
    (h2 : PrimaryRequests (rebuilt x).primary) (h3 : PrimaryObservationCauchy (rebuilt x).primary)
    (h4 : ∀ᵐ e ∂lawOf x, (rebuilt x).SpatialComparison e) : IsRawChartExtraction (rebuilt x) := by
  have hc : PrimaryCellComparison (rebuilt x).primary := by
    filter_upwards [cells_near hx, h4] with e h h' using ⟨h,h'.2.1⟩
  have hp : IsPrimaryExtraction (rebuilt x).primary := ⟨hx.1.1.1.1,finite_laws hx,rebuilt_D7_1 hx,rebuilt_encoding hx,
    rebuilt_mesh hx,rebuilt_joint hx,hc,rebuilt_labels hx,h1,rebuilt_fill hx,h2,h3⟩
  have hs : Measurable (rebuilt x).sphere := measurable_snd.fst.snd.fst.fst
  have hh : Measurable (rebuilt x).height := measurable_snd.fst.snd.fst.snd
  have hl : (rebuilt x).primary.law.map (fun e => ((rebuilt x).sphere e,(rebuilt x).height e)) =
      x.primary.law.map (fun ω => (x.sphere ω,x.height ω)) := map_law hx (hs.prodMk hh).aemeasurable
  exact ⟨⟨⟨hp,hm Rec _ hp⟩,hs,hh,hl ▸ hx.1.2.2.2.1,hl ▸ hx.1.2.2.2.2.1,h4⟩,copy_charts _ _,rebuilt_neutral hx,
    K15.explored_congr (rebuilt_input hx) hx.2.2.2⟩

/-- Along every subsequence an extraction is an extraction. -/
theorem restrict_raw (hm : MosaicLimitsExist) (ht : S48.TreeExists) (hf : S48.FanTheorem) (hx : IsRawChartExtraction x)
    {r : ℕ → ℕ} (hr : StrictMono r) : IsRawChartExtraction (x.restrict r) :=
  P969.raw_restrict hm (P1513.Gap1_of ht hf Ω x.primary (.inl hx.1.1.1) hx.1.1.2) hx hr

theorem standardCopy_of (hm : MosaicLimitsExist) (ht : S48.TreeExists) (hf : S48.FanTheorem)
    (H : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
      ExplorationMesh (rebuilt x).primary ∧ PrimaryRequests (rebuilt x).primary ∧
      PrimaryObservationCauchy (rebuilt x).primary ∧ ∀ᵐ e ∂lawOf x, (rebuilt x).SpatialComparison e) :
    P1599.StandardCopy := by
  intro Ω _ x hx k N hk
  have hx' := restrict_raw hm ht hf hx hk
  obtain ⟨h1,h2,h3,h4⟩ := H Ω _ hx'
  have hy := rebuilt_raw hm hx' h1 h2 h3 h4
  refine ⟨Rec,inferInstance,inferInstance,rebuilt (x.restrict k),id,strictMono_id,fun _ _ => rfl,
    ⟨past_le _ _,sources_measurable,fun s hs => restrict_raw hm ht hf hy hs,rebuilt_input hx'⟩,rfl,fun j => rebuilt_chart hx' j⟩

end CriticalFK.P1641
