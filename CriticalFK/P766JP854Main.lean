import CriticalFK.P766JP854Core
import CriticalFK.P766JP854Meas
import CriticalFK.P766JP854Read
import CriticalFK.P766JPlan

/-! Copy of `P854Main` for the path `jumpReadout` (P766).
P854: **the field in the remaining disk at a passage is fresh** (`P470.Gap3`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J.P854
open CriticalFK.P470
open S05 S07 S11 S44 P470
open F04 (positiveQuadrant)

theorem measurable_fr (a : Bool) (r : ℝ) : Measurable (fr a r) := by
  have he : Measurable fun v : LengthPath => (hit a r v).toNNReal := (measurable_hit a r).ennreal_toNNReal
  exact measurable_glue measurable_id he (measurable_const_path (P104.measurable_eval measurable_id he))

theorem map_density {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {f : Ω → Y} (hf : MeasurableEmbedding f) (g : Y → ℝ≥0∞) :
    (μ.map f).withDensity g = (μ.withDensity fun ω => g (f ω)).map f := by
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs, hf.map_apply, withDensity_apply _ (hf.measurable hs), hf.restrict_map, hf.lintegral_map]

theorem aem_glue {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {E S : ℕ → Set Ω} (hE : ∀ n, NullMeasurableSet (E n) μ)
    (hES : ∀ n, E n ⊆ S n) (hcov : ∀ᵐ ω ∂μ, ∃ n, ω ∈ E n) {f : Ω → Y} {g : ℕ → Ω → Y} (hg : ∀ n, AEMeasurable (g n) (μ.restrict (S n)))
    (hfg : ∀ᵐ ω ∂μ, ∀ n, ω ∈ E n → f ω = g n ω) : AEMeasurable f μ := by
  have hU : μ.restrict (⋃ n, E n) = μ := by
    rw [Measure.restrict_congr_set (t := univ), Measure.restrict_univ]
    exact eventuallyEqSet_iff.2 (hcov.mono fun ω hω => ⟨fun _ => mem_univ _, fun _ => mem_iUnion.2 hω⟩)
  rw [← hU]
  refine aemeasurable_iUnion_iff.2 fun n => ((hg n).mono_measure (Measure.restrict_mono_set μ (hES n))).congr ?_
  exact (ae_restrict_iff'₀ (hE n)).2 (hfg.mono fun ω h hω => (h n hω).symm)

/-- **The gap `J.Gap3`.** -/
theorem Gap3_of : J.Gap3 := by
  intro H z a r h0 h1 T T'
  have := K_prob' (add_pos T.pos.1 T.pos.2 : 0 < total z)
  have std := std_sample.1
  have hz := T.pos
  have hz' := T'.pos
  have ht : total (cutT a r z) = total z := cutT_total a r z
  set z' := cutT a r z with hzz
  let E : ℕ → Set (S05.D × Fld dWin) := fun n => {ω | IO a r z n (sg z' ω)}
  let S : ℕ → Set (S05.D × Fld dWin) := fun n => SN n z'
  let O : Set (S05.D × Fld dWin) := {ω | ∃ n n₂ ch ch₂ t t₂, Dbl z z' ω n n₂ ch ch₂ t t₂}
  have hO : ∀ᵐ ω ∂Pw (total z), ω ∈ O := ae_double H h0 T T'
  have hE : ∀ n, NullMeasurableSet (E n) (Pw (total z)) := fun n => ht ▸ IO_null H a r z T' n
  have hfr := fun n => fresh_om H hz' n
  have hSN := fun n => SN_null H hz' n
  rw [ht] at hfr hSN
  have hdO := fun n => dO_aem H z T' n
  rw [ht] at hdO
  have hsg := (sg_law H hz').1
  rw [ht] at hsg
  have hES : ∀ n, E n ⊆ S n := fun n ω h => IO_cut h
  have hcov : ∀ᵐ ω ∂Pw (total z), ∃ n, ω ∈ E n := hO.mono fun ω ⟨n, _, _, _, _, _, Q⟩ => ⟨n, (point h0 h1 hz Q).1⟩
  have hdis : ∀ᵐ ω ∂Pw (total z), ∀ n m, ω ∈ E n → ω ∈ E m → n = m := hO.mono fun ω ⟨n, _, _, _, _, _, Q⟩ i j hi hj =>
    ((point h0 h1 hz Q).2.1 i hi).trans ((point h0 h1 hz Q).2.1 j hj).symm
  have hkκ : ∀ᵐ ω ∂Pw (total z), ∀ n, ω ∈ E n → cK a r (inp (ratio z) ω) = kF n (sg z' ω).1 (sg z' ω).2 ω.2 :=
    hO.mono fun ω ⟨n, _, _, _, _, _, Q⟩ i hi => by
      obtain ⟨-, p2, -, -, p5, -⟩ := point h0 h1 hz Q
      obtain rfl := p2 i hi
      exact p5
  have hcS : ∀ᵐ ω ∂Pw (total z), ∀ n, ω ∈ E n → cS a r (inp (ratio z) ω) = dO z n (sg z' ω) :=
    hO.mono fun ω ⟨n, _, _, _, _, _, Q⟩ i hi => by
      obtain ⟨-, p2, -, p4, -⟩ := point h0 h1 hz Q
      obtain rfl := p2 i hi
      exact p4
  have mK : AEMeasurable (fun ω => cK a r (inp (ratio z) ω)) (Pw (total z)) := aem_glue hE hES hcov (fun n => (hfr n).1) hkκ
  have mS : AEMeasurable (fun ω => cS a r (inp (ratio z) ω)) (Pw (total z)) := aem_glue hE hES hcov hdO hcS
  have mF : AEMeasurable (fun ω => (fr a r (Ln (inp (ratio z) ω)), cS a r (inp (ratio z) ω))) (Pw (total z)) :=
    ((measurable_fr a r).comp_aemeasurable (aem_len (bR_om H T))).prodMk mS
  have hem := emb (ratio z)
  have mW : ∀ {N : ℕ} {τ : Tst N}, AEMeasurable (fun ω => τ.W (ex (inp (ratio z) ω))) (Pw (total z)) := fun {N τ} => by
    have h := T.meas
    rw [← inp_law hz] at h
    exact (τ.aemW h).comp_measurable (measurable_inp _)
  refine ⟨?_, fun N τ hC hOk => ?_⟩
  · rw [← inp_law hz]
    exact hem.aemeasurable_map_iff.2 (mF.prodMk mK)
  have key := core (Λ := levelLaw 0) sep_rs (measurable_jr.comp_aemeasurable hsg) hE hSN hES hcov hdis mK (fun n => (hfr n).1) (fun n => by
      obtain ⟨ν, hν, e⟩ := (hfr n).2
      refine ⟨ν.map jr, inferInstance, ?_⟩
      have h2 := Measure.map_prod_map ν (levelLaw 0) measurable_jr measurable_id
      rw [Measure.map_id] at h2
      rw [h2, ← e, AEMeasurable.map_map_of_aemeasurable (measurable_jr.prodMap measurable_id).aemeasurable
        ((hsg.mono_measure Measure.restrict_le_self).prodMk (hfr n).1)]
      rfl) hkκ mF (G := fun ω => τ.W (ex (inp (ratio z) ω))) mW (fun ω => τ.W_le _) hO (by
      rintro ω ⟨n, n₂, ch, ch₂, t, t₂, Q⟩ ω' ⟨m, m₂, dh, dh₂, u, u₂, Q'⟩ e
      have e' : sg z' ω = sg z' ω' := jr_inj Q.pair.good'.tour (by
          show Steady (gE (inp (ratio z') ω)); rw [gE_crit Q.smp'.gm]; exact steady_crit _) Q'.pair.good'.tour (by
          show Steady (gE (inp (ratio z') ω')); rw [gE_crit Q'.smp'.gm]; exact steady_crit _) e
      obtain ⟨p1, -, p3, p4, -, p6⟩ := point h0 h1 hz Q
      obtain ⟨-, q2, q3, q4, -, q6⟩ := point h0 h1 hz Q'
      change IO a r z n (sg z' ω) at p1
      rw [e'] at p1
      obtain rfl := q2 n p1
      refine ⟨?_, ?_, fun i => ?_⟩
      · show (_, _) = (_, _)
        rw [p3, p4, q3, q4]
        change (mO a r z (sg z' ω), dO z n (sg z' ω)) = (mO a r z (sg z' ω'), dO z n (sg z' ω'))
        rw [e']
      · show τ.W _ = τ.W _
        rw [p6 N τ hC hOk, q6 N τ hC hOk]
        change WO a r z τ (sg z' ω) = WO a r z τ (sg z' ω')
        rw [e']
      · show IO a r z i (sg z' ω) ↔ IO a r z i (sg z' ω')
        rw [e'])
  have hac := withDensity_absolutelyContinuous (Pw (total z)) fun ω => τ.W (ex (inp (ratio z) ω))
  rw [← inp_law hz, map_density hem,
    AEMeasurable.map_map_of_aemeasurable (hem.aemeasurable_map_iff.2 ((mF.mono_ac hac).prodMk (mK.mono_ac hac))) hem.measurable.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (hem.aemeasurable_map_iff.2 (mF.mono_ac hac)) hem.measurable.aemeasurable]
  exact key

end CriticalFK.P766.J.P854
