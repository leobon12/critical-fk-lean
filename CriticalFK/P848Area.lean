import CriticalFK.P604Defs
import CriticalFK.P604Asm
import CriticalFK.P604Harm
import CriticalFK.P44Coupling
import CriticalFK.P47Shift
import MoT.S03A6B
import MoT.S05M4E

/-! P848, the area of the disk `below` as an integral against the area of the charged lateral field, and the measurability of the areas of the bands. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P848
open S49 P604

variable {γ : ℝ}

/-- The lateral field of the disk is locally a free field. -/
theorem loc_halfLat : Anc.LocGFF pWin halfLat := by
  have hle : pWin ≤ deletedPlane := fun u hu => by
    have h := (P603.mem_p.1 hu).1
    show u ∈ points deletedPlane
    rw [S03A6B.points_del]
    exact norm_pos_iff.1 h
  have h1 : Anc.LocGFF pWin (S03A6B.latD.map (chg 1 pWin id)) :=
    S03S2.locGFF_chg 1 ⟨differentiableOn_id, injOn_id _, fun _ hz => hle hz⟩ S03A6B.loc_latD
  have h2 : S03A6B.latD.map (chg 1 pWin id) = (latSampleLaw.map fun p => restrictField pWin p.1) := by
    have e : (chg 1 pWin id : Fld deletedPlane → PField) = restrictField pWin := funext fun h => S03S2.chg_incl 1 hle h
    rw [e, S03A6B.latD, Measure.map_map (Lib.N2_3R.measurable_restrictField hle) S03A6B.meas_rest]
    have e2 : (restrictField pWin ∘ restrictField deletedPlane : PlaneField → PField) = restrictField pWin := by
      funext h
      exact S03S2.rest_rest hle le_top h
    rw [e2]
    unfold latSampleLaw
    have := (measurePreserving_fst (μ := gaussField ⊤ latC) (ν := coefLaw)).map_eq
    conv_lhs => rw [← this]
    rw [Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) measurable_fst]
    rfl
  rw [h2] at h1
  have h3 := (Sk03.S2c_of (U := pWin) LatSample _ latSampleLaw (fun p => restrictField pWin p.1) (fun p => harm p.2) inferInstance
    ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).aemeasurable
    (fun z => measurable_harm.comp (measurable_snd.prodMk measurable_const))).1 (fun p => cont_harm_p p.2) h1
  rw [← latG_law]
  exact h3

theorem ae_good (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ G ∂halfLat, Sk03.AreaGood γ G := S05M4.ae_area hγ loc_halfLat

theorem cont_log : ContinuousOn (fun u : ℂ => Real.log ‖u‖) (points pWin) := P603.cont_logp

/-- The area of the charged lateral field. -/
def nu (γ : ℝ) (G : PField) : Measure ℂ := S01.normalizedChaos γ (charged γ G)

theorem nu_off (γ : ℝ) (G : PField) : nu γ G (points pWin)ᶜ = 0 := by
  have h : qArea γ (charged γ G) (points pWin)ᶜ = 0 := by
    unfold qArea
    split_ifs with H
    · exact H.choose_spec.1
    · rfl
  unfold nu S01.normalizedChaos
  rw [Measure.smul_apply, h, smul_zero]

/-- The exponent in the area of `below`. -/
def expo (γ l : ℝ) (w : Two) (G : PField) (M : ℝ) (u : ℂ) : ℝ :=
  2 / γ * Real.log (l / (perim γ G).toReal) + M - dfc (dr γ) w (Real.log ‖u‖ + endT (dr γ) w M)

theorem mass_below (hγ : γ ∈ Ioo (0 : ℝ) 2) (l M : ℝ) {w : Two} (hw : Continuous (dfc (dr γ) w)) {G : PField} (hG : Sk03.AreaGood γ G) :
    S49.mass γ (below γ l (w, G, M)) = ∫⁻ u, ENNReal.ofReal (Real.exp (γ * expo γ l w G M u)) ∂nu γ G := by
  have c1 : ContinuousOn (expo γ l w G M) (points pWin) :=
    continuousOn_const.sub (hw.comp_continuousOn (cont_log.add continuousOn_const))
  have c2 : ContinuousOn (fun u : ℂ => -(Q γ * Real.log ‖u‖)) (points pWin) := (continuousOn_const.mul cont_log).neg
  have e : below γ l (w, G, M) = charged γ G + regular pWin (expo γ l w G M) := by
    unfold below charged
    rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont c2) (S03S2.loc_cont c1)]
    congr 1
    refine S03S2.reg_congr fun u _ => ?_
    unfold expo
    ring
  have h1 := (S03A2M.area_add hγ hG c2).1
  unfold S49.mass S41.area
  rw [ite_eq_right hγ.2.ne, e, P47.normalizedChaos_add hγ (h := charged γ G) h1 c1, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rfl

theorem measurable_nu (γ : ℝ) {B : Set ℂ} (hB : MeasurableSet B) : Measurable fun G => nu γ G B := by
  have h := ((S03A2M.choice_borel γ).1 pWin).1.comp (Lib.N25_2.measurable_add_fld (regular pWin fun u => -(Q γ * Real.log ‖u‖)))
  exact ((Measure.measurable_coe hB).comp h).const_mul _

theorem measurableSet_band (s : ℝ) : MeasurableSet (band s) := by
  have h : Measurable fun u : ℂ => -Real.log ‖u‖ := (Real.measurable_log.comp measurable_norm).neg
  exact (measurableSet_singleton 0).compl.inter ((measurableSet_lt measurable_norm measurable_const).inter
    ((measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)))

end CriticalFK.P848
