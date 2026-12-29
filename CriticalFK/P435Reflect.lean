import CriticalFK.S41Lines
import CriticalFK.P281Len
import CriticalFK.P289Geom
import MoT.S13XE

/-! P435, part 2: `Q9_reflect`. The mirror `z ↦ -z̄` carries the cut by `SLE_4(-1;0)` to the cut by `SLE_4(0;-1)` and exchanges the
two ordered chains (`MoT.S13X.sector_mir`). The law of the beads is invariant (`P281.beadLaw_refl`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435
open S41 MoT.S13X
open IGBlueprint.Lib.N5_3Fin (Good)

/-- The mirror image of a cut. -/
def mir (p : Cut) : Cut := (mirrorField p.1, p.2.map mirror)

theorem measurable_mirC : Measurable mir := (P281.meas_mirror.comp measurable_fst).prodMk (measurable_mir.comp measurable_snd)

theorem raw_mir (p : Cut) : (mir p).raw = mR p.raw := by
  funext n
  show RawChain.single _ n = (RawChain.single _ n).map _
  unfold RawChain.single
  split_ifs <;> rfl

theorem raw_good {p : Cut} (hp : Good p.2) : GoodC p.raw := fun i l h c e => by
  have := P289.raw_eq e
  rw [this.2.2]; exact hp

/-- The two ordered chains are mirrored and exchanged. -/
theorem side_mir (γ : ℝ) {p : Cut} (hp : Good p.2) (s : Side) : (mir p).side γ s.opp = cF γ (p.side γ s) := by
  have hl : S13C0.Labelled p.raw := S13C0.labelled_single _
  obtain ⟨d, h1, h2⟩ := sector_mir (γ := γ) hl (raw_good hp) s
  unfold Cut.side
  rw [raw_mir, h2, h1, cF_plain]

/-- Exchange and mirror two ordered chains. -/
def swapMir (x : Chain (Bead 2) × Chain (Bead 2)) : Chain (Bead 2) × Chain (Bead 2) := (cF 2 x.2, cF 2 x.1)

theorem measurable_swapMir : Measurable swapMir := (measurable_cF.comp measurable_snd).prodMk (measurable_cF.comp measurable_fst)

theorem mir_mir' (p : Cut) : mir (mir p) = p := Prod.ext (P281.mirror_mirror _) (mir_mir _)

theorem sides_mir {p : Cut} (hp : Good p.2) : p.sides 2 = swapMir ((mir p).sides 2) := by
  have hq : Good (mir p).2 := mir_good hp
  have h1 := side_mir 2 hq .right
  have h2 := side_mir 2 hq .left
  rw [mir_mir'] at h1 h2
  exact Prod.ext h1 h2

theorem prob_line (t : Side) : IsProbabilityMeasure (lineTouching t) :=
  P289.Q5_geometry_of.2.2.2 _ _ (by cases t; exacts [Or.inr rfl, Or.inl rfl]) (by cases t; exacts [Or.inl rfl, Or.inr rfl])

theorem good_line (t : Side) : ∀ᵐ c ∂lineTouching t, Good c :=
  (P289.Q5_geometry_of.1 _ _ (by cases t; exacts [Or.inr rfl, Or.inl rfl]) (by cases t; exacts [Or.inl rfl, Or.inr rfl])).mono
    fun _ h => ⟨h.2.1, h.2.2.1⟩

/-- The laws of the surface with the line, for the two banks. -/
theorem law_mir : MeasurePreserving mir (D3.prod (lineTouching .left)) (D3.prod (lineTouching .right)) := by
  have := prob_line .left
  refine ⟨measurable_mirC, ?_⟩
  have h1 : (lineTouching .left).map (fun c => c.map mirror) = lineTouching .right :=
    Lib.N3_2.adj_mirror 4 0 (-1) (by norm_num)
  have h2 : D3.map mirrorField = D3 := P281.beadLaw_refl (P281.refl_mirror 2) 3
  have h3 := Measure.map_prod_map D3 (lineTouching .left) P281.meas_mirror measurable_mir
  rw [h1, h2] at h3
  exact h3.symm

/-! ## The families of beads and chains -/

theorem measurable_setLen (s : Side) (l : ℝ) : Measurable (setLen 2 s l) :=
  S08I.measurable_shiftBy measurable_id
    (measurable_const.mul (Real.measurable_log.comp (measurable_const.div (P281.measurable_len 2 s).ennreal_toReal)))

/-- Integrals against the bead with one prescribed length. -/
theorem lintegral_beadBy (W : ℝ) (s : Side) (l : ℝ) {G : HField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, G h ∂beadBy 2 W s l = ENNReal.ofReal (2 / 2 * l ^ (-1 - rate 2 W)) *
      ∫⁻ h, len 2 s h ^ rate 2 W * G (setLen 2 s l h) ∂noise.map (beadShape 2 W) := by
  have a := P281.aem_shape 2 W
  have m1 : Measurable fun h => len 2 s h ^ rate 2 W := (P281.measurable_len 2 s).pow_const _
  have e : beadBy 2 W s l = ENNReal.ofReal (2 / 2 * l ^ (-1 - rate 2 W)) •
      ((noise.map (beadShape 2 W)).withDensity fun h => len 2 s h ^ rate 2 W).map (setLen 2 s l) := by
    have a' : AEMeasurable (beadShape 2 W) (noise.withDensity fun ω => len 2 s (beadShape 2 W ω) ^ rate 2 W) :=
      a.mono_ac (withDensity_absolutelyContinuous _ _)
    unfold beadBy
    rw [show (fun ω => setLen 2 s l (beadShape 2 W ω)) = setLen 2 s l ∘ beadShape 2 W from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_setLen s l).aemeasurable a']
    congr 2
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply_of_aemeasurable a' hB, withDensity_apply _ hB, withDensity_apply₀ _ (a.nullMeasurable hB),
      Measure.restrict_map_of_aemeasurable a hB, lintegral_map' m1.aemeasurable (a.mono_measure Measure.restrict_le_self)]
  rw [e, lintegral_smul_measure, lintegral_map hG (measurable_setLen s l),
    smul_eq_mul]
  exact congrArg _ (lintegral_withDensity_eq_lintegral_mul _ m1 (hG.comp (measurable_setLen s l)))

theorem beadBy_mir (W : ℝ) (s : Side) (l : ℝ) {G : HField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, G (mirrorField h) ∂beadBy 2 W s l = ∫⁻ h, G h ∂beadBy 2 W s.opp l := by
  have m : Measurable fun h => G (mirrorField h) := hG.comp P281.meas_mirror
  have m2 : Measurable fun h => len 2 s h ^ rate 2 W * G (mirrorField (setLen 2 s l h)) :=
    ((P281.measurable_len 2 s).pow_const _).mul (m.comp (measurable_setLen s l))
  rw [lintegral_beadBy W s l m, lintegral_beadBy W s.opp l hG]
  congr 1
  conv_lhs => rw [← P281.shapeLaw_refl (P281.refl_mirror 2) W, lintegral_map m2 P281.meas_mirror]
  refine lintegral_congr fun h => ?_
  simp only [setLen, P281.len_mirror, P281.mirror_shift, P281.mirror_mirror]

theorem disk_mir (s : Side) (l : ℝ) {F : Chain (Bead 2) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F (cF 2 (plainBeads 2 r)) ∂diskBy 2 2 s l = ∫⁻ r, F (plainBeads 2 r) ∂diskBy 2 2 s.opp l := by
  have m1 : Measurable fun r : RawChain HField => F (plainBeads 2 r) := hF.comp (measurable_plainBeads 2)
  have m2 : Measurable fun r : RawChain HField => F (cF 2 (plainBeads 2 r)) := hF.comp (measurable_cF.comp (measurable_plainBeads 2))
  have m3 : Measurable fun h : HField => F (plainBeads 2 (RawChain.single h)) := m1.comp RawChain.measurable_single
  unfold diskBy
  rw [lintegral_map m1 RawChain.measurable_single, lintegral_map m2 RawChain.measurable_single, ← beadBy_mir 2 s l m3]
  refine lintegral_congr fun h => ?_
  rw [cF_plain]
  congr 2
  funext n
  unfold RawChain.map RawChain.single
  split_ifs <;> rfl

theorem near_two : Near 2 := ⟨by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num, le_rfl⟩

theorem chain_mir (h : Q3_reflect_chain) (s : Side) {T : ℝ} (hT : 0 < T) {F : Chain (Bead 2) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F (cF 2 (plainBeads 2 r)) ∂chainBy 2 1 s T = ∫⁻ r, F (plainBeads 2 r) ∂chainBy 2 1 s.opp T := by
  have h1 := (h 2 near_two s T hT F hF).1
  have e : chainWeight 2 = 1 := by norm_num [chainWeight]
  rw [e] at h1
  rw [← h1]
  exact lintegral_congr fun r => by rw [cF_plain]; rfl

instance sfinite_bead (W : ℝ) (s : Side) (l : ℝ) : SFinite (beadBy 2 W s l) := by unfold beadBy; infer_instance
instance sfinite_disk (s : Side) (l : ℝ) : SFinite (diskBy 2 2 s l) := by unfold diskBy; infer_instance
instance sfinite_chain (s : Side) (T : ℝ) : SFinite (chainBy 2 1 s T) := by unfold chainBy; infer_instance

theorem Q9_reflect_of (h : CriticalFK.S41.Q3_reflect_chain) : CriticalFK.S41.Q9_reflect := by
  rintro ⟨hm, c, c0, c1, hc⟩
  change AEMeasurable (Cut.sides 2) (D3.prod (lineTouching .right)) at hm
  have := prob_line .left
  have hae : ∀ᵐ p ∂D3.prod (lineTouching .left), Cut.sides 2 p = swapMir (Cut.sides 2 (mir p)) :=
    (Measure.quasiMeasurePreserving_snd.ae (good_line .left)).mono fun p hp => sides_mir hp
  have hm' : AEMeasurable (fun p => Cut.sides 2 (mir p)) (D3.prod (lineTouching .left)) :=
    hm.comp_quasiMeasurePreserving law_mir.quasiMeasurePreserving
  refine ⟨(measurable_swapMir.comp_aemeasurable hm').congr (hae.mono fun _ e => e.symm), c, c0, c1, fun F hF => ?_⟩
  have mF : Measurable fun x => F (swapMir x) := hF.comp measurable_swapMir
  calc ∫⁻ p, F (Cut.sides 2 p) ∂D3.prod (lineTouching .left)
      = ∫⁻ p, F (swapMir (Cut.sides 2 (mir p))) ∂D3.prod (lineTouching .left) := lintegral_congr_ae (hae.mono fun p e => congrArg F e)
    _ = ∫⁻ q, F (swapMir (Cut.sides 2 q)) ∂D3.prod (lineTouching .right) := by
        rw [← law_mir.map_eq, lintegral_map' _ law_mir.measurable.aemeasurable]
        rw [law_mir.map_eq]; exact mF.comp_aemeasurable hm
    _ = _ := hc _ mF
    _ = _ := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
        have mp := measurable_plainBeads 2
        show ∫⁻ x, ∫⁻ y, F (cF 2 (plainBeads 2 y), cF 2 (plainBeads 2 x)) ∂chainBy 2 1 .left T ∂diskBy 2 2 .right T =
          ∫⁻ x, ∫⁻ y, F (plainBeads 2 x, plainBeads 2 y) ∂diskBy 2 2 .left T ∂chainBy 2 1 .right T
        have e1 : ∀ x : RawChain HField, ∫⁻ y, F (cF 2 (plainBeads 2 y), cF 2 (plainBeads 2 x)) ∂chainBy 2 1 .left T =
            ∫⁻ y, F (plainBeads 2 y, cF 2 (plainBeads 2 x)) ∂chainBy 2 1 .right T := fun x =>
          chain_mir h .left hT (F := fun z => F (z, cF 2 (plainBeads 2 x))) (hF.comp (measurable_id.prodMk measurable_const))
        simp only [e1]
        rw [lintegral_lintegral_swap]
        · exact lintegral_congr fun y => disk_mir .right T (F := fun z => F (plainBeads 2 y, z)) (hF.comp (measurable_const.prodMk measurable_id))
        · exact (hF.comp ((mp.comp measurable_snd).prodMk (measurable_cF.comp (mp.comp measurable_fst)))).aemeasurable

end CriticalFK.P435
