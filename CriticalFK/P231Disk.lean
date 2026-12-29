import CriticalFK.P101DiskLaw
import CriticalFK.P129Radial
import CriticalFK.P227PoolKernel
import CriticalFK.S07DefsSigned
import CriticalFK.S10Checks
import CriticalFK.P202Dirichlet
import CriticalFK.P205Density

/-! P231: a critical disk of any perimeter with a sampled source, a sampled target and an
independent field is a mixture of the critical inputs. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11 S04

instance gff_prob (c : ℝ) : IsProbabilityMeasure (gffLaw dWin (fun _ => c)) :=
  IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
    (P202.admissible_of_dirichlet S10.round_isDirichletDomain)
    ((locallyIntegrable_const _).locallyIntegrableOn _)

/-- Source and target number `j` of one list. -/
def ends (j : ℕ) (e : ℂ × (ℕ → ℂ)) : ℂ × ℂ := (e.1, e.2 j)

theorem measurable_ends (j : ℕ) : Measurable (ends j) :=
  measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)

theorem map_ends (ν : Measure ℂ) (j : ℕ) :
    (P227.endpointLaw 0 ν).map (ends j) = (seedLaw 0 ν).prod (seedLaw 0 ν) := by
  have hp : IsProbabilityMeasure (densePoolLaw 0 ν) := by unfold densePoolLaw; infer_instance
  have hev : (densePoolLaw 0 ν).map (fun y => y j) = seedLaw 0 ν :=
    Measure.infinitePi_map_eval _ j
  have h := Measure.map_prod_map (seedLaw 0 ν) (densePoolLaw 0 ν) measurable_id
    (measurable_pi_apply j)
  rw [Measure.map_id, hev] at h
  exact h.symm

theorem coe_finiteVersion (μ : Measure ℂ) [h : IsFiniteMeasure μ] :
    ((finiteVersion μ : FiniteMeasure ℂ) : Measure ℂ) = μ := by
  have e : finiteVersion μ = ⟨μ, h⟩ := dite_eq_left h
  rw [e]; rfl

/-- The total length of almost every shape is positive and finite: the critical disk with
the junk perimeter zero has a positive perimeter. -/
theorem zero_disk (h : S04.L4_4_limit) :
    ∀ᵐ D ∂S04.criticalDisk 0, ((D.2.2 : Measure ℂ) univ).toReal ≠ 0 := by
  obtain ⟨hb, hs⟩ := P129.critical_facts h
  have hm : Measurable fun ω => diskState 2 (S04.diskField 2 0 ω) :=
    (P130.measurable_state 2).comp (P130.measurable_disk 2 (s := fun _ => 0) measurable_const)
  have hS : MeasurableSet {D : DiskState | ((D.2.2 : Measure ℂ) univ).toReal ≠ 0} :=
    ((P91.measurable_mass.comp measurable_snd.snd).ennreal_toReal
      (measurableSet_singleton 0)).compl
  have e2 : shapeLaw 2 = stripNoiseLaw := by unfold shapeLaw; exact ite_eq_left rfl
  unfold S04.criticalDisk diskLaw
  rw [e2]
  refine (ae_map_iff hm.aemeasurable hS).2 (hs.mono fun ω hω => ?_)
  have e0 : S04.diskField 2 0 ω = shift (stripShape 2 ω) 0 := by
    unfold S04.diskField perimeterShift; simp
  have e1 : (stripLength 2 (S04.diskField 2 0 ω)).map compactify univ =
      ENNReal.ofReal (boundaryScale 2) * shapePerimeter 2 ω := by
    rw [Measure.map_apply P91.measurable_compactify MeasurableSet.univ, preimage_univ, e0]
    unfold stripLength
    rw [Measure.smul_apply, smul_eq_mul, P130.initial_shift, Measure.smul_apply, smul_eq_mul]
    simp [shapePerimeter]
  have e3 : ((diskState 2 (S04.diskField 2 0 ω)).2.2 : Measure ℂ) univ =
      ENNReal.ofReal (boundaryScale 2) * shapePerimeter 2 ω := by
    have hf : IsFiniteMeasure ((stripLength 2 (S04.diskField 2 0 ω)).map compactify) :=
      ⟨by rw [e1]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hω.2)⟩
    exact (congrArg (fun μ : Measure ℂ => μ univ) (coe_finiteVersion _)).trans e1
  show ((_ : Measure ℂ) univ).toReal ≠ 0
  rw [e3]
  exact ENNReal.toReal_ne_zero.2
    ⟨mul_ne_zero (ENNReal.ofReal_pos.2 hb).ne' hω.1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω.2⟩

/-- A set which is null for almost every member of a family is null for the mixture. -/
theorem bind_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}
    {f : α → Measure β} (hf : Measurable f) {B : Set β} (hB : MeasurableSet B)
    (h : ∀ᵐ a ∂m, f a B = 0) : m.bind f B = 0 := by
  rw [Measure.bind_apply hB hf.aemeasurable, lintegral_congr_ae h]; simp

/-- The law of the pair (parameter, sample) for a measurable probability family. -/
theorem measurable_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → Measure β} (hf : Measurable f) (hp : ∀ a, IsProbabilityMeasure (f a)) :
    Measurable fun a => (f a).map (fun b => (a, b)) := by
  let κ : Kernel α β := ⟨f, hf⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  exact P91.measurable_graph κ

theorem measurable_prescribed {l : ℝ} (hl : 0 < l) :
    Measurable (prescribedTargetLaw 2 l) := by
  have h := (P101.measurable_J (γ := 2) (Or.inr rfl)).comp
    ((measurable_const.mul measurable_id).prodMk
      (measurable_const.mul (measurable_const.sub measurable_id)) :
      Measurable fun t : ℝ => (l * t, l * (1 - t)))
  have e : prescribedTargetLaw 2 l = fun t => S05.J 2 (l * t, l * (1 - t)) := by
    funext t
    have h3 : S05.total (l * t, l * (1 - t)) = l := by unfold S05.total; ring
    show _ = prescribedTargetLaw 2 (S05.total (l * t, l * (1 - t)))
      (l * t / S05.total (l * t, l * (1 - t)))
    rw [h3, mul_div_cancel_left₀ _ hl.ne']
  rw [e]; exact h

theorem measurable_gff : Measurable fun c : ℝ => gffLaw dWin (fun _ => c) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hm : Measurable fun p : ℝ × Fld dWin => shift p.2 p.1 :=
    IGBlueprint.Lib.N25_2.measurable_shiftMap.comp measurable_swap
  have e : (fun c : ℝ => gffLaw dWin (fun _ => c) A) =
      fun c => gffLaw dWin (fun _ => 0) (Prod.mk c ⁻¹' ((fun p : ℝ × Fld dWin =>
        shift p.2 p.1) ⁻¹' A)) := funext fun c =>
    P205.gffLaw_const (P202.admissible_of_dirichlet S10.round_isDirichletDomain) c hA
  rw [e]
  exact measurable_measure_prodMk_left (hm hA)

variable {c : ℝ} {G : Set (S05.MarkedD × Fld dWin)}

/-- Fixed marks for which almost every field is good. -/
def goodMarks (c : ℝ) (G : Set (S05.MarkedD × Fld dWin)) : Set S05.MarkedD :=
  {d | gffLaw dWin (fun _ => c) {u | (d, u) ∈ Gᶜ} = 0}

theorem measurable_goodMarks (hG : MeasurableSet G) : MeasurableSet (goodMarks c G) :=
  measurable_measure_prodMk_left hG.compl (measurableSet_singleton 0)

/-- **Sampled marks.** From the inputs with prescribed splits to source and target sampled
from the boundary length, for every positive perimeter. -/
theorem sampled_marks (h : S04.L4_4_limit) (hG : MeasurableSet G)
    (hf : ∀ z ∈ F04.positiveQuadrant, ∀ᵐ x ∂S07.signedInputLaw z c, x ∈ G)
    {l : ℝ} (hl : 0 < l) (j : ℕ) :
    ∀ᵐ D ∂S04.criticalDisk l, ∀ᵐ e ∂P227.endpointLaw 0 (D.2.2 : Measure ℂ),
      (((D, e.1), e.2 j) : S05.MarkedD) ∈ goodMarks c G := by
  have hd := P101.disk_good h (Or.inr rfl) hl
  have : IsProbabilityMeasure (diskLaw 2 l) := P101.disk_prob (Or.inr rfl) l
  have hH := measurable_goodMarks (c := c) hG
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, prescribedTargetLaw 2 l t (goodMarks c G)ᶜ = 0 := by
    intro t ht
    have hz : ((l * t, l * (1 - t)) : ℝ × ℝ) ∈ F04.positiveQuadrant :=
      ⟨mul_pos hl ht.1, mul_pos hl (sub_pos.2 ht.2)⟩
    have h2 := Measure.ae_ae_of_ae_prod (hf _ hz)
    have e : S05.J 2 (l * t, l * (1 - t)) = prescribedTargetLaw 2 l t := by
      have h3 : S05.total (l * t, l * (1 - t)) = l := by unfold S05.total; ring
      show prescribedTargetLaw 2 (S05.total (l * t, l * (1 - t)))
        (l * t / S05.total (l * t, l * (1 - t))) = _
      rw [h3, mul_div_cancel_left₀ _ hl.ne']
    rw [e] at h2
    exact h2
  have h3 : ((volume.restrict (Ioo (0 : ℝ) 1)).bind (prescribedTargetLaw 2 l))
      (goodMarks c G)ᶜ = 0 :=
    bind_null (measurable_prescribed hl) hH.compl ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h1))
  rw [← P91.tonelli (γ := 2) hl hd] at h3
  have h4 := P91.graph_apply (μ := sampledRootLaw 2 l)
    (P91.lenOf (fun p : RootedState => p.1) measurable_fst) hH.compl
  have h5 := h4.symm.trans h3
  rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hH.compl)] at h5
  have h6 : ∀ᵐ D ∂diskLaw 2 l, ∀ᵐ x ∂lengthProbability (D.2.2 : Measure ℂ),
      lengthProbability (D.2.2 : Measure ℂ) {y | ((D, x), y) ∈ (goodMarks c G)ᶜ} = 0 := by
    have hk : Measurable fun p : DiskState => (P91.lenOf id measurable_id p).map (Prod.mk p) :=
      P91.measurable_graph _
    have h7 := Measure.ae_ae_of_ae_bind (m := diskLaw 2 l) hk.aemeasurable h5
    exact h7.mono fun D hD => ae_of_ae_map measurable_prodMk_left.aemeasurable hD
  filter_upwards [h6, hd] with D h8 h9
  have hpos : 0 < (D.2.2 : Measure ℂ) univ := by
    rw [h9.2.1]; exact ENNReal.ofReal_pos.2 hl
  have hs : seedLaw 0 (D.2.2 : Measure ℂ) = lengthProbability (D.2.2 : Measure ℂ) := by
    unfold seedLaw; exact ite_eq_left ⟨hpos, measure_lt_top _ _⟩
  have hB : MeasurableSet {q : ℂ × ℂ | ((D, q.1), q.2) ∈ goodMarks c G} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hH
  have h10 : ∀ᵐ q ∂(seedLaw 0 (D.2.2 : Measure ℂ)).prod (seedLaw 0 (D.2.2 : Measure ℂ)),
      ((D, q.1), q.2) ∈ goodMarks c G := by
    refine (Measure.ae_prod_iff_ae_ae hB).2 ?_
    rw [hs]
    exact h8
  rw [← map_ends _ j] at h10
  exact ae_of_ae_map (measurable_ends j).aemeasurable h10

/-- The same with the field first. -/
theorem sampled_field (h : S04.L4_4_limit) (hG : MeasurableSet G)
    (hf : ∀ z ∈ F04.positiveQuadrant, ∀ᵐ x ∂S07.signedInputLaw z c, x ∈ G)
    {l : ℝ} (hl : 0 < l) (j : ℕ) :
    ∀ᵐ D ∂S04.criticalDisk l, ∀ᵐ u ∂gffLaw dWin (fun _ => c),
      P227.endpointLaw 0 (D.2.2 : Measure ℂ) {e | (((D, e.1), e.2 j), u) ∈ Gᶜ} = 0 := by
  filter_upwards [sampled_marks h hG hf hl j] with D hD
  have hB : MeasurableSet {q : (ℂ × (ℕ → ℂ)) × Fld dWin | (((D, q.1.1), q.1.2 j), q.2) ∈ G} :=
    (((measurable_const.prodMk measurable_fst.fst).prodMk
      ((measurable_pi_apply j).comp measurable_fst.snd)).prodMk measurable_snd) hG
  have h1 : ∀ᵐ e ∂P227.endpointLaw 0 (D.2.2 : Measure ℂ), ∀ᵐ u ∂gffLaw dWin (fun _ => c),
      (((D, e.1), e.2 j), u) ∈ G := hD
  exact (Measure.ae_ae_comm hB).1 h1

end CriticalFK.P231
