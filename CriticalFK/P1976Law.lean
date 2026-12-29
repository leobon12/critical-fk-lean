import CriticalFK.P1862Marks
import CriticalFK.P475Each
import CriticalFK.P1854Past
import CriticalFK.P1854Ends
import CriticalFK.P494Limit
import CriticalFK.P348Seeds
import CriticalFK.P1940Seed

/-! P1976: laws. The disk with the points which uniform numbers name on its rim is a fresh disk (`marks_fresh`), the disk at a new source with one
target is a rooted disk with a uniform number (`ray_law`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1976
open S10 hiding rationalPoint
open P1854 (markLaw Mark unif birthDisk)
open S04 (DiskState diskLaw boundaryLabel boundaryCircle CircleLength)

/-! ### The marks -/

theorem K_prob : IsProbabilityMeasure (S05.K 2 1) := P101.K_prob P158.l44 (Or.inr rfl) one_pos

/-- **The root is averaged out.** -/
theorem averaged {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set (S05.D × Ω)} (hS : MeasurableSet S) {F : DiskState → ℝ≥0∞}
    (h : ∀ᵐ D ∂diskLaw 2 1, ∀ x ∈ boundaryCircle, μ {w | ((D, x), w) ∈ S} = F D) : ((S05.K 2 1).prod μ) S = ∫⁻ D, F D ∂diskLaw 2 1 := by
  have hK : S05.K 2 1 = ((diskLaw 2 1).prod P494.unif).map fun p => (p.1, boundaryLabel (p.1.2.2 : Measure ℂ) (-1) p.2) := P494.root_law
  have hu : IsProbabilityMeasure P494.unif := ⟨by simp [P494.unif]⟩
  have hg : Measurable fun d : S05.D => μ (Prod.mk d ⁻¹' S) := measurable_measure_prodMk_left hS
  rw [Measure.prod_apply hS, hK, lintegral_map hg P494.measurable_graph]
  refine (lintegral_prod _ (hg.comp P494.measurable_graph).aemeasurable).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [h] with D hD
  have h1 : ∀ t, μ (Prod.mk ((D, boundaryLabel (D.2.2 : Measure ℂ) (-1) t) : S05.D) ⁻¹' S) = F D := fun t =>
    hD _ (P91.label_mem _ (by simp [boundaryCircle]) t)
  simp only [Function.comp_apply, h1, lintegral_const, measure_univ, mul_one]

/-- The ends of one sample. -/
def ends (d : S05.D) (m : Mark) : ℂ × (ℕ → ℂ) :=
  ((birthDisk d (m 0)).2, fun j => boundaryLabel d.1.2.2 (birthDisk d (m 0)).2 (m (j + 1)))
def marksOf (p : S05.D × Mark) : MarkSample := (p.1.1, ends p.1 p.2)

theorem marksOf_meas : Measurable marksOf := by
  have h0 : Measurable fun p : S05.D × Mark => birthDisk p.1 (p.2 0) :=
    P1940.birthDisk_meas.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  refine measurable_fst.fst.prodMk (h0.snd.prodMk (measurable_pi_iff.2 fun j => ?_))
  have h1 : Measurable fun p : S05.D × Mark => birthDisk (birthDisk p.1 (p.2 0)) (p.2 (j + 1)) :=
    P1940.birthDisk_meas.comp (h0.prodMk ((measurable_pi_apply (j + 1)).comp measurable_snd))
  exact h1.snd

theorem split_law : markLaw.map (fun m : Mark => (m 0, fun j => m (j + 1))) = unif.prod markLaw := P348.infinitePi_head_tail unif

theorem ends_law {D : DiskState} (hD : CircleLength D.2.2 1) {x : ℂ} (hx : x ∈ boundaryCircle) :
    markLaw.map (ends (D, x)) = P227.endpointLaw 0 (D.2.2 : Measure ℂ) := by
  have hG : P1853.GoodRim (D.2.2 : Measure ℂ) := ⟨1, one_pos, hD⟩
  have ml : Measurable (boundaryLabel (D.2.2 : Measure ℂ) x) := P1854.label_meas hG hx
  let G : ℝ × Mark → ℂ × (ℕ → ℂ) := fun p => (boundaryLabel (D.2.2 : Measure ℂ) x p.1,
    fun j => boundaryLabel (D.2.2 : Measure ℂ) (boundaryLabel (D.2.2 : Measure ℂ) x p.1) (p.2 j))
  have mb : ∀ j, Measurable fun p : ℝ × Mark => birthDisk (birthDisk (D, x) p.1) (p.2 j) := fun j =>
    P1940.birthDisk_meas.comp ((P1940.birthDisk_meas.comp (measurable_const.prodMk measurable_fst)).prodMk ((measurable_pi_apply j).comp measurable_snd))
  have mG : Measurable G := (ml.comp measurable_fst).prodMk (measurable_pi_iff.2 fun j => (mb j).snd)
  have ms : Measurable fun m : Mark => (m 0, fun j => m (j + 1)) := (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  have e : ends (D, x) = G ∘ fun m : Mark => (m 0, fun j => m (j + 1)) := rfl
  have pool : ∀ a, markLaw.map (fun m : Mark => fun j => boundaryLabel (D.2.2 : Measure ℂ) (boundaryLabel (D.2.2 : Measure ℂ) x a) (m j)) =
      S11.densePoolLaw 0 (D.2.2 : Measure ℂ) := fun a => by
    have hy := P91.label_mem (D.2.2 : Measure ℂ) hx a
    unfold P1854.markLaw S11.densePoolLaw
    rw [Measure.infinitePi_map_pi _ fun _ => P1854.label_meas hG hy]
    exact congrArg Measure.infinitePi (funext fun _ => P1854.seed_label hG hy)
  have hp : IsProbabilityMeasure (S11.densePoolLaw 0 (D.2.2 : Measure ℂ)) := by unfold S11.densePoolLaw; infer_instance
  rw [e, ← Measure.map_map mG ms, split_law]
  ext A hA
  unfold P227.endpointLaw
  rw [Measure.map_apply mG hA, Measure.prod_apply (mG hA), Measure.prod_apply hA, ← P1854.seed_label hG hx,
    lintegral_map (measurable_measure_prodMk_left hA) ml]
  refine lintegral_congr fun a => ?_
  have mf : Measurable fun m : Mark => fun j => boundaryLabel (D.2.2 : Measure ℂ) (boundaryLabel (D.2.2 : Measure ℂ) x a) (m j) :=
    measurable_pi_iff.2 fun j => ((mb j).comp (measurable_prodMk_left (x := a))).snd
  rw [← pool a, Measure.map_apply mf (measurable_prodMk_left hA)]
  rfl

def freshLaw : Measure MarkSample := ((S05.K 2 1).prod markLaw).map marksOf

/-- **The marks are fresh.** -/
theorem marks_fresh : P1862.FreshMarks freshLaw := by
  have pK : IsProbabilityMeasure (S05.K 2 1) := K_prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff marksOf_meas.aemeasurable).2 inferInstance, Measure.dirac 1, inferInstance, P650.one_ae, ?_⟩
  refine Measure.absolutelyContinuous_of_le (le_of_eq ?_)
  have mC : Measurable S04.criticalDisk := P101.measurable_diskLaw (Or.inr rfl)
  rw [Measure.dirac_bind mC]
  have mE : Measurable fun d : DiskState => P227.endpointLaw 0 (d.2.2 : Measure ℂ) :=
    P227.measurable_endpointLaw (0 : ℂ) (measurable_subtype_coe.comp measurable_snd.snd)
  have mG : Measurable fun d : DiskState => (P227.endpointLaw 0 (d.2.2 : Measure ℂ)).map fun e => (d,e) :=
    P231.measurable_pair mE fun d => P227.endpointLaw_prob 0 _
  ext A hA
  refine Eq.trans ?_ (Measure.bind_apply hA mG.aemeasurable).symm
  unfold freshLaw
  rw [Measure.map_apply marksOf_meas hA]
  refine averaged (marksOf_meas hA) ?_
  filter_upwards [P494.disk_circle] with D hD x hx
  have me : Measurable (ends (D, x)) := (marksOf_meas.comp (measurable_prodMk_left (x := ((D, x) : S05.D)))).snd
  rw [Measure.map_apply measurable_prodMk_left hA, ← ends_law hD hx, Measure.map_apply me (measurable_prodMk_left hA)]
  rfl

/-- **The disk at a new source** is the rooted disk again. -/
theorem reroot : ((S05.K 2 1).prod unif).map (fun q => birthDisk q.1 q.2) = S05.K 2 1 := by
  have pK : IsProbabilityMeasure (S05.K 2 1) := K_prob
  ext A hA
  have hl : ∀ᵐ D ∂diskLaw 2 1, ∀ x ∈ boundaryCircle, unif {w | ((D, x), w) ∈ (fun q : S05.D × ℝ => birthDisk q.1 q.2) ⁻¹' A} =
      S11.seedLaw 0 (D.2.2 : Measure ℂ) (Prod.mk D ⁻¹' A) := by
    filter_upwards [P494.disk_circle] with D hD x hx
    have hG : P1853.GoodRim (D.2.2 : Measure ℂ) := ⟨1, one_pos, hD⟩
    rw [← P1854.seed_label hG hx, Measure.map_apply (P1854.label_meas hG hx) (measurable_prodMk_left hA)]
    rfl
  rw [Measure.map_apply P1940.birthDisk_meas hA, averaged (P1940.birthDisk_meas hA) hl]
  -- the root itself
  have hu : IsProbabilityMeasure P494.unif := ⟨by simp [P494.unif]⟩
  have hK : S05.K 2 1 = ((diskLaw 2 1).prod P494.unif).map fun p => (p.1, boundaryLabel (p.1.2.2 : Measure ℂ) (-1) p.2) := P494.root_law
  rw [hK, Measure.map_apply P494.measurable_graph hA, Measure.prod_apply (P494.measurable_graph hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [P494.disk_circle] with D hD
  have hG : P1853.GoodRim (D.2.2 : Measure ℂ) := ⟨1, one_pos, hD⟩
  have h1 : (-1 : ℂ) ∈ boundaryCircle := by simp [boundaryCircle]
  have e : unif = P494.unif := P1854.unif_open
  rw [← P1854.seed_label hG h1, Measure.map_apply (P1854.label_meas hG h1) (measurable_prodMk_left hA), e]
  rfl

/-- The source and one target. -/
theorem pair_law (j : ℕ) : markLaw.map (fun m : Mark => (m 0, m (j + 1))) = unif.prod unif := by
  have h1 : Measurable fun p : ℝ × Mark => (p.1, p.2 j) := measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have ms : Measurable fun m : Mark => (m 0, fun j => m (j + 1)) := (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  have h2 : MeasurePreserving (fun m : Mark => m j) markLaw unif := measurePreserving_eval_infinitePi (fun _ : ℕ => unif) j
  have h3 := (MeasurePreserving.id unif).prod h2
  exact (h3.comp ⟨ms, split_law⟩).map_eq

/-- **Source and one target**: a rooted disk with a uniform number. -/
theorem ray_law (j : ℕ) : MeasurePreserving (fun p : S05.D × Mark => (birthDisk p.1 (p.2 0), p.2 (j + 1))) ((S05.K 2 1).prod markLaw)
    ((S05.K 2 1).prod unif) := by
  have pK : IsProbabilityMeasure (S05.K 2 1) := K_prob
  have p1 : MeasurePreserving (fun m : Mark => (m 0, m (j + 1))) markLaw (unif.prod unif) :=
    ⟨(measurable_pi_apply 0).prodMk (measurable_pi_apply _), pair_law j⟩
  have p2 := (MeasurePreserving.id (S05.K 2 1)).prod p1
  have p3 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : S05.D × (ℝ × ℝ) → _) _ _ := (measurePreserving_prodAssoc (S05.K 2 1) unif unif).symm
  have p4 : MeasurePreserving (fun q : S05.D × ℝ => birthDisk q.1 q.2) ((S05.K 2 1).prod unif) (S05.K 2 1) := ⟨P1940.birthDisk_meas, reroot⟩
  exact (p4.prod (MeasurePreserving.id unif)).comp (p3.comp p2)

end CriticalFK.P1976
