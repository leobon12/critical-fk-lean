import CriticalFK.P56Events
import CriticalFK.S32Geometry
import CriticalFK.S32StatementsCircles

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P56.Boundary
open S32

theorem measurable_line {U : Window} (t : ℝ) :
    Measurable (fun p : Fld U × ℝ => circle p.1 p.2 t) := by
  have hf : Measurable (fun p : Fld U × ℝ => (p.1, (p.2 : ℂ), t)) :=
    measurable_fst.prodMk ((Complex.continuous_ofReal.measurable.comp measurable_snd).prodMk measurable_const)
  simpa only [Function.comp_def, S32.circle] using (P56.measurable_circle U).comp hf

theorem line_continuous {z r t₀ : ℝ} {K : Set ℝ} (hA : Admissible z r K t₀) :
    ∀ᵐ h ∂S01.diskLaw z r, ContinuousOn (fun p : ℝ × ℝ => circle h p.1 p.2) (K ×ˢ Ici t₀) := by
  filter_upwards [(P56.A3_Regularity_of z r hA.1).2 _ t₀ (admissible_real_image hA)] with h hh
  have hf : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ),p.2)) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd
  have hcomp := hh.comp hf.continuousOn
    (show MapsTo (fun p : ℝ × ℝ => ((p.1 : ℂ),p.2)) (K ×ˢ Ici t₀)
      ((Complex.ofReal '' K) ×ˢ Ici t₀) from fun p hp => ⟨mem_image_of_mem _ hp.1,hp.2⟩)
  simpa only [Function.comp_def, S32.circle] using hcomp

theorem null_circle_events {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {t₀ n T b : ℝ} (hn : t₀ ≤ n) {H : Ω → ℝ → ℝ}
    (hm : ∀ t ≥ t₀, Measurable (fun ω => H ω t))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (H ω) (Ici t₀)) :
    NullMeasurableSet {ω | ∀ s ∈ Icc n T, barrier s ≤ b + criticalExponent*s-H ω s} P ∧
    NullMeasurableSet {ω | ∀ s ∈ Icc t₀ T, 0 < b + criticalExponent*s-H ω s} P := by
  constructor
  · have he : {ω | ∀ s ∈ Icc n T, barrier s ≤ b + criticalExponent*s-H ω s} =
        {ω | ∀ s ∈ Icc n T, 0 ≤ b + criticalExponent*s-H ω s-barrier s} := by
      ext ω; simp only [mem_ofPred_eq, sub_nonneg]
    rw [he]
    apply null_forall_nonneg
    · intro s hs; exact (measurable_const.sub (hm s (hn.trans hs.1))).sub measurable_const
    · filter_upwards [hc] with ω hω
      exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.sub
        (hω.mono (fun s hs => hn.trans hs.1))).sub continuous_barrier.continuousOn
  · apply null_forall_pos isCompact_Icc
    · intro s hs; exact measurable_const.sub (hm s hs.1)
    · filter_upwards [hc] with ω hω
      exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.sub
        (hω.mono (fun _ hs => hs.1))

theorem null_ceiling {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ : ℝ}
    (hA : Admissible z r K t₀) (b : ℝ) :
    NullMeasurableSet (ceiling (U := S01.diskWindow z r) K t₀ b) (S01.diskLaw z r) := by
  have he : ceiling (U := S01.diskWindow z r) K t₀ b =
      ⋂ n : ℕ, {h | ∀ p ∈ K ×ˢ Icc t₀ (n : ℝ), 0 < criticalExponent*p.2+b-circle h p.1 p.2} := by
    ext h
    simp only [ceiling, mem_ofPred_eq, mem_iInter, mem_prod, sub_pos]
    constructor
    · intro hh n p hp; exact hh p.1 hp.1 p.2 hp.2.1
    · intro hh x hx s hs
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact hh n (x,s) ⟨hx,hs,hn⟩
  rw [he]
  apply NullMeasurableSet.iInter
  intro n
  apply null_forall_pos (hA.2.1.prod isCompact_Icc)
  · intro p _; exact measurable_const.sub (measurable_circle_eval _ _)
  · filter_upwards [line_continuous hA] with h hh
    exact ((continuous_const.mul continuous_snd).add continuous_const).continuousOn.sub
      (hh.mono (prod_mono Subset.rfl Icc_subset_Ici_self))

theorem circle_events_point {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ n T b : ℝ}
    (hA : Admissible z r K t₀) (hn : t₀ ≤ n) {x : ℝ} (hx : x ∈ K) :
    NullMeasurableSet {h : Fld (S01.diskWindow z r) | goodEvent b n T h x} (S01.diskLaw z r) ∧
    NullMeasurableSet {h : Fld (S01.diskWindow z r) | aliveEvent b t₀ T h x} (S01.diskLaw z r) := by
  have hc : ∀ᵐ h ∂S01.diskLaw z r, ContinuousOn (fun s => circle h x s) (Ici t₀) := by
    filter_upwards [line_continuous hA] with h hh
    have hf : Continuous (fun s : ℝ => (x,s)) := continuous_const.prodMk continuous_id
    have hcomp := hh.comp hf.continuousOn
      (show MapsTo (fun s : ℝ => (x,s)) (Ici t₀) (K ×ˢ Ici t₀) from fun s hs => ⟨hx,hs⟩)
    simpa only [Function.comp_def] using hcomp
  exact null_circle_events (H := fun h s => circle h x s) hn
    (fun _ _ => measurable_circle_eval _ _) hc

theorem circle_events_product {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ n T b : ℝ}
    (hA : Admissible z r K t₀) (hn : t₀ ≤ n) :
    NullMeasurableSet {p : Fld (S01.diskWindow z r) × ℝ | goodEvent b n T p.1 p.2}
      ((S01.diskLaw z r).prod (volume.restrict K)) ∧
    NullMeasurableSet {p : Fld (S01.diskWindow z r) × ℝ | aliveEvent b t₀ T p.1 p.2}
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  letI := (A1_ExactCovariance_of z r _ t₀ (admissible_real_image hA)).1.isProbabilityMeasure
  have hm (t : ℝ) := measurable_line (U := S01.diskWindow z r) t
  have hc : ∀ᵐ p ∂(S01.diskLaw z r).prod (volume.restrict K),
      ContinuousOn (fun s => circle p.1 p.2 s) (Ici t₀) := by
    have hc := (Measure.quasiMeasurePreserving_fst (ν := volume.restrict K)).ae
      (line_continuous hA)
    have hx := (Measure.quasiMeasurePreserving_snd (μ := S01.diskLaw z r)
      (ν := volume.restrict K)).ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) hA.2.1.measurableSet)
    filter_upwards [hc, hx] with p hp hpK
    have hf : Continuous (fun s : ℝ => (p.2,s)) := continuous_const.prodMk continuous_id
    have hcomp := hp.comp hf.continuousOn
      (show MapsTo (fun s : ℝ => (p.2,s)) (Ici t₀) (K ×ˢ Ici t₀) from fun s hs => ⟨hpK,hs⟩)
    simpa only [Function.comp_def] using hcomp
  exact null_circle_events (P := (S01.diskLaw z r).prod (volume.restrict K))
    (H := fun p s => circle p.1 p.2 s) (b := b) (T := T) hn (fun t _ => hm t) hc

end CriticalFK.P56.Boundary
