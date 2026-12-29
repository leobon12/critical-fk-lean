import CriticalFK.P599Kernel
import CriticalFK.P1599Defs

/-! P1637: kernels. E was drawn from y; it is drawn again from its law given the reading t(y) alone. The new E comes with a second
sample y' which has the same reading and from which it was drawn. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637

section general
variable {Y X E S : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace S]
  [StandardBorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace E] [Nonempty (Y × E)]
  (μ : Measure Y) [IsProbabilityMeasure μ] (L : Kernel Y E) [IsMarkovKernel L] {t : Y → X} (ht : Measurable t)

/-- The law of the pair (y',E) given the reading of y'. -/
def redrawn (t : Y → X) : Kernel X (Y × E) := condDistrib id (fun w : Y × E => t w.1) (μ ⊗ₘ L)

instance : IsMarkovKernel (redrawn μ L t) := by unfold redrawn; infer_instance

def twin : Measure (Y × (Y × E)) := μ ⊗ₘ (redrawn μ L t).comap t ht

instance : IsProbabilityMeasure (twin μ L ht) := by unfold twin; infer_instance

include ht

omit [StandardBorelSpace X] in
theorem twin_read : (twin μ L ht).map (fun s => (t s.1,s.2)) = (μ ⊗ₘ L).map fun w => (t w.1,w) := by
  unfold twin
  rw [P599.map_compProd_pull μ _ (redrawn μ L t) ht.aemeasurable (ae_of_all _ fun _ => rfl)]
  have h1 := compProd_map_condDistrib (μ := μ ⊗ₘ L) (X := fun w : Y × E => t w.1) (Y := id)
    (ht.comp measurable_fst).aemeasurable measurable_id.aemeasurable
  have h2 : (μ ⊗ₘ L).map (fun w : Y × E => t w.1) = μ.map t := by
    have : (μ ⊗ₘ L).map Prod.fst = μ := Measure.fst_compProd μ L
    conv_rhs => rw [← this]
    exact (Measure.map_map ht measurable_fst).symm
  rw [h2] at h1
  exact h1

omit [StandardBorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace E] [Nonempty (Y × E)] in
theorem read_measurable : Measurable fun s : Y × (Y × E) => (t s.1,s.2) :=
  (ht.comp measurable_fst).prodMk measurable_snd

theorem twin_snd : (twin μ L ht).map Prod.snd = μ ⊗ₘ L := by
  have mw : Measurable fun w : Y × E => (t w.1,w) := (ht.comp measurable_fst).prodMk measurable_id
  have h := congrArg (Measure.map Prod.snd) (twin_read μ L ht)
  rw [Measure.map_map measurable_snd (read_measurable ht),
    Measure.map_map measurable_snd mw] at h
  exact h.trans Measure.map_id

theorem twin_fst : (twin μ L ht).map Prod.fst = μ := Measure.fst_compProd _ _

theorem twin_same : ∀ᵐ s ∂twin μ L ht, t s.1 = t s.2.1 := by
  have hm : MeasurableSet {v : X × (Y × E) | v.1 = t v.2.1} :=
    measurableSet_eq_fun measurable_fst (ht.comp measurable_snd.fst)
  have h : ∀ᵐ v ∂(twin μ L ht).map (fun s => (t s.1,s.2)), v.1 = t v.2.1 := by
    rw [twin_read]
    exact (ae_map_iff ((ht.comp measurable_fst).prodMk measurable_id).aemeasurable hm).2 (ae_of_all _ fun _ => rfl)
  exact ae_of_ae_map (read_measurable ht).aemeasurable h

/-- The law of E given the reading. -/
def fresh (t : Y → X) : Kernel X E := (redrawn μ L t).map Prod.snd

instance : IsMarkovKernel (fresh μ L t) := by unfold fresh; exact Kernel.IsMarkovKernel.map _ measurable_snd

theorem twin_draw : (twin μ L ht).map (fun s => (s.1,s.2.2)) = μ ⊗ₘ (fresh μ L t).comap t ht := by
  have h : (fresh μ L t).comap t ht = ((redrawn μ L t).comap t ht).map Prod.snd := by
    ext1 y
    unfold fresh
    rw [Kernel.comap_apply, Kernel.map_apply _ measurable_snd, Kernel.map_apply _ measurable_snd, Kernel.comap_apply]
  rw [h, Measure.compProd_map measurable_snd]; rfl

/-- **Neutrality**: given a reading n of y which contains t(y), the new E is drawn from t(y). -/
theorem twin_neutral {n : Y → X × S} (hn : Measurable n) (h : ∀ y, (n y).1 = t y) :
    (twin μ L ht).map (fun s => (n s.1,s.2.2)) = μ.map n ⊗ₘ (fresh μ L t).comap Prod.fst measurable_fst := by
  have h1 := P599.map_compProd_pull μ ((fresh μ L t).comap t ht) ((fresh μ L t).comap Prod.fst measurable_fst) hn.aemeasurable
    (ae_of_all _ fun y => by rw [Kernel.comap_apply, Kernel.comap_apply, h])
  have m1 : Measurable fun s : Y × E => (n s.1,s.2) := (hn.comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun s : Y × (Y × E) => (s.1,s.2.2) := measurable_fst.prodMk measurable_snd.snd
  rw [← h1, ← twin_draw, Measure.map_map m1 m2]
  rfl

theorem fresh_read : (μ.map t) ⊗ₘ fresh μ L t = (μ ⊗ₘ L).map fun w => (t w.1,w.2) := by
  have h1 := P599.map_compProd_pull μ ((fresh μ L t).comap t ht) (fresh μ L t) ht.aemeasurable (ae_of_all _ fun _ => rfl)
  have m1 : Measurable fun s : Y × E => (t s.1,s.2) := (ht.comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun s : Y × (Y × E) => (s.1,s.2.2) := measurable_fst.prodMk measurable_snd.snd
  have m3 : Measurable fun v : X × (Y × E) => (v.1,v.2.2) := measurable_fst.prodMk measurable_snd.snd
  have mw : Measurable fun w : Y × E => (t w.1,w) := (ht.comp measurable_fst).prodMk measurable_id
  rw [← h1, ← twin_draw, Measure.map_map m1 m2]
  have h2 := congrArg (Measure.map fun v : X × (Y × E) => (v.1,v.2.2)) (twin_read μ L ht)
  rw [Measure.map_map m3 (read_measurable ht), Measure.map_map m3 mw] at h2
  exact h2

/-- Two functions of E with the same mean under almost every law L y have the same mean under almost every law of E given
the reading. -/
theorem fresh_mean {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ y ∂μ, ∫⁻ e, f e ∂L y = ∫⁻ e, g e ∂L y) :
    ∀ᵐ y ∂μ, ∫⁻ e, f e ∂fresh μ L t (t y) = ∫⁻ e, g e ∂fresh μ L t (t y) := by
  have hp : IsProbabilityMeasure (μ.map t) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 inferInstance
  refine ae_of_ae_map ht.aemeasurable (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hf.lintegral_kernel)
    (hg.lintegral_kernel) fun D hD _ => ?_)
  have key : ∀ {k : E → ℝ≥0∞}, Measurable k → ∫⁻ x in D, ∫⁻ e, k e ∂fresh μ L t x ∂μ.map t =
      ∫⁻ y in t ⁻¹' D, ∫⁻ e, k e ∂L y ∂μ := fun {k} hk => by
    have h1 : Measurable fun v : X × E => D.indicator (fun _ => (1 : ℝ≥0∞)) v.1 * k v.2 :=
      ((measurable_const.indicator hD).comp measurable_fst).mul (hk.comp measurable_snd)
    have h2 := congrArg (fun ν => ∫⁻ v, D.indicator (fun _ => (1 : ℝ≥0∞)) v.1 * k v.2 ∂ν) (fresh_read μ L ht)
    have m1 : Measurable fun s : Y × E => (t s.1,s.2) := (ht.comp measurable_fst).prodMk measurable_snd
    rw [Measure.lintegral_compProd h1, lintegral_map h1 m1] at h2
    replace h2 := h2.trans (Measure.lintegral_compProd (h1.comp m1))
    rw [← lintegral_indicator hD, ← lintegral_indicator (ht hD)]
    refine Eq.trans (lintegral_congr fun x => ?_) (h2.trans (lintegral_congr fun y => ?_))
    · by_cases hx : x ∈ D <;> simp [hx]
    · by_cases hx : t y ∈ D <;> simp [Function.comp_apply, hx]
  rw [key hf, key hg]
  exact setLIntegral_congr_fun_ae (ht hD) (h.mono fun y hy _ => hy)

end general

end CriticalFK.P1637
#print axioms CriticalFK.P1637.twin_neutral
#print axioms CriticalFK.P1637.fresh_mean
