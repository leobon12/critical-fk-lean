import CriticalFK.P46ChartReads
import CriticalFK.P49NormalizationTopology

/-! Jointly measurable planar chart readers, continuous away from their poles. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open ST2 S01

def planeMap (f : Sphere ≃ₜ Sphere) (z : ℂ) : ℂ := P48.finiteCoordinate (f (pt z))

theorem planeMap_pt (f : Sphere ≃ₜ Sphere) {z : ℂ} (hz : f (pt z) ≠ pole) :
    pt (planeMap f z) = f (pt z) :=
  P48.chartPoint_coordinate false hz

theorem planeMap_conf (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    {U V : Window} (hm : MapsTo (f ∘ pt) (points U) (pt '' points V)) :
    MoT.Conf (planeMap f) U V := by
  obtain ⟨a, b, c, d, hdet, he⟩ := hf
  have hv (z : ℂ) (hz : z ∈ points U) :
      c * z + d ≠ 0 ∧ P10.mobiusLocal a b c d z = planeMap f z := by
    obtain ⟨w, hw, hew⟩ := hm hz
    change pt w = f (pt z) at hew
    have hfrac : P10.frac a b c d (pt z) = pt w := (he _).symm.trans hew.symm
    have H := P10.frac_finite hfrac
    refine ⟨H.1, ?_⟩
    rw [H.2, planeMap, ← hew]
    rfl
  have hU : U ≤ P10.mobiusWindow c d := fun z hz => (hv z hz).1
  have hC := P10.mobiusLocal_conf a b c d hdet
  refine ⟨(hC.diff.mono hU).congr (fun z hz => (hv z hz).2.symm), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hC.inj (hU hx) (hU hy) ((hv x hx).2.trans (hxy.trans (hv y hy).2.symm))
  · intro z hz
    obtain ⟨w, hw, hew⟩ := hm hz
    change pt w = f (pt z) at hew
    have he' : planeMap f z = w := by rw [planeMap, ← hew]; rfl
    exact he' ▸ hw

theorem planeMap_continuousAt (f : Sphere ≃ₜ Sphere) {z : ℂ}
    (hz : f (pt z) ≠ pole) : ContinuousAt (planeMap f) z := by
  have hp : Continuous (fun w : ℂ => f (pt w)) := f.continuous.comp OnePoint.continuous_coe
  change ContinuousAt (fun w : ℂ => P48.finiteCoordinate (f (pt w))) z
  exact ContinuousAt.comp (f := fun w : ℂ => f (pt w))
    (P48.chartCoordinate_continuousAt false hz) hp.continuousAt

def finiteChart {k : ℕ} (t : Fin 3 → Fin k) (p : Fin k → ℂ) : Sphere ≃ₜ Sphere :=
  normalizingMap (fun i => pt (p (t i)))

def finiteTransition {k : ℕ} (a b : Fin 3 → Fin k) (p : Fin k → ℂ) :
    Sphere ≃ₜ Sphere := (finiteChart b p).trans (finiteChart a p).symm

theorem isMobius_symm (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) : IsMobius f.symm := by
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  refine ⟨d, -b, -c, a, by convert hd using 1 <;> ring, ?_⟩
  intro z
  apply f.injective
  rw [Homeomorph.apply_symm_apply, he,
    fractional_comp _ _ _ _ _ _ _ _ (by convert hd using 1 <;> ring)]
  have h1 : a * d + b * -c = a * d - b * c := by ring
  have h2 : a * -b + b * a = 0 := by ring
  have h3 : c * d + d * -c = 0 := by ring
  have h4 : c * -b + d * a = a * d - b * c := by ring
  rw [h1, h2, h3, h4]
  induction z using OnePoint.rec with
  | infty => simp [fractional, pole]
  | coe z => simp [fractional, pt, hd]

theorem finiteTransition_mobius {k : ℕ} (a b : Fin 3 → Fin k) (p : Fin k → ℂ) :
    IsMobius (finiteTransition a b p) :=
  isMobius_trans _ _ (isMobius_symm _ (normalizingMap_mobius _))
    (normalizingMap_mobius _)

theorem measurable_finiteChart {k : ℕ} (t : Fin 3 → Fin k) :
    Measurable (fun pz : (Fin k → ℂ) × Sphere => finiteChart t pz.1 pz.2) :=
  P48.measurable_normalizingMap.comp
    ((Measurable.of_eval fun i => P49.measurable_pt.comp
      ((measurable_pi_apply (t i)).comp measurable_fst)).prodMk measurable_snd)

theorem measurable_finiteTransition {k : ℕ} (a b : Fin 3 → Fin k) :
    Measurable (fun pz : (Fin k → ℂ) × Sphere => finiteTransition a b pz.1 pz.2) := by
  exact P49.measurable_normalizingMap_inverse.comp
    ((Measurable.of_eval fun i => P49.measurable_pt.comp
      ((measurable_pi_apply (a i)).comp measurable_fst)).prodMk (measurable_finiteChart b))

theorem measurable_planeChart {k : ℕ} (t : Fin 3 → Fin k) (z : ℂ) :
    Measurable (fun p : Fin k → ℂ => planeMap (finiteChart t p) z) :=
  P48.measurable_finiteCoordinate.comp
    ((measurable_finiteChart t).comp (measurable_id.prodMk measurable_const))

theorem measurable_planeTransition {k : ℕ} (a b : Fin 3 → Fin k) (z : ℂ) :
    Measurable (fun p : Fin k → ℂ => planeMap (finiteTransition a b p) z) :=
  P48.measurable_finiteCoordinate.comp
    ((measurable_finiteTransition a b).comp (measurable_id.prodMk measurable_const))

theorem planeTransition_relation {k : ℕ} (a b : Fin 3 → Fin k) (p : Fin k → ℂ)
    {z : ℂ} (hz : finiteTransition a b p (pt z) ≠ pole) :
    planeMap (finiteChart a p) (planeMap (finiteTransition a b p) z) =
      planeMap (finiteChart b p) z := by
  unfold planeMap
  rw [show pt (P48.finiteCoordinate (finiteTransition a b p (pt z))) =
    finiteTransition a b p (pt z) from planeMap_pt _ hz]
  rw [finiteTransition, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

abbrev DistinctPoints (k : ℕ) := {p : Fin k → ℂ // Function.Injective p}

theorem continuous_finiteChart {k : ℕ} (t : Fin 3 → Fin k) (ht : Function.Injective t) :
    Continuous (fun pz : DistinctPoints k × Sphere => finiteChart t pz.1.val pz.2) := by
  let T : DistinctPoints k → P49.DistinctTriple :=
    fun p => ⟨fun i => pt (p.val (t i)), OnePoint.coe_injective.comp (p.prop.comp ht)⟩
  have hv : Continuous (fun p : DistinctPoints k => fun i : Fin 3 => pt (p.val (t i))) :=
    continuous_pi fun i => OnePoint.continuous_coe.comp
      ((continuous_apply (t i)).comp continuous_subtype_val)
  have hT : Continuous T := hv.subtype_mk _
  exact P49.continuous_normalizingMap_eval.comp
    ((hT.comp continuous_fst).prodMk continuous_snd)

theorem continuous_finiteTransition {k : ℕ} (a b : Fin 3 → Fin k)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Continuous (fun pz : DistinctPoints k × Sphere => finiteTransition a b pz.1.val pz.2) := by
  let T : DistinctPoints k → P49.DistinctTriple :=
    fun p => ⟨fun i => pt (p.val (a i)), OnePoint.coe_injective.comp (p.prop.comp ha)⟩
  have hv : Continuous (fun p : DistinctPoints k => fun i : Fin 3 => pt (p.val (a i))) :=
    continuous_pi fun i => OnePoint.continuous_coe.comp
      ((continuous_apply (a i)).comp continuous_subtype_val)
  have hT : Continuous T := hv.subtype_mk _
  exact P49.continuous_normalizingMap_inverse_eval.comp
    ((hT.comp continuous_fst).prodMk (continuous_finiteChart b hb))

end CriticalFK.P46
