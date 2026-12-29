import CriticalFK.P1704Equal
import CriticalFK.P1704Skorokhod
import CriticalFK.P1255
import CriticalFK.P192Standard
import CriticalFK.P266Measure
import CriticalFK.P505Readout

/-! P1704: new marks of a finite map, given by three points of the sphere in the chart of the old marks. Measurability, and the
law of the finite map stays `pairLaw` when its marks are drawn again. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704
open I01

section chart
variable {n : ℕ+} (M : ST1.PlanarMap n)

theorem chart_exists (m : ST1.MarkTriple M.val) : ∃ g : ST1.FlagSphere M.val ≃ₜ ST1.Sphere,
    (g : _ → ST1.Sphere) = ST4.uniformization M m := (P418.uniformization_spec M m).1.1

/-- The uniformization with the marks m. -/
def chart (m : ST1.MarkTriple M.val) : ST1.FlagSphere M.val ≃ₜ ST1.Sphere := (chart_exists M m).choose

theorem chart_eq (m : ST1.MarkTriple M.val) (p) : chart M m p = ST4.uniformization M m p :=
  congrFun (chart_exists M m).choose_spec p

theorem chart_measurable : Measurable fun q : ST1.MarkTriple M.val × ST1.FlagSphere M.val => chart M q.1 q.2 := by
  simp only [chart_eq]; exact P266.uniformizationMeasurable n M

instance flag_standard (σ : ST1.Rotation n) : StandardBorelSpace (ST1.FlagSphere σ) := by
  have := P70.flagSphere_t2 σ
  have : TopologicalSpace.MetrizableSpace (ST1.FlagSphere σ) := inferInstance
  let _ := TopologicalSpace.metrizableSpaceMetric (ST1.FlagSphere σ)
  have : PolishSpace (ST1.FlagSphere σ) := inferInstance
  infer_instance

theorem chart_symm_measurable : Measurable fun q : ST1.MarkTriple M.val × ST1.Sphere => (chart M q.1).symm q.2 := by
  let F : ST1.MarkTriple M.val × ST1.FlagSphere M.val → ST1.MarkTriple M.val × ST1.Sphere := fun q => (q.1,chart M q.1 q.2)
  have hF : MeasurableEmbedding F := (measurable_fst.prodMk (chart_measurable M)).measurableEmbedding fun a b h => by
    obtain ⟨a1,a2⟩ := a
    obtain ⟨b1,b2⟩ := b
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    dsimp only at h1 h2
    subst h1
    exact Prod.ext rfl ((chart M a1).injective h2)
  intro B hB
  have e : (fun q : ST1.MarkTriple M.val × ST1.Sphere => (chart M q.1).symm q.2) ⁻¹' B = F '' (Prod.snd ⁻¹' B) := by
    ext ⟨m,x⟩
    constructor
    · intro h; exact ⟨(m,(chart M m).symm x),h,Prod.ext rfl ((chart M m).apply_symm_apply x)⟩
    · rintro ⟨⟨m',p⟩,h,h'⟩
      obtain ⟨h1,h2⟩ := Prod.mk.inj h'
      dsimp only at h1 h2
      subst h1 h2
      change (chart M m').symm (chart M m' p) ∈ B
      rw [Homeomorph.symm_apply_apply]; exact h
  rw [e]
  exact hF.measurableSet_image' (measurable_snd hB)

/-- New marks at the points w of the sphere. -/
def newAt (m : ST1.MarkTriple M.val) (w : Fin 3 → ST1.Sphere) : ST1.MarkTriple M.val :=
  if h : Function.Injective w then ⟨fun i => (chart M m).symm (w i),(chart M m).symm.injective.comp h⟩ else m

theorem injective_measurable : MeasurableSet {w : Fin 3 → ST1.Sphere | Function.Injective w} := P49.measurableSet_distinct

theorem pick_measurable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] {D : (Fin 3 → X) → Prop} [DecidablePred D]
    (hD : MeasurableSet {w | D w}) {s : A → X → Y} (hs : Measurable fun q : A × X => s q.1 q.2) {o : A → Fin 3 → Y} (ho : Measurable o) :
    Measurable fun q : A × (Fin 3 → X) => if D q.2 then (fun i => s q.1 (q.2 i)) else o q.1 :=
  Measurable.ite (measurable_snd hD) (measurable_pi_iff.2 fun i =>
    hs.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))) (ho.comp measurable_fst)

theorem newAt_measurable : Measurable fun q : ST1.MarkTriple M.val × (Fin 3 → ST1.Sphere) => newAt M q.1 q.2 := by
  have e : (fun q : ST1.MarkTriple M.val × (Fin 3 → ST1.Sphere) => (newAt M q.1 q.2).val) =
      fun q => if Function.Injective q.2 then (fun i => (chart M q.1).symm (q.2 i)) else q.1.val := by
    funext q
    unfold newAt
    split_ifs <;> rfl
  have h1 : Measurable fun q : ST1.MarkTriple M.val × (Fin 3 → ST1.Sphere) => (newAt M q.1 q.2).val := by
    rw [e]
    exact pick_measurable (s := fun m x => (chart M m).symm x) injective_measurable (chart_symm_measurable M) measurable_subtype_coe
  exact h1.subtype_mk (h := fun q => (newAt M q.1 q.2).property)

end chart

/-- A function of a finite map and a parameter is Borel if it is for every map and flag. -/
theorem measurable_class {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f : PalmSample × A → B}
    (h : ∀ (k : ℕ) (c : ST1.F (ST4.size k)) (d : ST1.Flag (ST4.size k)),
      Measurable fun q : (ST1.MarkTriple (ST1.representative c).1.val × Seeds) × A => f (⟨k,((⟨c,q.1.1⟩,q.1.2),d)⟩,q.2)) :
    Measurable f := by
  refine P1255.measurable_sigma_prod fun k => ?_
  have h1 : Measurable fun q : ST1.Sample (ST4.size k) × (ST1.Flag (ST4.size k) × (Seeds × A)) =>
      f (⟨k,((q.1,q.2.2.1),q.2.1)⟩,q.2.2.2) := by
    refine P1255.measurable_sigma_prod fun c => ?_
    have h2 : Measurable fun q : ST1.Flag (ST4.size k) × ((ST1.MarkTriple (ST1.representative c).1.val × Seeds) × A) =>
        f (⟨k,((⟨c,q.2.1.1⟩,q.2.1.2),q.1)⟩,q.2.2) := measurable_from_prod_countable_right fun d => h k c d
    exact h2.comp (measurable_snd.fst.prodMk ((measurable_fst.prodMk measurable_snd.snd.fst).prodMk measurable_snd.snd.snd))
  exact h1.comp (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_fst.fst.snd.prodMk measurable_snd)))

abbrev mapOf (z : PalmSample) : ST1.PlanarMap (ST4.size z.1) := (ST1.representative z.2.1.1.1).1
def chartOf (z : PalmSample) : ST1.FlagSphere (mapOf z).val ≃ₜ ST1.Sphere := chart (mapOf z) z.2.1.1.2
def newMarks (z : PalmSample) (w : Fin 3 → ST1.Sphere) : Marks z := newAt (mapOf z) z.2.1.1.2 w
def redraw (z : PalmSample) (w : Fin 3 → ST1.Sphere) : PalmSample := remark z (newMarks z w)

theorem newMarks_val (z : PalmSample) {w : Fin 3 → ST1.Sphere} (h : Function.Injective w) (i : Fin 3) :
    (newMarks z w).val i = (chartOf z).symm (w i) := by
  unfold newMarks newAt
  rw [dite_eq_left h]; rfl

theorem embed_measurable (k : ℕ) (c : ST1.F (ST4.size k)) (d : ST1.Flag (ST4.size k)) :
    Measurable fun q : ST1.MarkTriple (ST1.representative c).1.val × Seeds => (⟨k,((⟨c,q.1⟩,q.2),d)⟩ : PalmSample) :=
  (P191.measurable_sigma_in k).comp ((((P191.measurable_sigma_in c).comp measurable_fst).prodMk measurable_snd).prodMk measurable_const)

section
attribute [local irreducible] chart newAt

theorem redraw_measurable : Measurable fun q : PalmSample × (Fin 3 → ST1.Sphere) => redraw q.1 q.2 :=
  measurable_class fun k c d => (embed_measurable k c d).comp
    (((newAt_measurable (ST1.representative c).1).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)

/-- The new chart after the old one. -/
def change (q : PalmSample × ((Fin 3 → ST1.Sphere) × ST1.Sphere)) : ST1.Sphere :=
  chart (mapOf q.1) (newMarks q.1 q.2.1) ((chartOf q.1).symm q.2.2)

theorem change_at {n : ℕ+} (M : ST1.PlanarMap n) {A : Type*} [MeasurableSpace A] {m : A → ST1.MarkTriple M.val}
    {w : A → Fin 3 → ST1.Sphere} {x : A → ST1.Sphere} (hm : Measurable m) (hw : Measurable w) (hx : Measurable x) :
    Measurable fun a => chart M (newAt M (m a) (w a)) ((chart M (m a)).symm (x a)) := by
  have h1 : Measurable fun a => newAt M (m a) (w a) := (newAt_measurable M).comp (hm.prodMk hw)
  have h2 : Measurable fun a => (chart M (m a)).symm (x a) := (chart_symm_measurable M).comp (hm.prodMk hx)
  exact (chart_measurable M).comp (h1.prodMk h2)

theorem change_measurable : Measurable change := by
  refine measurable_class fun k c d => ?_
  exact change_at (ST1.representative c).1 (A := (ST1.MarkTriple (ST1.representative c).1.val × Seeds) ×
    ((Fin 3 → ST1.Sphere) × ST1.Sphere)) (m := fun q => q.1.1) (w := fun q => q.2.1) (x := fun q => q.2.2)
    measurable_fst.fst measurable_snd.fst measurable_snd.snd

/-- The area of the finite map z, moved by g after the chart. -/
def movedArea (q : PalmSample × C(ST1.Sphere,ST1.Sphere)) : Measure ST1.Sphere :=
  (ST1.area (mapOf q.1).val).map fun p => q.2 (chartOf q.1 p)

theorem movedArea_measurable : Measurable movedArea := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  refine measurable_class fun k c d => ?_
  have hev : Measurable fun q : C(ST1.Sphere,ST1.Sphere) × ST1.Sphere => q.1 q.2 :=
    (continuous_eval : Continuous fun q : C(ST1.Sphere,ST1.Sphere) × ST1.Sphere => q.1 q.2).measurable
  have hj : Measurable fun v : ((ST1.MarkTriple (ST1.representative c).1.val × Seeds) × C(ST1.Sphere,ST1.Sphere)) ×
      ST1.FlagSphere (ST1.representative c).1.val => v.1.2 (chart (ST1.representative c).1 v.1.1.1 v.2) :=
    hev.comp (measurable_fst.snd.prodMk ((chart_measurable _).comp (measurable_fst.fst.fst.prodMk measurable_snd)))
  have h := measurable_measure_prodMk_left (ν := ST1.area (ST1.representative c).1.val) (hj hB)
  have e : (fun q : (ST1.MarkTriple (ST1.representative c).1.val × Seeds) × C(ST1.Sphere,ST1.Sphere) =>
      movedArea (⟨k,((⟨c,q.1.1⟩,q.1.2),d)⟩,q.2) B) = _ := funext fun q => Measure.map_apply (hj.comp measurable_prodMk_left) hB
  exact (congrArg Measurable e).mpr h

end

end CriticalFK.P1704
#print axioms CriticalFK.P1704.movedArea_measurable
