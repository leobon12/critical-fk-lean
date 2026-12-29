import CriticalFK.P659Seeds

/-! Completing a partial transport of physical seed keys, and its joint law. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P659
open I01

/-- Unused coordinates are assigned distinct entries in the auxiliary channel. -/
def completeKeys {A : Type*} [Encodable A] (g : A → Option SeedKey) (a : A) : SeedKey :=
  (g a).getD (5,[Encodable.encode a],0)

theorem completeKeys_some {A : Type*} [Encodable A] {g : A → Option SeedKey}
    {a : A} {v : SeedKey} (h : g a = some v) : completeKeys g a = v := by
  simp [completeKeys,h]

theorem completeKeys_injective {A : Type*} [Encodable A] {g : A → Option SeedKey}
    (hinj : ∀ a b v, g a = some v → g b = some v → a = b)
    (hchan : ∀ a v, g a = some v → v.1 ≠ 5) : Function.Injective (completeKeys g) := by
  intro a b hab
  cases ha : g a with
  | none =>
    cases hb : g b with
    | none =>
      simp only [completeKeys,ha,hb,Option.getD_none,Prod.mk.injEq,
        List.cons.injEq,and_true,true_and] at hab
      exact Encodable.encode_injective hab
    | some v =>
      have he := congrArg Prod.fst hab
      simp only [completeKeys,ha,hb,Option.getD_none,Option.getD_some] at he
      exact False.elim (hchan b v hb he.symm)
  | some v =>
    cases hb : g b with
    | none =>
      have he := congrArg Prod.fst hab
      simp only [completeKeys,ha,hb,Option.getD_none,Option.getD_some] at he
      exact False.elim (hchan a v ha he)
    | some w =>
      simp only [completeKeys,ha,hb,Option.getD_some] at hab
      subst w
      exact hinj a b v ha hb

abbrev ThreeKeys := Option Bool × SeedKey

def groupSeeds (f : ThreeKeys → SeedKey) (u : Seeds) : Option Bool → Seeds :=
  fun side key => u (f (side,key))

theorem groupSeeds_measurable (f : ThreeKeys → SeedKey) : Measurable (groupSeeds f) :=
  measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun k => measurable_pi_apply _

theorem groupSeeds_law {f : ThreeKeys → SeedKey} (hf : Function.Injective f) :
    seedsLaw.map (groupSeeds f) = Measure.pi (fun _ : Option Bool => seedsLaw) := by
  have : IsProbabilityMeasure seedLaw := seed_probability
  calc
    _ = (seedsLaw.map (fun u => u ∘ f)).map
        (MeasurableEquiv.curry (Option Bool) SeedKey ℝ) := by
      rw [Measure.map_map (MeasurableEquiv.curry _ _ _).measurable
        (show Measurable (fun u : Seeds => u ∘ f) from
          measurable_pi_iff.mpr fun a => measurable_pi_apply (f a))]
      rfl
    _ = (Measure.infinitePi (fun _ : ThreeKeys => seedLaw)).map
        (MeasurableEquiv.curry (Option Bool) SeedKey ℝ) := by rw [seeds_reindex hf]
    _ = _ := by
      rw [Measure.infinitePi_map_curry (fun (_ : Option Bool) (_ : SeedKey) => seedLaw),
        Measure.infinitePi_eq_pi]
      rfl

theorem splitGroups_law :
    (Measure.pi (fun _ : Option Bool => seedsLaw)).map
      (fun u => (u none, fun s : Bool => u (some s))) =
        seedsLaw.prod (Measure.pi fun _ : Bool => seedsLaw) := by
  have : IsProbabilityMeasure seedLaw := seed_probability
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option Bool => Seeds)
  have h := congrArg (fun μ : Measure (Option Bool → Seeds) => μ.map e)
    (Measure.pi_map_piOptionEquivProd (μ := fun _ : Option Bool => seedsLaw))
  rw [Measure.map_map e.measurable e.symm.measurable] at h
  have he : e ∘ e.symm = id := by funext a; exact e.apply_symm_apply a
  rw [he,Measure.map_id] at h
  calc
    _ = ((Measure.pi fun _ : Option Bool => seedsLaw).map e).map Prod.swap := by
      rw [Measure.map_map measurable_swap e.measurable]
      rfl
    _ = ((Measure.pi fun _ : Bool => seedsLaw).prod seedsLaw).map Prod.swap := by rw [← h]
    _ = _ := Measure.prod_swap

/-- A distinguished sign and both complete tapes are independent. -/
theorem sign_groups_law {f : ThreeKeys → SeedKey} (hf : Function.Injective f) :
    seedsLaw.map (fun u => (coin (u (f (none,(0,[],0)))),
      fun s : Bool => groupSeeds f u (some s))) =
        S48.fairBit.prod (Measure.pi fun _ : Bool => seedsLaw) := by
  have : IsProbabilityMeasure seedLaw := seed_probability
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  let split : (Option Bool → Seeds) → Seeds × (Bool → Seeds) :=
    fun u => (u none, fun s => u (some s))
  have hs : Measurable split := (measurable_pi_apply none).prodMk
    (measurable_pi_iff.mpr fun s => measurable_pi_apply (some s))
  have hb : Measurable (fun u : Seeds => loopSign u 0) := loopSign_measurable 0
  calc
    _ = ((seedsLaw.map (groupSeeds f)).map split).map
        (Prod.map (fun u => loopSign u 0) id) := by
      rw [Measure.map_map (hb.prodMap measurable_id) hs,
        Measure.map_map ((hb.prodMap measurable_id).comp hs) (groupSeeds_measurable f)]
      rfl
    _ = (seedsLaw.prod (Measure.pi fun _ : Bool => seedsLaw)).map
        (Prod.map (fun u => loopSign u 0) id) := by rw [groupSeeds_law hf,splitGroups_law]
    _ = _ := by rw [← Measure.map_prod_map _ _ hb measurable_id,loopSign_law,Measure.map_id]

end CriticalFK.P659

#print axioms CriticalFK.P659.sign_groups_law
#print axioms CriticalFK.P659.completeKeys_injective
