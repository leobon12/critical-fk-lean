import CriticalFK.P1979Resize
import CriticalFK.P1945Meas
import CriticalFK.P192Push

/-! P1979: **laws of the scene with the length for total area one.** Λ' = law of the scene with a density (`IsSeen`); under Λ' the new length and the seed of ONE side have
no other null sets than length and seed under Λ (the area of the other side is free). So all facts of P1854.NodesAt go over side by side (`change_len`, `nodes_unit`),
and with them the callers (`callers_unit`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open P1854
open P1945 (seedAt seedAt_meas)

/-- The area of the root disk b. -/
theorem area_meas (b : Bool) : Measurable fun S : Scene => ((S.germ b).1.1.2.1 univ : ℝ) := by
  have h : Measurable fun S : Scene => (S.germ b).1.1.2.1 := by unfold Scene.germ; fun_prop
  exact (((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp h)).ennreal_toNNReal).coe_nnreal_real

theorem unitLen_meas : Measurable unitLen :=
  (by fun_prop : Measurable fun x : ℝ => 1 / Real.sqrt x).comp ((area_meas false).add (area_meas true))

theorem unit_meas : Measurable unit := by
  have h := unitLen_meas
  have l : Measurable Scene.len := by unfold Scene.len; fun_prop
  have m1 : Measurable fun S : Scene => S.face.2 + (Real.log (unitLen S) - Real.log S.len) := by
    have : Measurable fun S : Scene => S.face.2 := by unfold Scene.face; fun_prop
    exact this.add ((Real.measurable_log.comp h).sub (Real.measurable_log.comp l))
  have m2 : Measurable fun S : Scene => S.face.1 := by unfold Scene.face; fun_prop
  have m3 : Measurable fun S : Scene => (S.field,S.wall) := by unfold Scene.field Scene.wall; fun_prop
  have m4 : Measurable fun S : Scene => (S.germ,S.side) := by unfold Scene.germ Scene.side; fun_prop
  exact ((m2.prodMk m1).prodMk m3).prodMk (h.prodMk m4)

theorem weight_meas : Measurable weight :=
  (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (u * Real.exp (-u - 1 / u))).comp unitLen_meas

/-- Λ' is the law of a scene with a density for which the new length is as good as the old one. -/
structure IsSeen (Λ Λ' : Measure Scene) : Prop where
  prob : IsProbabilityMeasure Λ'
  small : Λ' ≪ Λ
  side : ∀ b, (Λ'.prod tapesLaw).map (fun p : Scene × Tapes => (unitLen p.1,seedAt b p)) ≪ S48.mixedLength.prod seedLaw
  pos : ∀ᵐ S ∂Λ', 0 < unitLen S

/-- The scene with the new length, and the same tapes. -/
def unitT (p : Scene × Tapes) : Scene × Tapes := (unit p.1,p.2)
theorem unitT_meas : Measurable unitT := (unit_meas.comp measurable_fst).prodMk measurable_snd

variable {Λ Λ' : Measure Scene}

theorem unitT_pres [IsProbabilityMeasure Λ'] : MeasurePreserving unitT (Λ'.prod tapesLaw) ((Λ'.map unit).prod tapesLaw) := by
  have : IsProbabilityMeasure (Λ'.map unit) := (Measure.isProbabilityMeasure_map_iff unit_meas.aemeasurable).2 inferInstance
  exact (⟨unit_meas, rfl⟩ : MeasurePreserving unit Λ' (Λ'.map unit)).prod (MeasurePreserving.id tapesLaw)

theorem sample_borel : StandardBorelSpace (Scene × Tapes) := by
  have := P1945.scene_borel
  exact inferInstanceAs (StandardBorelSpace (Scene × Tapes))

/-- What holds after the change of the length, holds for the law of the new scene. -/
theorem push [IsProbabilityMeasure Λ'] {P : Scene × Tapes → Prop} (h : ∀ᵐ p ∂Λ'.prod tapesLaw, P (unitT p)) : ∀ᵐ p ∂(Λ'.map unit).prod tapesLaw, P p := by
  have := sample_borel
  rw [← (unitT_pres (Λ' := Λ')).map_eq]
  exact P192.ae_map_push unitT_meas h

theorem IsSeen.two (hs : IsSeen Λ Λ') : Λ'.prod tapesLaw ≪ Λ.prod tapesLaw := by
  have := hs.prob
  exact hs.small.prod Measure.AbsolutelyContinuous.rfl

/-- **Another length on one side.** -/
theorem change_len (hΛ : IsScene Λ) (hs : IsSeen Λ Λ') (b : Bool) {Q : ℝ → P1854.Seed → Prop} (h : ∀ᵐ p ∂Λ.prod tapesLaw, Q p.1.len (seedAt b p)) :
    ∀ᵐ p ∂Λ'.prod tapesLaw, Q (unitLen p.1) (seedAt b p) := by
  have := hΛ.prob
  have := sample_borel
  have l : Measurable Scene.len := by unfold Scene.len; fun_prop
  have m1 : Measurable fun p : Scene × Tapes => (p.1.len,seedAt b p) := (l.comp measurable_fst).prodMk (seedAt_meas b)
  have m2 : Measurable fun p : Scene × Tapes => (unitLen p.1,seedAt b p) := (unitLen_meas.comp measurable_fst).prodMk (seedAt_meas b)
  have k1 : ∀ᵐ x ∂S48.mixedLength.prod seedLaw, Q x.1 x.2 := by
    rw [← P1945.len_seed hΛ b]
    exact P192.ae_map_push (P := fun x : ℝ × P1854.Seed => Q x.1 x.2) m1 h
  exact ae_of_ae_map m2.aemeasurable ((hs.side b).ae_le k1)

/-- `P1854.NodesAt` for one side with the length l. -/
structure SideNodes (l : ℝ) (ζ : P1854.Seed) : Prop where
  step : ∀ a, StepFacts (smp ζ.1 ζ.2 a)
  ray : ∀ a j, (gift ζ.1 ζ.2 a).Left ζ.2.1 j →
    RayFacts ((gift ζ.1 ζ.2 a).start ζ.2.1 a) (gift ζ.1 ζ.2 a).field ((gift ζ.1 ζ.2 a).place ζ.2.1 j) (l * (gift ζ.1 ζ.2 a).size)
  fork : ∀ a j, (gift ζ.1 ζ.2 a).Left ζ.2.1 j → j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1 → ForkFacts (smp ζ.1 ζ.2 a) ((gift ζ.1 ζ.2 a).place ζ.2.1 j)
  unit : ∀ a j, ζ.2.1 a j ∈ Ioo (0 : ℝ) 1
  distinct : ∀ a, Function.Injective (ζ.2.1 a)
  dense : ∀ a u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, ζ.2.1 a (n+1) ∈ Ioo u v

theorem nodes_seen (hΛ : IsScene Λ) (hs : IsSeen Λ Λ') (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) :
    ∀ᵐ p ∂Λ'.prod tapesLaw, NodesAt (unit p.1) p.2 := by
  have k : ∀ b, ∀ᵐ p ∂Λ'.prod tapesLaw, SideNodes (unitLen p.1) (seedAt b p) := fun b => change_len hΛ hs b (hN.mono fun p h =>
    ⟨fun a => h.step (b,a), fun a j hj => h.ray (b,a) j hj, fun a j hj hn => h.fork (b,a) j hj hn, h.unit b, h.distinct b, h.dense b⟩)
  filter_upwards [ae_all_iff.2 k] with p h
  exact ⟨fun A => (h A.1).step A.2, fun A j hj => (h A.1).ray A.2 j hj, fun A j hj hn => (h A.1).fork A.2 j hj hn, fun b => (h b).unit, fun b => (h b).distinct,
    fun b => (h b).dense⟩

/-- **The nodes of the new scene.** -/
theorem nodes_unit (hΛ : IsScene Λ) (hs : IsSeen Λ Λ') (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) :
    ∀ᵐ p ∂(Λ'.map unit).prod tapesLaw, NodesAt p.1 p.2 := by
  have := hs.prob
  exact push (nodes_seen hΛ hs hN)

/-- What is used of the old scene at almost every sample. -/
theorem old_ae (hΛ : IsScene Λ) (hs : IsSeen Λ Λ') (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) :
    ∀ᵐ p ∂Λ'.prod tapesLaw, 0 < unitLen p.1 ∧ 0 < p.1.len ∧ NodesAt p.1 p.2 := by
  have := hs.prob
  have := hΛ.prob
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs.pos, hs.two.ae_le (Measure.quasiMeasurePreserving_fst.ae hΛ.shape), hs.two.ae_le hN] with p a b c
  exact ⟨a, b.len, c⟩

/-- **The callers of the new scene.** -/
theorem callers_unit (hΛ : IsScene Λ) (hs : IsSeen Λ Λ') (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) (hA : ∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2) :
    ∀ᵐ p ∂(Λ'.map unit).prod tapesLaw, CallersAt p.1 p.2 := by
  have := hs.prob
  refine push ?_
  filter_upwards [old_ae hΛ hs hN, hs.two.ae_le hA] with p a c
  exact callers_resize a.1 a.2.1 a.2.2 c

end CriticalFK.P1979
