import CriticalFK.I01StatementsMainTangents
import CriticalFK.P395Lift
import CriticalFK.P397Tangent

/-! Exact exchangeability of the actual ordered bad-address lift. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.P511

lemma tupleUniform_permute {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (s : Finset A) (d : ℕ)
    (e : Equiv.Perm (Fin d)) :
    (S20.tupleUniform s d).map (fun x i => x (e i)) = S20.tupleUniform s d := by
  have := P395.uniformOn_finite s
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin d => A) e.symm :
      (Fin d → A) → (Fin d → A)) = (fun x i => x (e i)) := by
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simpa only [S20.tupleUniform, he] using
    (Measure.pi_map_piCongrLeft e.symm (fun _ : Fin d => S20.uniformOn s))

lemma map_bind {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure X) {K : X → Measure Y}
    (hK : Measurable K) {f : Y → Z} (hf : Measurable f) :
    (P.bind K).map f = P.bind (fun x => (K x).map f) := by
  have hm : Measurable (fun x => (K x).map f) := (Measure.measurable_map f hf).comp hK
  ext s hs
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) hK.aemeasurable,
    Measure.bind_apply hs hm.aemeasurable]
  exact lintegral_congr fun x => (Measure.map_apply hf hs).symm

lemma badAddressLift_permute {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (P : Measure X) (E : Set X) (bad : X → Finset A) (d : ℕ)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) (e : Equiv.Perm (Fin d)) :
    (S20.badAddressLift P E bad d).map (fun z => (z.1, fun i => z.2 (e i))) =
      S20.badAddressLift P E bad d := by
  have hf : Measurable (fun z : X × (Fin d → A) => (z.1, fun i => z.2 (e i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (e i)).comp measurable_snd)
  unfold S20.badAddressLift
  rw [map_bind _ (P395.measurable_lift_kernel hbad) hf]
  congr 1
  funext x
  rw [Measure.map_map hf measurable_prodMk_left]
  have he : Measurable (fun z : Fin d → A => fun i => z (e i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  change (S20.tupleUniform (bad x) d).map
    ((fun z => (x, z)) ∘ (fun z i => z (e i))) = _
  rw [← Measure.map_map measurable_prodMk_left he, tupleUniform_permute]

lemma typicalLaw_permute (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ)
    (e : Equiv.Perm (Fin c.moment)) :
    (S20.typicalLaw c (I01.mainExperiment c buffers s interval) n).map
      (fun z => ((z.1.1, fun i => z.1.2 (e i)), z.2)) =
      S20.typicalLaw c (I01.mainExperiment c buffers s interval) n := by
  have hf : Measurable
      (fun z : I01.FiniteBalancedSample × (Fin c.moment → ℤ) =>
        (z.1, fun i => z.2 (e i))) := measurable_of_countable _
  unfold S20.typicalLaw
  change ((S20.liftedLaw c (I01.mainExperiment c buffers s interval) n).prod
    (S20.uniformOn (S20.logLevels c (s n)))).map
      (Prod.map (fun z => (z.1, fun i => z.2 (e i))) (id : ℤ → ℤ)) = _
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  congr 1
  exact badAddressLift_permute _ _ _ _ (fun t =>
    I01.mainBad_measurable c buffers (s n) (interval n) t) e

lemma shiftedReading_measurable (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ) :
    Measurable (S20.shiftedTangentReading c
      (I01.mainExperiment c buffers s interval) n) := measurable_of_countable _

lemma mainShiftLaw_permute (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ)
    (e : Equiv.Perm (Fin c.moment)) :
    (I01.mainShiftLaw c buffers s interval n).map
      (fun w h a => w h (e a)) = I01.mainShiftLaw c buffers s interval n := by
  have hw : Measurable (fun w : I01.MainTangentArray c.moment => fun h a => w h (e a)) :=
    Measurable.of_eval fun h => Measurable.of_eval fun a =>
      (measurable_pi_apply (e a)).comp (measurable_pi_apply h)
  unfold I01.mainShiftLaw
  rw [Measure.map_map hw (shiftedReading_measurable c buffers s interval n)]
  have he : Measurable (fun z : (I01.FiniteBalancedSample ×
      (Fin c.moment → ℤ)) × ℤ => ((z.1.1, fun i => z.1.2 (e i)), z.2)) :=
    measurable_of_countable _
  change (S20.typicalLaw c (I01.mainExperiment c buffers s interval) n).map
    (S20.shiftedTangentReading c (I01.mainExperiment c buffers s interval) n ∘
      (fun z => ((z.1.1, fun i => z.1.2 (e i)), z.2))) = _
  rw [← Measure.map_map (shiftedReading_measurable c buffers s interval n) he,
    typicalLaw_permute]

end CriticalFK.P511
