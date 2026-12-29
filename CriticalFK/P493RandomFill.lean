import CriticalFK.P493RandomIndex

/-! The law of the finite parent when its open child is sampled with extra noise. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P493
open S48

variable {X Z A B : Type} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace A] [MeasurableSpace B]

theorem random_sampler_bind (μ : Measure X) (ν : Measure Z) [SFinite ν]
    (κ : ℕ → Measure A) [∀ p, SFinite (κ p)]
    (p : X → ℕ) (hp : Measurable p) (H : ℕ → Z → A)
    (hH : ∀ p, Measurable (H p)) (hlaw : ∀ p, ν.map (H p) = κ p)
    (F : X × A → B) (hF : Measurable F) :
    (μ.prod ν).map (fun z => F (z.1, H (p z.1) z.2)) =
      μ.bind (fun x => (κ (p x)).map (fun a => F (x, a))) := by
  have hm : Measurable fun z : X × Z => F (z.1, H (p z.1) z.2) :=
    hF.comp (measurable_fst.prodMk (measurable_nat_choice p H hp hH))
  have hκ : Measurable fun x => (κ (p x)).map (fun a => F (x, a)) :=
    measurable_countable_map κ hp hF
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), Measure.bind_apply hS hκ.aemeasurable]
  apply lintegral_congr
  intro x
  have hFx : Measurable (fun a => F (x, a)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [← hlaw (p x), Measure.map_map hFx (hH _), Measure.map_apply (hFx.comp (hH _)) hS]
  rfl

theorem finiteLaw_perimeter (p : ℕ) : ∀ᵐ C ∂finiteLaw p, C.1.1 = p := by
  have hbare : ∀ᵐ C ∂bareLaw p, C.1 = p := by
    apply (ae_map_iff (measurable_from_top (f := Sigma.mk p)).aemeasurable
      (measurableSet_eq_fun (measurable_of_countable _) measurable_const)).2
    exact Eventually.of_forall fun _ => rfl
  exact Measure.quasiMeasurePreserving_fst.ae hbare

variable {Ω : Type} [MeasurableSpace Ω]

theorem open_random_finite_law {O : OpenStep Ω} {T : TreeSpace Ω}
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hO : O.Valid T d pick k) (ν : Measure Z) [SFinite ν]
    (H : ℕ → Z → FDisk) (hm : ∀ p, Measurable (H p))
    (hlaw : ∀ p, ν.map (H p) = finiteLaw p) (n : ℕ) :
    (O.law.prod ν).map (fun z => O.fill n z.1 (H (O.per n z.1) z.2)) = finiteLaw (k n) := by
  exact (random_sampler_bind O.law ν finiteLaw (O.per n) (hO.2.2.1 n) H hm hlaw
    (Function.uncurry (O.fill n)) (hO.2.2.2.1 n)).trans (hO.2.2.2.2.2.1 n)

#print axioms open_random_finite_law
end CriticalFK.P493
