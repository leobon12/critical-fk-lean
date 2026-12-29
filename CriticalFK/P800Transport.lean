import CriticalFK.P657Plan
import CriticalFK.P480Core

/-! P800: transporting conditional filling laws through an observed record. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P800
open I01 S48 P657

abbrev Fillings := ℕ → S08.Filling
abbrev Numbers := ℝ × (ℕ → ℝ)
abbrev Observation := Word × Numbers

def wordOf (q : Record) : Word := (q.1, q.2.1)

def childLaw (q : Word) : Measure Fillings :=
  Measure.infinitePi fun i => P480.crit
    (if i < q.2.length then ((S08.childPerimeters q.1 q.2)[i]?).getD 0 else 0)

instance (q : Word) : IsProbabilityMeasure (childLaw q) := by
  unfold childLaw
  infer_instance

def markedKernel {R : Type*} [MeasurableSpace R] (word : R → Word)
    (r : R) : Measure (R × Fillings) := (childLaw (word r)).map (Prod.mk r)

theorem markedKernel_measurable {R : Type*} [MeasurableSpace R]
    {word : R → Word} (hw : Measurable word) : Measurable (markedKernel word) := by
  have hm : Measurable (fun p : R × Word => (childLaw p.2).map (Prod.mk p.1)) :=
    measurable_from_prod_countable_left fun q =>
      (Measurable.map_prodMk_left (ν := childLaw q))
  exact hm.comp (measurable_id.prodMk hw)

theorem transport {X R T : Type*} [MeasurableSpace X] [MeasurableSpace R]
    [MeasurableSpace T] (μ : Measure X) {r : X → R} {d : X → Fillings}
    {wr : R → Word} {wt : T → Word} {f : R → T}
    (hr : Measurable r) (hd : Measurable d) (hf : Measurable f)
    (hwr : Measurable wr) (hwt : Measurable wt)
    (hw : ∀ q, wt (f q) = wr q)
    (hl : μ.map (fun x => (r x,d x)) = (μ.map r).bind (markedKernel wr)) :
    μ.map (fun x => (f (r x),d x)) =
      (μ.map (fun x => f (r x))).bind (markedKernel wt) := by
  let F : R × Fillings → T × Fillings := fun p => (f p.1,p.2)
  have hF : Measurable F := (hf.comp measurable_fst).prodMk measurable_snd
  have hkr := markedKernel_measurable hwr
  have hkt := markedKernel_measurable hwt
  have he : μ.map (fun x => (f (r x),d x)) =
      ((μ.map r).bind (markedKernel wr)).map F := by
    rw [← hl, Measure.map_map hF (hr.prodMk hd)]
    rfl
  rw [he]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hF hA, Measure.bind_apply (hF hA) hkr.aemeasurable,
    Measure.bind_apply hA hkt.aemeasurable,
    lintegral_map (f := fun a => (markedKernel wr a) (F ⁻¹' A))
      ((Measure.measurable_coe (hF hA)).comp hkr) hr,
    lintegral_map (f := fun a => (markedKernel wt a) A) (g := fun x => f (r x))
      ((Measure.measurable_coe hA).comp hkt) (hf.comp hr)]
  apply lintegral_congr
  intro x
  simp only [markedKernel, hw]
  rw [Measure.map_apply measurable_prodMk_left (hF hA),
    Measure.map_apply measurable_prodMk_left hA]
  rfl

def observation (w : Window) (x : FanInput) : Observation :=
  (wordOf (rootRecord w x), rootNumbers x)

/-- A stronger observation retains every root number before recording only its child tags. -/
def RawFactorization : Prop := ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
  Measurable (observation w) ∧ Measurable (fillings w) ∧
  (fanLaw k).map (fun x => (observation w x, fillings w x)) =
    ((fanLaw k).map (observation w)).bind (markedKernel Prod.fst)

/-- The child tags can be recovered without looking inside a filling. -/
def RecordRecoding : Prop := ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
  ∃ f : Observation → Record, Measurable f ∧
    (∀ q, wordOf (f q) = q.1) ∧
    ∀ᵐ x ∂fanLaw k, rootRecord w x = f (observation w x)

theorem Gap3_outline (hraw : RawFactorization) (hrec : RecordRecoding) : P657.Gap3 := by
  intro k hk w hw
  obtain ⟨ho,hd,hl⟩ := hraw k hk w hw
  obtain ⟨f,hf,hword,he⟩ := hrec k hk w hw
  refine ⟨hd,?_⟩
  change (fanLaw k).map (fun x => (rootRecord w x,fillings w x)) =
    ((fanLaw k).map (rootRecord w)).bind (markedKernel wordOf)
  have hleft : (fun x => (rootRecord w x,fillings w x)) =ᵐ[fanLaw k]
      (fun x => (f (observation w x),fillings w x)) :=
    he.mono fun x hx => congrArg (fun q => (q,fillings w x)) hx
  rw [Measure.map_congr hleft, Measure.map_congr he]
  exact transport (fanLaw k) ho hd hf measurable_fst
    (measurable_fst.prodMk measurable_snd.fst) hword hl

end CriticalFK.P800

#print axioms CriticalFK.P800.Gap3_outline
