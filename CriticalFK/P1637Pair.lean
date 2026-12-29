import CriticalFK.P1637Defs
import CriticalFK.P661
import CriticalFK.P660FanGood
import CriticalFK.P599Pull

/-! P1637: facts on the extraction of P661 which `extraction_of` does not state: the tree is a random variable and equals the
tree of the pair; birth pasts and sources are measurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1637
open I01 S48

variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω} {Φ : FanSpace T Z}
  {R : P661.Raw Z Y}

/-- A property of almost every fan holds on both sides of almost every pair. -/
theorem both_sides (h : IsFan Φ) (hq : Measurable R.q) (hl : R.law.map R.q = coreLaw Φ) {p : Z → Prop} (hp : ∀ᵐ z ∂Φ.law, p z) :
    ∀ᵐ y ∂(R.law), ∀ s, p ((R.q y).2.2 s) := by
  have hΦ := h.2.2.2.1
  have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  refine ae_all_iff.2 fun s => ?_
  have h1 : ∀ᵐ q ∂(Measure.map R.q R.law), p (q.2.2 s) := by
    rw [hl]
    change ∀ᵐ q ∂(fairBit.prod (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law))), p (q.2.2 s)
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae hp))
  exact ae_of_ae_map hq.aemeasurable h1

/-- The tree of the extraction. -/
theorem tree_facts [StandardBorelSpace Ω] [StandardBorelSpace Z] (hF : I01.FiniteFanRealization) (h : IsFan Φ)
    (h0 : Φ.start = none) (hs : ∀ j, 0 < R.scale j) (hsl : Tendsto R.scale atTop atTop) (hx : ∀ j, Measurable (R.x j))
    (hq : Measurable R.q) (hl : R.law.map R.q = coreLaw Φ) (hy : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ P661.Placed Φ R y) :
    Measurable (R.tree Φ) ∧ ∀ᵐ y ∂(R.law), R.tree Φ y = coreTree Φ (R.q y) := by
  have good := both_sides h hq hl (P661.side_good P661.fanNodes h)
  have hc : ∀ᵐ y ∂(R.law), R.Conv Φ y := by
    filter_upwards [hy, good] with y h1 h2 using P661.conv_of h0 hsl h1.2 h1.1 fun s => (h2 s).1
  have hf : ∀ j, Measurable fun y => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j)) := fun j =>
    (P661.finite_measurable hF (hs j)).comp (hx j)
  have hN := P661.node_aemeasurable hf hc
  exact ⟨P661.tree_measurable hN, (P661.tree_version hN).mono fun y hy => funext hy⟩

theorem pastRead_measurable (hT : Measurable (R.tree Φ)) (a : S12.Address) : Measurable (P599.pastRead (R.data Φ) a) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) ((P661.perimeter_measurable hT a).prodMk
    ((P661.positive_measurable hT a).prodMk (P661.inherited_measurable (fun o => o.map fun q => (q.left,q.right)) hT a)))
  by_cases hj : j < a.length
  · simp only [hj, ite_true]; exact (measurable_pi_apply (a.take j)).comp hT
  · simp only [hj, ite_false]; exact measurable_const

theorem past_le (hT : Measurable (R.tree Φ)) (a : S12.Address) : primaryPast (R.data Φ) a ≤ ‹MeasurableSpace Y› :=
  measurable_iff_comap_le.1 (pastRead_measurable hT a)

theorem sources_measurable (h : IsFan Φ) (hq : Measurable R.q) : Measurable fun y => ((R.data Φ).limit y).sources := by
  have hm : Measurable Φ.marks := h.2.2.2.2.2.1
  refine measurable_pi_iff.2 fun n => ?_
  change Measurable fun y => (R.limit Φ y).sources n
  simp only [P661.Raw.limit]
  cases (Encodable.decode (α := S12.Address) n) with
  | none => exact measurable_const
  | some A =>
    have h1 : Measurable fun y => (R.q y).2.2 (P661.sideOf A).1 := (measurable_pi_apply _).comp hq.snd.snd
    exact (measurable_pi_apply 0).comp ((measurable_pi_apply (P661.sideOf A).2).comp (hm.comp h1))

end CriticalFK.P1637
