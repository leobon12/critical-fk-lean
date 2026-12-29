import CriticalFK.P1468Glue
import CriticalFK.P1159Law
import CriticalFK.P1637Defs
import CriticalFK.P599Plan

/-! P1468: the limit tree has one law for all extractions of one kind. For exact sizes the finite laws are the same. For random
size the tree is the tree of a pair of fans, whatever the scales are. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1468
open S48 I01 S03 P659 P1160 P599

theorem finite_measurable (P : ℝ) : Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) :=
  Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a

theorem marked_tree {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (h : IsMarked κ p) :
    IsProbabilityMeasure p.law ∧ Measurable (fun ω => (p.limit ω).tree) ∧ PrimaryLabels p := by
  cases κ with
  | free => exact ⟨h.1.2.2.1.1, h.1.2.2.1.2.1, P872.labels_of_marked h⟩
  | unit n => exact ⟨h.1.2.2.2.1.1, h.1.2.2.2.1.2.1, h.1.2.2.2.2.2.2.2.2.1⟩

/-- The tree of an extraction of random size has the law of the tree of a random pair of fans. -/
theorem free_tree (h3 : P660.Placement) {W Z : Type} [MeasurableSpace W] [StandardBorelSpace W] [MeasurableSpace Z] [StandardBorelSpace Z]
    {T : TreeSpace W} {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hpm : IsMarkedPrimaryExtraction p) : ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (law : Measure Y)
      (q : Y → P1637.Core Z) (t : Y → S12.PrimaryInput), Measurable q ∧ law.map q = P1637.coreLaw Φ ∧ Measurable t ∧
      (∀ᵐ y ∂law, t y = P1637.coreTree Φ (q y)) ∧ p.law.map (fun ω => (p.limit ω).tree) = law.map t := by
  have hp := hpm.1
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ := h3 W Z T Φ h h0 p.scale (fun j => (hp.2.1 j).1) hp.1
  let R : P661.Raw Z Y := ⟨law, p.scale ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (P1376.typical_ae h)
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hp.1.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, typ] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2.pair s).1
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (finite_measurable _).comp (a2 j).1) hc
  have mt := P661.tree_measurable hN
  have hv := P661.tree_version hN
  refine ⟨Y, i5, i6, law, R.q, R.tree Φ, hq, hl', mt, hv.mono fun y hy => funext hy, ?_⟩
  obtain ⟨b1, b2⟩ := P1311.borel_input
  obtain ⟨pP, mp, hlab⟩ := marked_tree (κ := .free) hpm
  refine P1311.same_limit (f := fun j => p.finite (s j)) (g := x) (F := fun j x => finitePrimary x (p.scale (s j)) (pairAreaUnit (p.scale (s j))))
    (fun j => (hp.2.1 _).2.1) (fun j => (a2 j).1) (fun j => (hp.2.1 _).2.2.trans (a2 j).2.symm) (fun j => finite_measurable _)
    mp.aemeasurable mt.aemeasurable ?_ ?_
  · filter_upwards [hlab] with ω hω
    exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp hs.tendsto_atTop
  · filter_upwards [hc, hv] with y h1 h2
    exact tendsto_pi_nhds.2 fun a => by rw [h2 a]; exact h1 a

/-- **One law of the tree for all extractions of one kind.** -/
theorem tree_law (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (κ : SurfaceKind) :
    ∃ ν : Measure S12.PrimaryInput, IsFiniteMeasure ν ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
      p.law.map (fun ω => (p.limit ω).tree) = ν := by
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (p : PrimaryData Ω), IsMarked κ p
  swap
  · exact ⟨0, inferInstance, fun Ω _ p hp => absurd ⟨Ω, _, p, hp⟩ hex⟩
  obtain ⟨Ω₀, i₀, p₀, hp₀⟩ := hex
  obtain ⟨P0, m0, l0⟩ := marked_tree hp₀
  refine ⟨p₀.law.map fun ω => (p₀.limit ω).tree, Measure.isFiniteMeasure_map _ _, fun Ω _ p hp => ?_⟩
  obtain ⟨P1, m1, l1⟩ := marked_tree hp
  cases κ with
  | free =>
    obtain ⟨W, i1, i2, T, hT, hF⟩ := h1
    obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of W T hT hF none (by simp)
    have h3' := P660.Placement_of h3
    obtain ⟨Y, _, _, law, q, t, a1, a2, a3, a4, a5⟩ := free_tree h3' h h0 hp
    obtain ⟨Y', _, _, law', q', t', b1, b2, b3, b4, b5⟩ := free_tree h3' h h0 hp₀
    have : Nonempty S12.PrimaryInput := ⟨fun _ => .inl ()⟩
    rw [a5, b5]
    exact same_image a1 b1 (a2.trans b2.symm) a3 b3 (G := P1637.coreTree Φ) a4 b4
  | unit n =>
    obtain ⟨b1, b2⟩ := P1311.borel_input
    have e : p.scale = p₀.scale := hp.1.2.1.trans hp₀.1.2.1.symm
    refine P1311.same_limit (f := p.finite) (g := p₀.finite) (F := fun j x => finitePrimary x (p.scale j) (pairAreaUnit (p.scale j)))
      (fun j => (hp.1.2.2.1 j).1) (fun j => (hp₀.1.2.2.1 j).1)
      (fun j => (hp.1.2.2.1 j).2.trans (by rw [e]; exact (hp₀.1.2.2.1 j).2.symm)) (fun j => finite_measurable _) m1.aemeasurable m0.aemeasurable ?_ ?_
    · filter_upwards [l1] with ω hω using tendsto_pi_nhds.2 fun a => (hω a).2.2.2
    · filter_upwards [l0] with ω hω
      rw [e]
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2

end CriticalFK.P1468
