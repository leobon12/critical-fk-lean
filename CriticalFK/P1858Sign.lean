import CriticalFK.P1858Catch
import CriticalFK.P1832Main

/-! P1858: every loop of the limit has exactly one sign, and it is the direction of the loop next to it from some size on. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1858
open I01 S48 S03 S08 ST3 P1587 P1761 P1828 K13 P1832

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {η : ∀ j, Loops (x.primary.finite j ω) → ParametrizedLoop}
  {c : ∀ j, Occ x ω → Loops (x.primary.finite j ω)}

/-- The closed cells of the input are the limits of the cells of late descendants. -/
def Closed (v : Input) : Prop := ∀ a, placed v a = rawCore v a

theorem closed_ae {κ : SurfaceKind} (hx : IsSurface κ x) (hE : HasExploration (inputLaw x)) : ∀ᵐ ω ∂x.primary.law, Closed (surfaceInput x ω) := by
  obtain ⟨hp, hm⟩ := surface_input hx
  have hpp : IsProbabilityMeasure (inputLaw x) := surface_finite hx
  obtain ⟨q, hq⟩ := hE
  have hk := hq.markov
  refine ae_of_ae_map hm ?_
  have h1 := Measure.ae_ae_of_ae_compProd hq.shown
  filter_upwards [h1] with v h a
  obtain ⟨D, hD⟩ := h.exists
  obtain ⟨V, -, h2⟩ := hD.tour
  obtain ⟨-, h3, h4⟩ := h2 a
  exact (frame v.2.1.1.1).injective.image_injective (h4.trans h3.symm)

theorem Good.edge_loop (G : Good x ω η c) {a : S12.Address} {v : S12.PrimaryNode} (hv : (x.primary.limit ω).tree a = .inr v) (hpos : v.2.1 = true) :
    ∃ k, frontier (rawCore (surfaceInput x ω) a) = (occurrenceLoop k).trace ∧
      ∀ᶠ j in atTop, physicalDirection (x.primary.finite j ω).2.1 (c j k).out = v.2.2.1 := by
  obtain ⟨k, b, h1, h2⟩ := G.node_loop hv hpos
  refine ⟨k, by rw [h2]; exact sides _ (G.sound.sphere.loops k).1.1 (G.sound.sphere.loops k).1.2 b, ?_⟩
  filter_upwards [h1, signs_ev hv (G.sound.labels a)] with j ⟨d, h3, h4, h5⟩ h6
  rw [← ring_direction h5 h4]
  exact (h6 d h3).2

/-- **The sign of a loop.** -/
theorem Good.sign (G : Good x ω η c) (hC : Closed (surfaceInput x ω)) (k : Occ x ω) : ∃ s,
    (∀ᶠ j in atTop, physicalDirection (x.primary.finite j ω).2.1 (c j k).out = s) ∧
    ∀ s', HasSign (surfaceInput x ω) s' (frame (x.sphere ω).1 '' (occurrenceLoop k).trace) ↔ s' = s := by
  have hkk : ∀ {a v}, (x.primary.limit ω).tree a = .inr v → v.2.1 = true →
      frontier (rawCore (surfaceInput x ω) a) = (occurrenceLoop k).trace →
      ∀ᶠ j in atTop, physicalDirection (x.primary.finite j ω).2.1 (c j k).out = v.2.2.1 := by
    intro a v hv hp hf
    obtain ⟨k', h1, h2⟩ := G.edge_loop hv hp
    have : k' = k := by
      by_contra hn
      have h3 := G.chosen.apart k' k hn
      rw [← h1, hf, disjoint_self] at h3
      exact (P170.trace_nonempty _).ne_empty h3
    rw [← this]; exact h2
  obtain ⟨a, v, hv, hp, h1⟩ := G.every_loop k
  obtain ⟨k', b, h2, h3⟩ := G.node_loop hv hp
  have hk : k' = k := by
    by_contra hn
    obtain ⟨j, ⟨⟨d, e1, -, e2⟩, d', e3, -, e4⟩, e5⟩ := ((h1.and h2).and (G.chosen.ne hn)).exists
    cases e1.symm.trans e3
    exact e5 (ring_unique e4 e2)
  subst hk
  have hf : frontier (rawCore (surfaceInput x ω) a) = (occurrenceLoop k').trace := by
    rw [h3]; exact sides _ (G.sound.sphere.loops k').1.1 (G.sound.sphere.loops k').1.2 b
  have hs := hkk hv hp hf
  have hfr : ∀ a, frontier (frame (x.sphere ω).1 '' placed (surfaceInput x ω) a) =
      frame (x.sphere ω).1 '' frontier (rawCore (surfaceInput x ω) a) := fun a => by rw [hC a, Homeomorph.image_frontier]
  refine ⟨v.2.2.1, hs, fun s' => ⟨?_, ?_⟩⟩
  · rintro ⟨a', p, h4, h5, h6⟩
    have h7 : (x.primary.limit ω).tree a' = .inr p := by
      change (match (x.primary.limit ω).tree a' with | .inl _ => none | .inr p => some p) = some p at h4
      split at h4
      · cases h4
      · rename_i h; rw [h]; cases h4; rfl
    have h8 := (hfr a').symm.trans h6
    have h9 := (frame (x.sphere ω).1).injective.image_injective h8
    obtain ⟨j, e1, e2⟩ := ((hkk h7 (congrArg Prod.fst h5) h9).and hs).exists
    exact (congrArg Prod.snd h5).symm.trans (e1.symm.trans e2)
  · rintro rfl
    refine ⟨a, v, ?_, Prod.ext hp rfl, (hfr a).trans (congrArg _ hf)⟩
    change (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some v
    rw [hv]

end CriticalFK.P1858
#print axioms CriticalFK.P1858.closed_ae
#print axioms CriticalFK.P1858.Good.sign
