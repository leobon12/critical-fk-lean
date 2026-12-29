import CriticalFK.P842Assembly
import CriticalFK.P842Keys

/-! P842: independent obligations for the explicit seed-completion construction. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P842
open I01 S48 P657

/-- Show that the unobserved child coordinates are fresh even after fixing the
full geometric history and the parent's source and target tape. The cap choice
in `sideOption` depends only on the embedded child. `P842.canonical_keys`
transfers CapGeometry's disjoint key images. Expose coins along the finite trace:
changing the remaining child coordinates must leave that history unchanged.
P659Coordinates proves the fixed-map product identity; P656Trace and
P659Scene supply the step invariance. -/
def Gap1 : Prop := CapGeometry → ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
  RawFactorization k w

/-- Apply SharedListLaw to the root list, refining the swallowed-child tags by
eligibility and separating the first target as a singleton. The first-hit
event then reads tags only; P657.nth_nested identifies the retained streams.
RawFactorization supplies independent slot selectors and within-slot jitters.
Condition on the initial split/history; use WordGivenNumbers and
FillingFactorization, then P842.zipInputs_law, to attach the fillings. The
resulting seed law also gives output density. -/
def Gap2 : Prop := (∀ᵐ u ∂seedsLaw, GoodSeeds u) → SharedListLaw → CapGeometry →
  ∀ win : Windows, WindowGeometry win →
  ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
  Measurable (rootRecord w) → WordGivenNumbers k w → FillingFactorization k w →
  RawFactorization k w →
  Measurable (output w) ∧
  ((fanLaw k).prod tapesLaw).map (fun v => (rootRecord w v.1,(output w v).2)) =
    ((fanLaw k).map (rootRecord w)).bind (fun q =>
      (Measure.infinitePi fun i => fanLaw (perimeterAt q i)).map (Prod.mk q)) ∧
  ∀ᵐ v ∂(fanLaw k).prod tapesLaw, ∀ i, DenseSeeds ((output w v).2 i).2

/-- Deterministic seed comparison for the explicit tapes. Canonical cap data
exist by CapGeometry. Build Across from SideData.across using the copied
physical coins; proper birth keys remain unchanged by the root override.
For inherited roots, the occurrence counter in splice enumerates exactly the
eligible entries, and WindowGeometry translates their boundary labels.
Output density is an explicit input: it cannot be inferred deterministically
from marginal input density. No probability assertion is needed. -/
def Gap3 : Prop := CapGeometry → ∀ win : Windows, WindowGeometry win →
  ∀ (x : FanInput) w (a : Tapes), 2 ≤ x.1.1 → ValidWindow x.1.1 w →
  GoodSeeds x.2 → (∀ i, GoodSeeds (rawTapes w (x,a) i)) →
  (∀ i, DenseSeeds (childTapes w x (rawTapes w (x,a)) i)) →
  BranchSeedMatch win w (output w (x,a))

/-- Every coordinate is uniform on [0,1), and every positive-length slot is
visited infinitely often. Apply the second Borel--Cantelli lemma to the
independent coordinate events in [i/p,(i+1)/p), then take the countable
intersection over birth keys, perimeters, and slots. -/
def Gap4 : Prop := ∀ᵐ u ∂seedsLaw, GoodSeeds u

theorem Gap5_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) : P657.Gap5 := by
  intro hl hc win hw k hk w hv hr hn hf
  have hraw := h1 hc k hk w hv
  obtain ⟨hm,hlaw,hdense⟩ := h2 h4 hl hc win hw k hk w hv hr hn hf hraw
  apply coupling_of hm hr hlaw
  have hg : ∀ᵐ x ∂fanLaw k, GoodSeeds x.2 :=
    Measure.quasiMeasurePreserving_snd.ae h4
  have hp : ∀ᵐ v ∂(fanLaw k).prod tapesLaw, v.1.1.1 = k :=
    Measure.quasiMeasurePreserving_fst.ae (fanLaw_per k)
  have hgp : ∀ᵐ v ∂(fanLaw k).prod tapesLaw, GoodSeeds v.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae hg
  have hgr : ∀ᵐ v ∂(fanLaw k).prod tapesLaw, ∀ i, GoodSeeds (rawTapes w v i) := by
    have ht := tapes_good h4
    rw [← raw_law hraw] at ht
    exact ae_of_ae_map hraw.2.1.aemeasurable ht
  filter_upwards [hp,hgp,hgr,hdense] with v hvp hvg hvr hvd
  exact h3 hc win hw v.1 w v.2 (hvp ▸ hk) (hvp ▸ hv) hvg hvr hvd

end CriticalFK.P842

#print axioms CriticalFK.P842.Gap5_plan
