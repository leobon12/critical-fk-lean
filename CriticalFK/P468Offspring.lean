import CriticalFK.S44StatementsNest
import CriticalFK.P100Match

/-! P468: the rational-probe enumeration has no duplicate cut domains. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P468
open S05

theorem rawCut_image {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P100.Fair g)
    {j : ℕ} {ch : PinchDisk S05.D} (hj : rawCut γ d g j = some ch) :
    ch.chart '' IGBlueprint.D = bornRegion d g (rationalPoint j) := by
  obtain ⟨hc, _, rfl⟩ := P100.raw_iff.1 hj
  exact (hc.chart hd hg).bij.image_eq

theorem pinchRun_image {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P100.Fair g)
    {j : ℕ} {ch : PinchDisk S05.D}
    (hj : (pinchRun γ d g).offspring j = some ch) :
    ch.chart '' IGBlueprint.D = bornRegion d g (rationalPoint j) := by
  obtain ⟨ch₀, hch₀, rfl⟩ := Option.map_eq_some_iff.1 hj
  change ch₀.chart '' IGBlueprint.D = _
  exact rawCut_image hd hg hch₀

theorem pinchRun_index {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P100.Fair g)
    {j k : ℕ} {ch ch' : PinchDisk S05.D}
    (hj : (pinchRun γ d g).offspring j = some ch)
    (hk : (pinchRun γ d g).offspring k = some ch')
    (he : ch.chart '' IGBlueprint.D = ch'.chart '' IGBlueprint.D) : j = k := by
  have hr := (pinchRun_image hd hg hj).symm.trans
    (he.trans (pinchRun_image hd hg hk))
  obtain ⟨ch₀, hch₀, _⟩ := Option.map_eq_some_iff.1 hj
  obtain ⟨ch₁, hch₁, _⟩ := Option.map_eq_some_iff.1 hk
  exact P100.raw_index hch₀ hch₁ hr

theorem IsChildOf.index_unique {d : MarkedD} {c : ℝ} {J : Fld dWin}
    (hd : P112.Marks d)
    (hg : P100.Fair (S44.signedExploration c d.1.2 d.2 J).geometry)
    {s : Side} {x : S44.Duo} {σ : List ℕ} {j k : ℕ}
    (hj : S44.IsChildOf d (S44.branchInField d c J) s x σ j)
    (hk : S44.IsChildOf d (S44.branchInField d c J) s x σ k) : j = k := by
  obtain ⟨v, ch, hv, hch, he, _⟩ := hj
  obtain ⟨v', ch', hv', hch', he', _⟩ := hk
  have hvv : v = v' := Option.some.inj (hv.symm.trans hv')
  subst v'
  exact pinchRun_index hd hg hch hch' (he.trans he'.symm)

theorem IsChildOf.existsUnique_iff {d : MarkedD} {c : ℝ} {J : Fld dWin}
    (hd : P112.Marks d)
    (hg : P100.Fair (S44.signedExploration c d.1.2 d.2 J).geometry)
    (s : Side) (x : S44.Duo) (σ : List ℕ) :
    (∃! j, S44.IsChildOf d (S44.branchInField d c J) s x σ j) ↔
      ∃ j, S44.IsChildOf d (S44.branchInField d c J) s x σ j := by
  constructor
  · exact ExistsUnique.exists
  · rintro ⟨j, hj⟩
    exact ⟨j, hj, fun k hk => IsChildOf.index_unique hd hg hk hj⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.IsChildOf.index_unique
