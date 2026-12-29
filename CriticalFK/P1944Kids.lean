import CriticalFK.P1944Laws
import CriticalFK.P1944Callers

/-! P1944: the facts for all births hold together in almost every scene (`world_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854
open S10 (AuxiliaryField auxiliaryLaw heightGap)

/-- New pieces of the rays are the fresh children, and they are the cells of the second generation. -/
theorem kids_of {z : Germ} {τ : Tape} {B : List ℕ} (h : Family z τ B) (g : Shown (gift z τ B).disk (gift z τ B).field (τ.1 B)) : Kids z τ B where
  down := fun r i c hf hc => by
    obtain ⟨j, k, c', h1, h2, h3, h4⟩ := h.down r i c hf hc
    obtain ⟨s, s1, s2, s3, s4⟩ := g.down j k c' h1 h2
    exact ⟨s, s1, s2, s3.trans h3, s4.trans h4⟩
  up := fun s s1 s2 => by
    obtain ⟨j, k, c', h1, h2, h3, h4⟩ := g.up s s1 s2
    obtain ⟨r, i, c, g1, g2, g3, g4⟩ := h.up j k c' h1 h2
    exact ⟨r, i, c, g1, g2, h3.trans g3, h4.trans g4⟩

/-- The two roots, from `Shape` and the walls. -/
theorem root_world {S : Scene} {τ : Tapes} (hS : Shape S)
    (hT : WallTree S.field S.wall) (ha : ∀ b, ∀ z : ℤ, shift (giftAt S τ (b,[])).field (z * heightGap) ≠ junk) (b : Bool) :
    ∃ s R, S11.comparisonWalls S.field S.wall = some R ∧ S10.WallParity false R ∧ ReadN S τ (b,[]) (P231.swp S.field R s []) ∧
      K13.caller S.bare (rootOf S b) = S11.callerFrom K13.depth S.field S.wall S.wall s [] := by
  obtain ⟨r1, r2, r3, -⟩ := hS.roots b
  obtain ⟨w, s, a, W, hC, e⟩ := canon_of_met r1
  obtain rfl : a = [] := (canon_kind e).1 r2
  obtain ⟨V, t, v1, v2, v3⟩ := index_wall hC.wall hC.parity e
  have r3 : (S11.callerIndex (rootOf S b)).1 = S.wall := r3
  rw [r3] at v1
  obtain ⟨hw, -⟩ := hT.name _ _ _ _ _ _ v1 v2 hC.wall hC.parity v3
  subst hw
  refine ⟨s, W, hC.wall, hC.parity, ?_, e⟩
  rw [← canon_node hC e]
  refine root_reads ?_ (hS.cells τ b) ?_ (ha b)
  · show 0 < S.len * (gift (S.germ b) (τ b) []).size
    rw [gift_nil, mul_one]; exact hS.len
  · rw [canon_node hC e]; exact hT.int _ _ _ _ hC

/-- **All facts together.** -/
theorem world_ae [IsProbabilityMeasure (S05.K 2 1)] {Λ : Measure Scene} (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hc : ∀ a, ChainAt a) (g1 : ChartStep)
    (g2 : ∀ᵐ ζ ∂seedLaw, ∀ B, Born ζ.1 ζ.2 B → Family ζ.1 ζ.2 B)
    (g3 : ∀ᵐ x ∂germLaw.prod markLaw, Shown x.1.1 x.1.2 x.2)
    (g4 : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ (A : Adr) (D : Window) (k : ℤ) (T : Fld D), P227.Tame (chartAt p.1 p.2 A) D → Read p.1 p.2 A D k T →
      Twin (chartAt p.1 p.2 A) (giftAt p.1 p.2 A).field D k T)
    (g5 : ∀ᵐ J ∂auxiliaryLaw, ∀ r R, S11.comparisonWalls J r = some R → S10.WallParity false R → WallTree J r)
    (h : IsScene Λ) (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) : ∀ᵐ p ∂Λ.prod tapesLaw, World p.1 p.2 := by
  have := h.prob
  have a1 : ∀ᵐ p ∂Λ.prod tapesLaw, Shape p.1 := Measure.quasiMeasurePreserving_fst.ae h.shape
  have a2 : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ r R, S11.comparisonWalls p.1.field r = some R → S10.WallParity false R → WallTree p.1.field r :=
    Measure.quasiMeasurePreserving_fst.ae (scene_ae hC h6 h g5)
  filter_upwards [a1, a2, hN, g4, side_ae h g2, side_ae h (shown_ae hc g3), side_ae h apart_ae] with p b1 b2 b3 b4 b5 b6 b7
  obtain ⟨R, c1, c2, -⟩ := b1.central
  have hT := b2 _ _ c1 c2
  exact ⟨g1, b3.step, hT, fun A hA => kids_of (b5 A.1 A.2 hA) (b6 A.1 A.2), b4, root_world b1 hT b7, b1⟩

end CriticalFK.P1944
