import CriticalFK.P1894Shows
import CriticalFK.P1894Pool

/-! P1894: `pool` is a recipe for the directions (`P1759.IsDirectionPool`), for every law of frames with fair directions whose frames are good. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open I01 P557 P701 P1602 P1759
open S10 (Occurs walls ValidSystem AuxiliaryField WallSystem)

/-- Clause `fresh`. -/
theorem pool_fresh {μ : Measure P1759.Frame} [IsProbabilityMeasure μ] (mw : Measurable (walls false)) (hf : FairDirections μ) (hg : ∀ᵐ u ∂μ, Good u)
    (I : Type) [Fintype I] (p : I → Spot) (hp : Apart p) :
    (μ ⊗ₘ piKernel fun i => pool mw (p i)).map (fun r => (r.1.1,r.2)) = (μ.map Prod.fst).prod (Measure.pi fun _ => seedsLaw) := by
  refine pool_law μ (g := Prod.fst) measurable_fst (fun i => pool mw (p i)) (P := fun i => Lft (p i)) (Q := fun i => Rgt (p i))
    (H := fun v q n => Has (view (p q.1)) (sys (p q.1) v.1.2) (num q.2) n) (ref := fun v n => ref (walls false v.1.2) n) (c := bits)
    (fun i k => lft_set mw (p i) k) (fun i k => rgt_set mw (p i) k) (fun i x => rfl)
    (fun q n => ((sys_measurable mw (p q.1)).comp measurable_fst.snd) (has_set (view (p q.1)) (num q.2) n))
    (fun n => (ref_measurable n).comp (mw.comp measurable_fst.snd)) (fun v q n m h h' => h.loop_unique h') ?_ hf.2.1 hf.2.2 ?_
  · rintro v ⟨i, k⟩ ⟨j, l⟩ n h h'
    have hij : i = j := by
      by_contra hn
      exact slot_injective h h' (hp hn)
    subst hij
    exact congrArg (Prod.mk i) (num.injective (h.number_unique h'))
  · filter_upwards [hg] with u g b i k
    exact coins_iff (p i) g.added g.signed g.fwd g.back b (num k)

/-- **The recipe.** -/
theorem pool_exists {μ : Measure P1759.Frame} [IsProbabilityMeasure μ] (mw : Measurable (walls false)) (hf : FairDirections μ) (hg : ∀ᵐ u ∂μ, Good u)
    (hl : ∀ U : Window, ∃ G : Set AuxiliaryField, (∀ᵐ u ∂μ, u.1.1.2 ∈ G) ∧
      ∀ J ∈ G, ∀ J' ∈ G, S10.localField U J = S10.localField U J' → P209.SameIn (onSphere U) (walls false J) (walls false J')) :
    DirectionPoolExists μ := by
  refine ⟨pool mw, fun a => pool_markov mw a, ⟨fun I _ p hp => pool_fresh mw hf hg I p hp, ⟨{u | Good u}, hg, fun c i _ _ u g u' g' h => ?_⟩, ?_⟩⟩
  · have hd := alike_directed g g' h
    have v := P1063.mapSystem_valid (seen (.shell c)) g.signed
    have v' := P1063.mapSystem_valid (seen .proto) g'.signed
    have e : pool mw (.shell c) u = pool mw .proto u' :=
      draw_congr _ _ _ _ (fun k => ⟨hd.up v v', hd.symm.up v' v⟩) fun k => ⟨hd.dn v v', hd.symm.dn v' v⟩
    rw [e]
  · intro a _ P _ _ κ _
    obtain ⟨G, h1, h2⟩ := hl a.win
    exact pool_shows mw a (hg.and h1) h2 κ

end CriticalFK.P1894
