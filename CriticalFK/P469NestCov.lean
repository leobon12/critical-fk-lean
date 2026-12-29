import CriticalFK.P469NestMove

/-! The dilation hypotheses for the initial beads follow from good cuts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13V

theorem initial_fields_finite {x : Duo}
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (s : Side) {k : ℕ} (hk : ((initialList s x).out k).isSome) :
    ∀ t, len 2 t (fieldAt (initialList s x).out k) < ⊤ := by
  obtain ⟨⟨l, g⟩, he⟩ := Option.isSome_iff_exists.1 hk
  let v : Node := ⟨l, (g, psiIn ((initialList s x).piece k) x.2),
    ((initialList s x).piece k).F⟩
  have hb : bead s x [k] = some v := by rw [bead_single, he]; rfl
  intro t
  rw [fieldAt_eq he]
  exact ((hg s [k] v hb).lens t).2

theorem initial_trunk_finite {x : Duo}
    (hg : ∀ s, GoodNode s 0 ⟨0, x, id⟩) (hf : trunkLen .left x < ⊤) :
    ∀ s, chainLen 2 s.opp (initialList s x).out < ⊤ := by
  have hc : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (hg .left).cut
  intro s
  cases s with
  | left => rwa [← trunkLen_initialList]
  | right =>
    have he := goodCut_trunk_eq hc (initialList_spec hg).1 .right
    change chainLen 2 Side.left (initialList Side.right x).out =
      chainLen 2 Side.right (initialList Side.left x).out at he
    change chainLen 2 Side.left (initialList Side.right x).out < ⊤
    rw [he]
    exact (trunkLen_initialList Side.left x) ▸ hf

theorem initial_fields_dil {x : Duo}
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hf : trunkLen .left x < ⊤) :
    ∀ s k, ((initialList s x).out k).isSome →
      P282.Dil 2 (fieldAt (initialList s x).out k) := by
  have hg0 := fun s => hg s [] ⟨0, x, id⟩ rfl
  have hc : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (hg0 .left).cut
  intro s k hk
  exact piece_length_dil hc (initialList_spec hg0).1 (initial_trunk_finite hg0 hf) s hk
    (initial_fields_finite hg s hk)

theorem nestLens_dil_of_good {x : Duo} {a : ℝ} (ha : 0 < a)
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hf : trunkLen .left x < ⊤) (hroot : P282.Dil 2 x.1)
    (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹))) (s : Side) :
    nestLens s (dilDuo a x) = nestLens s x :=
  nestLens_dil ha (fun s => hg s [] _ rfl) hroot (initial_fields_dil hg hf) hl s

end CriticalFK.P469

#print axioms CriticalFK.P469.nestLens_dil_of_good
