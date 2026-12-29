import CriticalFK.P469InputScale
import CriticalFK.P469Exhaust
import CriticalFK.S44Splits

/-! Every active nonroot bead has its old-side disk, also after changing
the perimeter. This uses existence of the canonical lists only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13M

def CellsPresent (x : Duo) : Prop :=
  ∀ s σ, σ ≠ [] → (bead s x σ).isSome → (cell s x σ).isSome

theorem lists_nonempty {p : Cut} {s : Side} {d e : CutData}
    (hd : Lists 2 p.raw s d) (he : Lists 2 p.raw s e)
    (h : ∃ k, (d.out k).isSome) : ∃ k, (e.out k).isSome := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨i, f, curves, hi, hp, _⟩ := hd.1 k l g hg
  obtain ⟨j, hj, _, _⟩ := he.2.2.1 (d.idx k) i f curves hi (d.piece k) hp
  exact ⟨j, hj⟩

theorem ScaleReady.shift_cells {x : Duo} (h : ScaleReady x) (b : ℝ) :
    CellsPresent (shiftDuo b x) := by
  intro s σ hσ hb
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hb
  have he := h.bead_shift b s σ
  rw [hw, Option.map_some] at he
  obtain ⟨v, hv, hd⟩ := Option.map_eq_some_iff.1 he.symm
  have hd' : w.duo = shiftDuo b v.duo := (congrArg Prod.snd hd).symm
  have hg := h.good s σ hσ v hv
  have hn : σ.length ≠ 0 := by simpa using hσ
  let d := nodeLists s σ.length v s
  have hlist : Lists 2 (Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2)) s d :=
    (nodeLists_spec hg hn).1 s
  have hnum : Numbered s.opp d := (nodeLists_spec hg hn).2 s
  have hnew := cutList_spec (x := shiftDuo b v.duo)
    ⟨shiftList b d, shiftList_of hlist b, numbered_shift hnum b⟩
  obtain ⟨k, hk⟩ := (hg.one hn).exists
  have hk' : (d.out k).isSome := piece_some_iff.1 hk
  have hsome := lists_nonempty (shiftList_of hlist b) hnew.1
    ⟨k, by simpa only [shiftList, shiftChain_some] using hk'⟩
  have hpiece : ∃ j, (w.piece s s.opp (nodeLine s σ.length w.duo.2) j).isSome := by
    obtain ⟨j, hj⟩ := hsome
    refine ⟨j, ?_⟩
    simp only [Node.piece, Option.isSome_map, hd', shiftDuo]
    exact hj
  simp only [cell, hσ, ite_false, hw, Option.bind_some, dite_eq_left hpiece]
  exact Nat.find_spec hpiece

theorem cells_present_forSplits (hL : Q14_link) (hB : Q14_beads)
    (hF : Q14_family) (h12 : S42.Q12_pair) (hScale : Q14_scale) (c : ℝ) :
    ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c, CellsPresent (duoOf c w) := by
  let R : ℝ × ℝ → Prop := fun z => ∀ l : ℝ, 0 < l →
    ∀ᵐ w ∂S07.signedInputLaw (l * z.1, l * z.2) c, CellsPresent (duoOf c w)
  have hR : ForSplits R := by
    apply forSplits_of_scale
    · intro l hl z hz hr t ht
      change ∀ᵐ w ∂S07.signedInputLaw (t * (l * z.1), t * (l * z.2)) c,
        CellsPresent (duoOf c w)
      rw [← mul_assoc, ← mul_assoc]
      exact hr (t * l) (mul_pos ht hl)
    · filter_upwards [input_scale_ready hL hB hF h12 c,
        ae_restrict_mem ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd))] with z hz hpos
      intro l hl
      apply ae_scale hScale hl hpos
      filter_upwards [hz, (hScale l hl z hpos c).2] with w hw he
      rw [he]
      exact hw.shift_cells (Real.log l)
  intro s hs
  filter_upwards [hR s hs] with u hu
  simpa only [one_mul] using hu 1 zero_lt_one

end CriticalFK.P469

#print axioms CriticalFK.P469.cells_present_forSplits
