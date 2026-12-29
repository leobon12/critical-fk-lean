import CriticalFK.P2092Scene
import CriticalFK.P881Plan

/-! P2092: the perimeters of the retained terminals (`Tracks.rest`): rows of the compiled chart are affine forms in the numbers of a key. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)

variable {c : FiniteChartCode} {Q Q' : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {K : ℕ → RawChartKey c} {s : ChartScales}
variable {σ : ℕ → F14.Side} {β : S12.Address → S12.Address} {L : S12.Address → List ℕ} {ι : S12.Address → ℕ} {B : ℕ → Blueprint} {W : ℕ → Views}

theorem terminal_in {b : Fin c.blocks} {t : ℕ} (h : SlotRowQuery.terminal t ∈ c.rows[b]) : t ∈ (compiledLayout c b).terminals :=
  List.mem_dedup.2 (List.mem_filterMap.2 ⟨_, h, rfl⟩)

namespace Scene
variable (H : Scene c Q Q' M X K s σ β L ι B W)
include H

/-- The perimeter of a retained terminal at the keys k'_i is the row of its block. -/
theorem row_val {f f' : S12.Address → ℕ → ℕ}
    (hf : ∀ a ∈ callers c, Kept c a → Tied (grp c Q M X K (β a)) (f a) (f' a) ∧ ∀ᶠ i in atTop, ((B i).sheet a).rest.1 = f a i)
    {a : S12.Address} (ha : a ∈ callers c) {b : Fin c.blocks} {n : Fin (compiledLayout c b).terminals.length} (hp : Held c a ⟨b, n⟩) (r : Fin (c.dim b))
    (hr : c.rows[b][r] = .terminal (compiledLayout c b).terminals[n]) :
    ∀ᶠ i in atTop, (f' a i : ℤ) = ((K i).1 b).1.2 r := by
  obtain ⟨h1, h2⟩ := hf a ha ⟨_, hp⟩
  obtain ⟨t, ht⟩ := hp
  obtain ⟨u, v, q, h3⟩ := row_form (c := c) b r
  have h4 := form_transfer H.tan.run.gen H.tan.own _ h1 H.tan.free u v q (h2.mono fun i hi => by
    rw [← h3 (mineOf c Q M X i).2.2.1 (keyDiscrepancy c (mineOf c Q M X i)), ← own_rest H.tan.run.sep (H.tan.real i) n r hr,
      ← hi, (H.drawn i).rest _ a t ht b n rfl])
  filter_upwards [h4] with i hi
  rw [← (H.tan.sound i).rows b, h3]; exact hi

theorem rest : ∀ f f' : S12.Address → ℕ → ℕ, (∀ a ∈ callers c, Kept c a → Tied (grp c Q M X K (β a)) (f a) (f' a) ∧ ∀ᶠ i in atTop, ((B i).sheet a).rest.1 = f a i) →
    ∀ a ∈ callers c, Kept c a → ∀ᶠ i in atTop, ((twins c Q M X K σ β L i).sheet a).rest.1 = f' a i := by
  rintro f f' hf a ha ⟨⟨b, n⟩, hp⟩
  -- all terminal rows of the block are sizes
  have hpos : ∀ᶠ i in atTop, ∀ r : Fin (c.dim b), ∀ t : ℕ, c.rows[b][r] = .terminal t → 0 ≤ ((K i).1 b).1.2 r := by
    refine eventually_all.2 fun r => ?_
    by_cases hr : ∃ t, c.rows[b][r] = .terminal t
    · obtain ⟨t, hr⟩ := hr
      have h1 : SlotRowQuery.terminal t ∈ c.rows[b] := hr ▸ List.getElem_mem r.isLt
      obtain ⟨n', hn', he⟩ := List.getElem_of_mem (terminal_in h1)
      obtain ⟨a', t', h2⟩ := P881.terminal_request H.tan.run.sep.1 b h1
      have ha' : a' ∈ callers c := by
        have := P1302.address_caller (P1598.pc_mem (x := X 0) (P := Q 0) (m := M 0) h2)
        rwa [P1598.pc_request] at this
      have h3 : (compiledLayout c b).terminals[(⟨n', hn'⟩ : Fin _)] = t := he
      filter_upwards [H.row_val hf ha' (b := b) (n := ⟨n', hn'⟩) ⟨t', by dsimp only; rw [h3]; exact h2⟩ r (by rw [h3]; exact hr)] with i hi _ _
      rw [← hi]; exact Int.natCast_nonneg _
    · exact .of_forall fun i t h => (hr ⟨t, h⟩).elim
  obtain ⟨r, hr, he⟩ := List.getElem_of_mem (mem_terminal (List.getElem_mem (l := (compiledLayout c b).terminals) n.isLt))
  filter_upwards [hpos, H.row_val hf ha hp ⟨r, hr⟩ he] with i h1 h2
  have h3 := (H.tan.sound i).disk b (fun t j h => h1 j t h) n ⟨r, hr⟩ he
  change (restOf (K i) a).1 = _
  rw [rest_held H.tan.run.sep (H.site i).term_uniq hp]
  exact_mod_cast h3.trans h2.symm

end Scene
end CriticalFK.P2092
