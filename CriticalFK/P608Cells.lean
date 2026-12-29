import CriticalFK.P467Base
import CriticalFK.P291Totals
import CriticalFK.P608Nest
import CriticalFK.S49Statements2

/-! P608: measurable cell squares and their deterministic length bound. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P608
open S44

lemma measurable_wholeLen : Measurable S49.wholeLen :=
  ((P291.measurable_len .left).comp measurable_fst).add
    ((P291.measurable_len .right).comp measurable_fst)

theorem zeroSquares_aemeasurable (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) :
    AEMeasurable S49.zeroSquares duoLaw := by
  let Z : Duo → ℝ≥0∞ := fun x => ∑' j : Address, if Even j.2.length then 0 else
    (P467.mc j.1 j.2 x).elim 0 fun v => S49.wholeLen v.2 ^ 2
  have mZ : Measurable Z := by
    refine Measurable.tsum fun j => ?_
    by_cases he : Even j.2.length
    · simp only [he, ite_true]; exact measurable_const
    · simp only [he, ite_false]
      exact P467.meas_elim (P467.measurable_mc j.1 j.2) measurable_const
        ((measurable_wholeLen.comp measurable_fst.snd).pow_const 2)
  refine mZ.aemeasurable.congr ?_
  filter_upwards [P467.tree_ok c1 c2] with x hx
  refine tsum_congr fun j => ?_
  by_cases he : Even j.2.length
  · simp only [he, ite_true]
  · simp only [he, ite_false]
    rw [← P467.cell_mc hx j.1 (odd_ne_nil he)]
    cases cell j.1 x j.2 <;> rfl

lemma cutList_of {s t : Side} {x : Duo} {c : Curve}
    (h : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1, c)) ∧ Numbered t d) :
    (cutList s t x c).Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1, c)) := by
  unfold cutList
  rw [dif_pos h]
  exact h.choose_spec.1

lemma piece_len_le {s t : Side} {c : Curve} {v u : Node} {k : ℕ}
    (h : v.piece s t c k = some u) (a : Side) :
    S41.len 2 a u.duo.1 ≤ S41.chainLen 2 a (cutList s t v.duo c).out := by
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.1 h
  subst u
  have hl := ENNReal.le_tsum (f := fun n => ((cutList s t v.duo c).out n).elim 0
    fun p => S41.len 2 a p.2) k
  simpa only [S41.chainLen, hp, Option.elim_some] using hl

lemma outer_row {x : Duo} {s : Side} {σ : List ℕ} {v : Node}
    (hG : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hσ : σ ≠ []) (hb : bead s x σ = some v) :
    S42.outer ((nestLens s x).row σ) =
      S41.chainLen 2 s (cutList s.opp s.opp v.duo (nodeLine s σ.length v.duo.2)).out := by
  apply tsum_congr
  intro k
  have hc : bead s x (k :: σ) = v.piece s.opp s.opp (nodeLine s σ.length v.duo.2) k := by
    simp only [bead, hb, Option.bind_some, hσ, ite_false]
  simp only [S42.Nest.row, nestLens, List.cons_ne_self, List.cons_ne_nil, ite_false, hc, Node.piece]
  cases hp : (cutList s.opp s.opp v.duo (nodeLine s σ.length v.duo.2)).out k with
  | none => simp
  | some p =>
    let w : Node := ⟨p.1, (p.2, S41.psiIn
      ((cutList s.opp s.opp v.duo (nodeLine s σ.length v.duo.2)).piece k) v.duo.2),
      v.chart ∘ ((cutList s.opp s.opp v.duo (nodeLine s σ.length v.duo.2)).piece k).F⟩
    have hg := hG s (k :: σ) w (hc.trans (by simp [Node.piece, hp, w]))
    simpa using ENNReal.ofReal_toReal (hg.lens s).2.ne

lemma cell_perimeter_le {x : Duo} {s : Side} {σ : List ℕ} {u : Node}
    (hG : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : S42.Fills (nestLens s x)) (hu : cell s x σ = some u) :
    S49.wholeLen u.duo ≤ ENNReal.ofReal
      ((cellLens s (nestLens s x) σ).1 + (cellLens s (nestLens s x) σ).2) := by
  have hσ := P469.cell_nonempty_address hu
  have hn : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.1 h)
  have hu' := hu
  simp only [cell, hσ, ite_false] at hu'
  obtain ⟨v, hv, hu'⟩ := Option.bind_eq_some_iff.1 hu'
  have hg := hG s σ v hv
  split_ifs at hu' with H
  · let c := nodeLine s σ.length v.duo.2
    let d : Side → CutData := fun a => cutList a s.opp v.duo c
    have hd : S41.IsCut 2 (S41.Cut.raw (v.duo.1, c)) d := by
      intro a
      by_cases ha : a = s
      · subst a; exact cutList_of hg.old
      · have ha' : a = s.opp := by cases a <;> cases s <;> simp_all [Side.opp]
        subst a
        exact cutList_of (hg.trunk hn)
    obtain ⟨ht, hs⟩ := P291.Cut_totals_of (v.duo.1, c) d hg.cut hd
    have h1 := (piece_len_le hu' s).trans_eq (ht s)
    have he : S41.chainLen 2 s.opp (d s).out = S41.chainLen 2 s (d s.opp).out := by
      cases s
      · exact hs
      · exact hs.symm
    have h2 := (piece_len_le hu' s.opp).trans_eq he
    have ho := outer_row hG hσ hv
    rw [← ho] at h2
    have hp : nestLens s x σ = some (v.label,
        ((S41.len 2 s v.duo.1).toReal, (S41.len 2 s.opp v.duo.1).toReal)) := by
      simp [nestLens, hσ, hv]
    rw [P469.cellLens_sum, hp]
    simp only [Option.map_some, Option.getD_some]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hg.lens s).2.ne,
      ENNReal.ofReal_toReal (hF.outer σ _ hp).ne]
    have hw : S49.wholeLen u.duo = S41.len 2 s u.duo.1 + S41.len 2 s.opp u.duo.1 := by
      cases s <;> simp [S49.wholeLen, Side.opp, add_comm]
    rw [hw]
    exact add_le_add h1 h2

theorem zeroSquares_le_oddSquares {x : Duo}
    (hG : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : ∀ s, S42.Fills (nestLens s x)) :
    S49.zeroSquares x ≤ ∑' j, oddSquare (fun s => nestLens s x) j := by
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases he : Even j.2.length
  · simp [oddSquare, he]
  · simp only [oddSquare, he, ite_false]
    cases hc : cell j.1 x j.2 with
    | none => simp
    | some u =>
      obtain ⟨p, hp⟩ := P469.cell_nest_some hc
      simp only [hp, Option.elim_some]
      exact pow_le_pow_left₀ bot_le (cell_perimeter_le hG (hF j.1) hc) 2

end CriticalFK.P608

#print axioms CriticalFK.P608.zeroSquares_aemeasurable
#print axioms CriticalFK.P608.zeroSquares_le_oddSquares
