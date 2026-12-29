import CriticalFK.P469BankEnds

/-! The single piece on the old side retains both marks of its bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13V

theorem single_piece_interval {p : Cut} {s : Side} {d : CutData} {k : ℕ}
    (hL : P291.Lst p s d) (hk : (d.out k).isSome)
    (hu : ∀ j, (d.out j).isSome → j = k) :
    (d.piece k).a s.opp = 0 ∧ (d.piece k).b s.opp = 1 := by
  have ht := times (hL.piece k hk) s.opp
  have h0 : (p.raw 0).isSome := by rw [P291.raw_zero]; rfl
  have hm : ∀ t ∈ Off s p.2,
      t ∈ Ioo ((d.piece k).a s.opp) ((d.piece k).b s.opp) := by
    intro t ht
    obtain ⟨j, y, hj, -, hy, he⟩ := hL.list.at h0 (t := t)
      (by rw [(P291.raw_crv p h0).2]; exact ht)
    have hh := hL.mem hj hy
    rw [he, hu j hj] at hh
    exact hh
  constructor
  · apply le_antisymm _ ht.1
    by_contra! ha
    obtain ⟨t, ht', hf⟩ := off_dense hL.good hL.null s (le_refl 0) ha
      (ht.2.1.le.trans ht.2.2)
    exact (hm t hf).1.not_gt ht'.2
  · apply le_antisymm ht.2.2
    by_contra! hb
    obtain ⟨t, ht', hf⟩ := off_dense hL.good hL.null s
      (ht.1.trans ht.2.1.le) hb (le_refl 1)
    exact ht'.1.not_gt (hm t hf).2

theorem piece_marks {p : Cut} {s : Side} {d : CutData} {k : ℕ}
    (hd : MoT.S13M.Lists 2 p.raw s d) (hL : P291.Lst p s d)
    (hk : (d.out k).isSome) :
    (d.piece k).F (pt 0) = p.2.run ((d.piece k).a s.opp) ∧
      (d.piece k).F pole = p.2.run ((d.piece k).b s.opp) := by
  obtain ⟨h0, hab, h1, -, hm, hi, he⟩ := runs_in (hL.piece k hk)
  exact MoT.S16C5.marks (piece_chart_closed hd hk).1
    (Lib.N1_2.continuousOn_run p.2) hm hi h0 hab h1 he

theorem cell_chart_marks {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v) (hc : cell s x σ = some w)
    (hG : GoodNode s σ.length v) :
    w.chart (pt 0) = v.chart (pt 0) ∧ w.chart pole = v.chart pole := by
  have hn : σ.length ≠ 0 := by simpa using hσ
  obtain ⟨k, hk⟩ := cell_piece hσ hb hc
  let d := nodeLists s σ.length v
  have hd := (nodeLists_spec hG hn).1
  have hk' : ((d s).out k).isSome := piece_some_iff.1 (by simp [hk])
  have hu : ∀ j, ((d s).out j).isSome → j = k := by
    intro j hj
    exact (hG.one hn).unique (piece_some_iff.2 hj) (by simp [hk])
  have hL := goodCut_lst hG.cut hd s
  have he := piece_marks (hd s) hL hk'
  rw [(single_piece_interval hL hk' hu).1,
    (single_piece_interval hL hk' hu).2] at he
  have hz := hL.good.2.1
  have hi := hL.good.2.2.1
  change (v.duo.1, nodeLine s σ.length v.duo.2).2.run 0 = pt 0 at hz
  change (v.duo.1, nodeLine s σ.length v.duo.2).2.run 1 = pole at hi
  rw [hz, hi] at he
  unfold Node.piece at hk
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  exact ⟨congrArg v.chart he.1, congrArg v.chart he.2⟩

theorem cell_clock_ends {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v) (hc : cell s x σ = some w)
    (hG : ∀ t τ u, bead t x τ = some u → GoodNode t τ.length u)
    (hN : S42.Canonical (nestLens s x)) (hF : trunkLen .left x < ⊤)
    (hFs : trunkLen s x < ⊤) :
    (∃ t ∈ Icc (0 : ℝ) 1, (line x.2).run t = w.chart (pt 0) ∧
      seamClock (initialList s x) s t = (nestLens s x).start σ) ∧
    (∃ t ∈ Icc (0 : ℝ) 1, (line x.2).run t = w.chart pole ∧
      seamClock (initialList s x) s t =
        (nestLens s x).start σ + (len 2 s.opp v.duo.1).toReal) := by
  have hg := hG s σ v hb
  have he := cell_chart_marks hσ hb hc hg
  rw [he.1, he.2]
  exact bankReading_ends (bead_bank_reading hG hN hFs σ hσ v hb)
    (bead_chart_closed hG σ v hb).1
    ((initial_clocks (fun t => hG t [] _ rfl) hF).1 s).1 (hg.lens s.opp).2

end CriticalFK.P469

#print axioms CriticalFK.P469.cell_clock_ends
