import CriticalFK.P469Outer
import CriticalFK.P469CellLengths

/-! Reading the original trunk clock on the bank of every nested bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13V

theorem goodCut_lst {p : Cut} {d : Side → CutData}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (s : Side) : P291.Lst p s (d s) :=
  P291.lst ⟨hg.1, hg.2.1⟩
    ((hg.2.2.2 d hd).2.null 0 0 p.1 _ (P291.raw_zero p)) (hd s)

theorem goodCut_diffuse {p : Cut} {d : Side → CutData}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (s : Side) {k : ℕ}
    (hk : ((d s).out k).isSome) (t : Side) :
    diffuseSupport (Ioi 0) (bank 2 (fieldAt (d s).out k) t) := by
  obtain ⟨⟨l, g⟩, he⟩ := Option.isSome_iff_exists.1 hk
  rw [fieldAt_eq he]
  exact (hg.2.2.2 d hd).2.diffuse s k l g he t

theorem goodCut_outer_pos {p : Cut} {d : Side → CutData}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (s : Side) {k : ℕ} {x y : ℝ}
    (hk : ((d s).out k).isSome) (hx : 0 < x)
    (he : ((d s).piece k).F (realPt (s.sign * x)) = realPt (s.sign * y)) :
    chainPos 2 (d s).out s k x = bank 2 p.1 s (Ioc 0 y) := by
  have hM := (hg.2.2.2 d hd).2
  have hL := goodCut_lst hg hd s
  refine critical_outer_pos (hd s) hL (hM.contact 0 0 p.1 _ (P291.raw_zero p)).1 ?_ hk hx he
  intro j hj B hB hm
  obtain ⟨⟨l, g⟩, he'⟩ := Option.isSome_iff_exists.1 hj
  rw [fieldAt_eq he']
  exact hM.outer s j l g he' 0 p.1 _
    (by rw [hL.idx j hj]; exact P291.raw_zero p) B hB hm

theorem bank_finite {h : HField} {s : Side} (hf : len 2 s h < ⊤) (B : Set ℝ) :
    bank 2 h s B < ⊤ := by
  rw [P291.len_bank] at hf
  exact (measure_mono (subset_univ B)).trans_lt hf

theorem chainPos_toReal {r : RawChain HField} {s : Side} {k : ℕ} {x : ℝ}
    (hf : chainPos 2 r s k x < ⊤) :
    (chainPos 2 r s k x).toReal =
      (chainStart 2 r s k).toReal + (bank 2 (fieldAt r k) s (Ioc 0 x)).toReal := by
  exact ENNReal.toReal_add
    ((le_add_right le_rfl).trans_lt hf).ne ((le_add_left le_rfl).trans_lt hf).ne

/-- The bank parameter of a bead has the advertised position on the initial trunk. -/
def BankReading (s : Side) (x : Duo) (σ : List ℕ) (v : Node) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ t ∈ Icc (0 : ℝ) 1,
    (line x.2).run t = v.chart (realPt (s.opp.sign * r)) ∧
      seamClock (initialList s x) s t =
        (nestLens s x).start σ + (bank 2 v.duo.1 s.opp (Ioc 0 r)).toReal

theorem initial_bank_reading {x : Duo} {s : Side} {k : ℕ} {v : Node}
    (h : ∀ s, GoodNode s 0 ⟨0, x, id⟩)
    (hC : S42.Canonical (nestLens s x)) (hF : trunkLen s x < ⊤)
    (hb : bead s x [k] = some v) : BankReading s x [k] v := by
  rw [bead_single] at hb
  obtain ⟨⟨l, g⟩, he, hv⟩ := Option.map_eq_some_iff.1 hb
  subst v
  have hk : ((initialList s x).out k).isSome := by simp [he]
  have hL := initialList_lst h s
  have hg : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (h s).cut
  have hd := (initialList_spec h).1
  have hN : nestLens s x [k] = some (l, ((len 2 s g).toReal, (len 2 s.opp g).toReal)) := by
    simp [nestLens, bead_single, he]
  have hl : (chainStart 2 (initialList s x).out s.opp k).toReal =
      (nestLens s x).start [k] := by
    rw [← seamClock_start hL hk, initial_start h hC hk]
  intro r hr
  refine ⟨_, Ioo_subset_Icc_self (P291.runs_time (hL.piece k hk) hr),
    ((runs_in (hL.piece k hk)).2.2.2.2.2.2 r hr).symm, ?_⟩
  have hfin : chainPos 2 (initialList s x).out s.opp k r < ⊤ := by
    have hs := (hg.2.2.2 _ hd).2.seam
    cases s
    · exact hs.1 k r hk hr
    · exact hs.2.1 k r hk hr
  rw [seamClock_bank hL
    (fun m hm => (goodCut_diffuse hg hd s hm s.opp).1) hk hr,
    chainPos_toReal hfin, hl, fieldAt_eq he]

theorem child_bank_reading {x : Duo} {s : Side} {σ : List ℕ} {k : ℕ} {v w : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v)
    (hw : bead s x (k :: σ) = some w)
    (hG : GoodNode s σ.length v) (hC : S42.Canonical (nestLens s x))
    (hR : BankReading s x σ v) : BankReading s x (k :: σ) w := by
  have hn : σ.length ≠ 0 := by simpa using hσ
  let d := nodeLists s σ.length v
  have hd : IsCut 2 (Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2)) d :=
    (nodeLists_spec hG hn).1
  have hp : v.piece s.opp s.opp (nodeLine s σ.length v.duo.2) k = some w := by
    simpa [bead, hb, hσ] using hw
  change ((d s.opp).out k).map _ = some w at hp
  obtain ⟨⟨l, g⟩, he, hw'⟩ := Option.map_eq_some_iff.1 hp
  subst w
  have hk : ((d s.opp).out k).isSome := by simp [he]
  have hN : nestLens s x (k :: σ) =
      some (l, ((len 2 s g).toReal, (len 2 s.opp g).toReal)) := by
    simp [nestLens, hw]
  have hl : (chainStart 2 (d s.opp).out s.opp k).toReal =
      S42.trunkBefore ((nestLens s x).row σ) k := by
    rw [← ((nodeLists_spec hG hn).2 s.opp k hk).2.1]
    have hlabel : lab (d s.opp).out k = l := by simp [lab, he]
    rw [hlabel]
    exact (hC.2 σ k _ hN).1
  have hL := goodCut_lst hG.cut hd s.opp
  obtain ⟨G, hGp, -, -, hGe⟩ := S13O.outer_ray (hL.piece k hk)
  intro r hr
  obtain ⟨t, ht, ht', htC⟩ := hR (G r) (hGp r hr)
  refine ⟨t, ht, ?_, ?_⟩
  · dsimp only [Function.comp_apply]
    change (line x.2).run t =
      v.chart (((d s.opp).piece k).F (realPt (s.opp.sign * r)))
    rw [hGe r hr]
    exact ht'
  · have heq := goodCut_outer_pos hG.cut hd s.opp hk hr (hGe r hr)
    have hfin : chainPos 2 (d s.opp).out s.opp k r < ⊤ :=
      heq ▸ bank_finite (hG.lens s.opp).2 _
    rw [htC, ← heq, chainPos_toReal hfin, hl, fieldAt_eq he, S42.Nest.start]
    exact (add_assoc _ _ _).symm

theorem bead_bank_reading {x : Duo} {s : Side}
    (hG : ∀ t σ v, bead t x σ = some v → GoodNode t σ.length v)
    (hC : S42.Canonical (nestLens s x)) (hF : trunkLen s x < ⊤) :
    ∀ σ, σ ≠ [] → ∀ v, bead s x σ = some v → BankReading s x σ v := by
  intro σ
  induction σ with
  | nil => simp
  | cons k σ ih =>
    intro _ w hw
    by_cases hσ : σ = []
    · subst σ
      exact initial_bank_reading (fun t => hG t [] _ rfl) hC hF hw
    · cases hb : bead s x σ with
      | none => simp [bead, hb] at hw
      | some v =>
        exact child_bank_reading hσ hb hw (hG s σ v hb) hC (ih hσ v hb)

end CriticalFK.P469

#print axioms CriticalFK.P469.bead_bank_reading
