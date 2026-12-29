import CriticalFK.P469BankRead
import MoT.S15B2E

/-! Changing the chart of one side of a good critical cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 MoT.S13V MoT.S15B2

def dilSide (a : ℝ) (d : Side → CutData) (s : Side) : Side → CutData :=
  Function.update d s (dilList 2 a (d s))

theorem dilSide_same (a : ℝ) (d : Side → CutData) (s : Side) :
    dilSide a d s s = dilList 2 a (d s) := by simp [dilSide]

theorem dilSide_opp (a : ℝ) (d : Side → CutData) (s : Side) :
    dilSide a d s s.opp = d s.opp := by cases s <;> simp [dilSide, Side.opp]

theorem dilSide_cut {p : Cut} {d : Side → CutData} {a : ℝ}
    (ha : 0 < a) (hd : IsCut 2 p.raw d) (s : Side) :
    IsCut 2 p.raw (dilSide a d s) := by
  intro t
  by_cases ht : t = s
  · subst t
    rw [dilSide_same]
    exact dil_of ha (hd s)
  · simpa [dilSide, ht] using hd t

theorem goodCut_trunk_eq {p : Cut} {d : Side → CutData}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (s : Side) :
    chainLen 2 s.opp (d s).out = chainLen 2 s (d s.opp).out := by
  have h := P291.trunk_total (goodCut_lst hg hd) (hg.2.2.2 d hd).2.seam
  cases s
  · exact h
  · exact h.symm

theorem goodCut_dil_clocks {p : Cut} {d : Side → CutData} {a : ℝ}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (ha : 0 < a)
    (hF : ∀ s, chainLen 2 s.opp (d s).out < ⊤) (s : Side) :
    EqOn (seamClock (dilList 2 a (d s)) s) (seamClock (d s) s) (Icc 0 1) := by
  let d' := dilSide a d s
  have hd' : IsCut 2 p.raw d' := dilSide_cut ha hd s
  have hf' : ∀ t, chainLen 2 t.opp (d' t).out < ⊤ := by
    have hs : chainLen 2 s.opp (d' s).out < ⊤ := by
      rw [goodCut_trunk_eq hg hd' s]
      have he : s.opp.opp = s := by cases s <;> rfl
      simpa only [d', dilSide_opp, he] using hF s.opp
    intro t
    rcases P291.side_or t s with ht | ht
    · simpa only [ht] using hs
    · rw [ht]
      simpa only [d', dilSide_opp] using hF s.opp
  have H := (goodCut_clocks hg hd (hF .left)).2
  have H' := (goodCut_clocks hg hd' (hf' .left)).2
  intro t ht
  cases s with
  | left =>
    have hh := (H' ht).trans (H ht).symm
    simpa [d', dilSide, Side.select] using hh
  | right =>
    have hh := (H' ht).symm.trans (H ht)
    simpa [d', dilSide, Side.select] using hh

theorem goodCut_chainPos_finite {p : Cut} {d : Side → CutData}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (s : Side) {k : ℕ} {r : ℝ}
    (hk : ((d s).out k).isSome) (hr : 0 < r) :
    chainPos 2 (d s).out s.opp k r < ⊤ := by
  have h := (hg.2.2.2 d hd).2.seam
  cases s
  · exact h.1 k r hk hr
  · exact h.2.1 k r hk hr

theorem inner_bank_dil_Ioc {p : Cut} {d : Side → CutData} {a : ℝ}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (ha : 0 < a)
    (hF : ∀ s, chainLen 2 s.opp (d s).out < ⊤) (s : Side) {k : ℕ}
    (hk : ((d s).out k).isSome) {r : ℝ} (hr : 0 < r) :
    bank 2 (chg 2 hWin (mulChart a) (fieldAt (d s).out k)) s.opp (Ioc 0 r) =
      bank 2 (fieldAt (d s).out k) s.opp (Ioc 0 (a * r)) := by
  let d' := dilSide a d s
  have hd' : IsCut 2 p.raw d' := dilSide_cut ha hd s
  have hk' : ((d' s).out k).isSome := by
    rw [show d' s = dilList 2 a (d s) from dilSide_same a d s]
    exact dil_some.2 hk
  have hl := goodCut_lst hg hd s
  have hl' := goodCut_lst hg hd' s
  have hc := goodCut_dil_clocks hg hd ha hF s
  have htime := Ioo_subset_Icc_self (P291.runs_time (hl.piece k hk) (mul_pos ha hr))
  have hstart := times (hl.piece k hk) s.opp
  have hA : seamClock (d' s) s (((d' s).piece k).a s.opp) =
      seamClock (d s) s (((d s).piece k).a s.opp) := by
    simpa only [d', dilSide_same, dilList, S12E1.dil] using
      hc ⟨hstart.1, hstart.2.1.le.trans hstart.2.2⟩
  rw [seamClock_start hl' hk', seamClock_start hl hk] at hA
  have hC : seamClock (d' s) s (((d' s).piece k).u s.opp r) =
      seamClock (d s) s (((d s).piece k).u s.opp (a * r)) := by
    simpa only [d', dilSide_same, dilList, S12E1.dil] using hc htime
  rw [seamClock_bank hl' (fun m hm => (goodCut_diffuse hg hd' s hm s.opp).1) hk' hr,
    seamClock_bank hl (fun m hm => (goodCut_diffuse hg hd s hm s.opp).1) hk (mul_pos ha hr),
    chainPos_toReal (goodCut_chainPos_finite hg hd' s hk' hr),
    chainPos_toReal (goodCut_chainPos_finite hg hd s hk (mul_pos ha hr)), hA] at hC
  have he := add_left_cancel hC
  have f1 : bank 2 (fieldAt (d' s).out k) s.opp (Ioc 0 r) < ⊤ :=
    (le_add_left le_rfl).trans_lt (goodCut_chainPos_finite hg hd' s hk' hr)
  have f2 : bank 2 (fieldAt (d s).out k) s.opp (Ioc 0 (a * r)) < ⊤ :=
    (le_add_left le_rfl).trans_lt (goodCut_chainPos_finite hg hd s hk (mul_pos ha hr))
  have he' := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_toReal f1.ne, ENNReal.ofReal_toReal f2.ne] at he'
  simpa only [d', dilSide_same, dil_field hk] using he'

theorem outerImage_dil_Ioc (F : SphereMap) (s : Side) {a : ℝ}
    (ha : 0 < a) (r : ℝ) :
    Anc.outerImage (F ∘ dilation a) s (Ioc 0 r) =
      Anc.outerImage F s (Ioc 0 (a * r)) := by
  ext y
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨a * x, ⟨mul_pos ha hx.1, mul_le_mul_of_nonneg_left hx.2 ha.le⟩, ?_⟩
    simpa only [Function.comp_apply, S12E1.dil_real, mul_left_comm a s.sign] using he
  · rintro ⟨x, hx, he⟩
    refine ⟨x / a, ⟨div_pos hx.1 ha, (div_le_iff₀ ha).2 (by simpa [mul_comm] using hx.2)⟩, ?_⟩
    simpa only [Function.comp_apply, S12E1.dil_real, mul_left_comm a s.sign,
      mul_div_cancel₀ _ ha.ne'] using he

theorem outer_bank_dil_Ioc {p : Cut} {d : Side → CutData} {a : ℝ}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (ha : 0 < a)
    (s : Side) {k : ℕ} (hk : ((d s).out k).isSome) (r : ℝ) :
    bank 2 (chg 2 hWin (mulChart a) (fieldAt (d s).out k)) s (Ioc 0 r) =
      bank 2 (fieldAt (d s).out k) s (Ioc 0 (a * r)) := by
  let d' := dilSide a d s
  have hd' : IsCut 2 p.raw d' := dilSide_cut ha hd s
  obtain ⟨⟨l, g⟩, he⟩ := Option.isSome_iff_exists.1 hk
  have he' : (d' s).out k = some (l, chg 2 hWin (mulChart a) g) := by
    simp only [d', dilSide_same, dilList, he, Option.map_some]
  have hk' : ((d' s).out k).isSome := by simp [he']
  have h1 := (hg.2.2.2 d hd).2.outer s k l g he 0 p.1 (fun _ => p.2)
    (by rw [(goodCut_lst hg hd s).idx k hk]; exact P291.raw_zero p)
    (Ioc 0 (a * r)) (fun _ hx => hx.1) measurableSet_Ioc
  have h2 := (hg.2.2.2 d' hd').2.outer s k l _ he' 0 p.1 (fun _ => p.2)
    (by rw [(goodCut_lst hg hd' s).idx k hk']; exact P291.raw_zero p)
    (Ioc 0 r) (fun _ hx => hx.1) measurableSet_Ioc
  rw [fieldAt_eq he, h1, h2]
  congr 1
  simpa only [d', dilSide_same, dilList, S12E1.dil] using
    outerImage_dil_Ioc ((d s).piece k).F s ha r

end CriticalFK.P469

#print axioms CriticalFK.P469.inner_bank_dil_Ioc
