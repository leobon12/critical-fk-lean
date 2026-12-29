import CriticalFK.P469Seam
import CriticalFK.P291Totals

/-! Matching the critical clocks from the two banks of a cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 MoT.S13V

variable {p : Cut} {d : Side → CutData}

theorem offBoth_closure (hc : IGBlueprint.Lib.N5_3Fin.Good p.2)
    (h0 : volume p.2.realTrace = 0) :
    Icc (0 : ℝ) 1 ⊆ closure {v | ∀ s, v ∈ Off s p.2} := by
  have h : Ioo (0 : ℝ) 1 ⊆ closure {v | ∀ s, v ∈ Off s p.2} := by
    intro v hv
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ha : max 0 (v - ε) < v := max_lt hv.1 (sub_lt_self _ hε)
    have hb : v < min 1 (v + ε) := lt_min hv.2 (lt_add_of_pos_right _ hε)
    obtain ⟨u, hu, hu'⟩ := off_both hc h0 (le_max_left _ _) (ha.trans hb) (min_le_left _ _)
    refine ⟨u, hu', ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hu.1, hu.2, le_max_right (0 : ℝ) (v - ε), min_le_right (1 : ℝ) (v + ε)]
  have hh := closure_mono h
  simpa only [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num), closure_closure] using hh

theorem timeMass_common (hl : ∀ s, P291.Lst p s (d s))
    (hs : SeamMatched 2 (d .left) .right (d .right) .left)
    {v : ℝ} (hv : ∀ s, v ∈ Off s p.2) :
    P291.tm (d .left) .left (Iic v) = P291.tm (d .right) .right (Iic v) := by
  have hz : (p.raw 0).isSome := by rw [P291.raw_zero]; rfl
  obtain ⟨m, x, hm, h1, hx, e1⟩ := (hl .left).list.at hz (t := v)
    (by rw [(P291.raw_crv p hz).2]; exact hv .left)
  obtain ⟨m', y, hm', h2, hy, e2⟩ := (hl .right).list.at hz (t := v)
    (by rw [(P291.raw_crv p hz).2]; exact hv .right)
  have h3 := (hs.2.2 m m' x y hm hm' hx hy).1 ⟨h1.trans h2.symm, e1.trans e2.symm⟩
  have h4 := (hl .left).pos_eq hm hx
  have h5 := (hl .right).pos_eq hm' hy
  rw [e1] at h4
  rw [e2] at h5
  exact h4.symm.trans (h3.trans h5)

/-- Equal bank positions imply equality of the continuous clocks at every time. -/
theorem seamClock_eq (hl : ∀ s, P291.Lst p s (d s))
    (hs : SeamMatched 2 (d .left) .right (d .right) .left)
    (hD : ∀ s m, ((d s).out m).isSome → ∀ x,
      bank 2 (fieldAt (d s).out m) s.opp {x} = 0)
    (hF : chainLen 2 .right (d .left).out < ⊤) :
    EqOn (seamClock (d .left) .left) (seamClock (d .right) .right) (Icc 0 1) := by
  have hr : chainLen 2 .left (d .right).out < ⊤ := P291.trunk_total hl hs ▸ hF
  have he : EqOn (seamClock (d .left) .left) (seamClock (d .right) .right)
      {v | ∀ s, v ∈ Off s p.2} := by
    intro v hv
    unfold seamClock
    rw [← timeMass_Iic (hl .left) (hD .left), ← timeMass_Iic (hl .right) (hD .right),
      timeMass_common hl hs hv]
  exact he.of_subset_closure
    (seamClock_continuous (hl .left) (hD .left) hF)
    (seamClock_continuous (hl .right) (hD .right) hr)
    (fun v hv => Ioo_subset_Icc_self (hv .left).1)
    (offBoth_closure (hl .left).good (hl .left).null)

/-- All the clock properties supplied by a good critical cut with finite trunk length. -/
theorem goodCut_clocks (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d)
    (hF : chainLen 2 .right (d .left).out < ⊤) :
    (∀ s, ContinuousOn (seamClock (d s) s) (Icc 0 1) ∧
      StrictMonoOn (seamClock (d s) s) (Icc 0 1) ∧
      seamClock (d s) s 0 = 0 ∧ seamClock (d s) s 1 = (chainLen 2 s.opp (d s).out).toReal) ∧
    EqOn (seamClock (d .left) .left) (seamClock (d .right) .right) (Icc 0 1) := by
  obtain ⟨h1, h2, -, h3⟩ := hg
  obtain ⟨-, hM⟩ := h3 d hd
  have hl : ∀ s, P291.Lst p s (d s) := fun s =>
    P291.lst ⟨h1, h2⟩ (hM.null 0 0 p.1 _ (P291.raw_zero p)) (hd s)
  have hD : ∀ s m, ((d s).out m).isSome → ∀ t,
      diffuseSupport (Ioi 0) (bank 2 (fieldAt (d s).out m) t) := by
    intro s m hm t
    obtain ⟨⟨l, g⟩, he⟩ := Option.isSome_iff_exists.1 hm
    rw [fieldAt_eq he]
    exact hM.diffuse s m l g he t
  have hf : ∀ s, chainLen 2 s.opp (d s).out < ⊤ := by
    intro s
    cases s with
    | left => exact hF
    | right => exact P291.trunk_total hl hM.seam ▸ hF
  refine ⟨fun s => ⟨seamClock_continuous (hl s) (fun m hm => (hD s m hm s.opp).1) (hf s),
    seamClock_strictMono (hl s) (hf s)
      (fun m hm O hO hne hsub => (hD s m hm s.opp).2 O hsub hO hne),
    seamClock_zero (hl s), seamClock_one (hl s)⟩,
    seamClock_eq hl hM.seam (fun s m hm => (hD s m hm s.opp).1) hF⟩

end CriticalFK.P469

#print axioms CriticalFK.P469.goodCut_clocks
