import CriticalFK.P2005Fan
import CriticalFK.P1902Few
import CriticalFK.P1719Main
import CriticalFK.P221FanInput
import CriticalFK.P1553Defs

/-! P2005, part 4: **almost every fresh disk has all its branches good** (`fan_ae`), and so has every caller of every exploration (`fan_callers`), for every
law with `K13.IsExploration` on the class of the marked sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2005
open S07 P1862
open S10 (childDomain heightGap MarkSample)

/-- The named earlier statements which are used. -/
structure Inputs : Prop where
  cut : P1860.CutInputs
  fork : S44.Q13_fork
  line : S10.P5_7_line
  signed : S07.P5_7a
  meas : S44.CriticalReadout_measurable
  law : S44.Q17_law
  sphere : S02.CLE4SphereLaw
  walls : S10.P6_1

/-- One good disk. -/
theorem Disk.fan {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin} (Y : Disk d c x y h)
    (hr : ∀ j, P1860.NiceRun (br (d, x, y) c h j)) (hc : ∀ j, IntrinsicClock (branchPath (br (d, x, y) c h j)))
    (hf : ∀ j, Fills (S44.signedSample (c * heightGap) (P1904.mark j (d, x, y), h))) : Fan (d, x, y) c h where
  corner j := (Y.fine j).corner
  run := hr
  clock := hc
  matched j := (Y.fine j).matched
  stay i j hij := by
    obtain ⟨e, k, hk, -, hS, -⟩ := Y.stay_ex hij
    exact ⟨e, hk.1, hS⟩
  avoid i j hij t ht := Y.avoid hij ht
  early i j e k hk hn hS := Y.early hk hn hS
  inside j e k hk := Y.inside hk
  fills j O hO hne := by
    obtain ⟨n, raw, hn, z, hz, hz'⟩ := hf j O hO hne
    have ho : (br (d, x, y) c h j).exploration.offspring n =
        some (S05.pinchChild 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) raw) := by
      show (S05.rawCut 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) n).map _ = _
      rw [show S05.rawCut 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) n = some raw from hn]; rfl
    obtain ⟨a, a1, a2, -⟩ := component_of (B := br (d, x, y) c h j) (Y.fine j).matched ho
    exact ⟨(_, a), _, ⟨a1, a2⟩, z, hz, hz'⟩

/-- **Almost every fresh disk.** -/
theorem fan_ae (H : Inputs) : OnFresh Fan := by
  intro P hP c
  have hL : S04.L4_4_limit := P472.limit4
  have q2 := P460.Q13_loops_of P201.U6_1a_new
  have q3 := P460.Q13_meet_of P201.U6_1a_new
  have := hP.1
  have := P475.level_prob (c * heightGap)
  have b := P1904.branches (q := fun p => (P1904.Fine p ∧ P1860.NiceRun (cutReadout 2 p) ∧ IntrinsicClock (branchPath (cutReadout 2 p)) ∧ Fills p) ∧
      ∃ s, 0 < s ∧ S04.CircleLength (p.1.1.1.2.2 : Measure ℂ) s) (fun ρ hρ h0 => by
    filter_upwards [show ∀ᵐ p ∂P1863.cutsOf ρ, P1904.Fine p ∧ P1860.NiceRun (cutReadout 2 p) ∧ IntrinsicClock (branchPath (cutReadout 2 p)) ∧ Fills p from
        P475.ae_mixed h0 fun σ hσ => by
          filter_upwards [P1904.fine_mix H.cut.h53' H.cut.mixed H.cut.dense H.cut.clock hσ, P1860.ae_run H.cut hσ, H.cut.clock σ hσ,
            fills_mix P460.Q13_trunk_of q2 P1719.critMap hσ] with p a1 a2 a3 a4 using ⟨a1, a2.1, a3.2.2.2, a4⟩,
      P1863.ae_fair H.cut.h53' q2 q3 H.cut.dense H.cut.clock ρ hρ h0] with p a b using ⟨a, b.disk.ok.len⟩) P hP c
  have hfull := P1905.cuts_ae hL H.signed (R := fun p => ∃ H g, P114.Same p.2 g ∧ P472.Full4 H p.1 g ∧ Polarity (branchPath (cutReadout 2 (p.1, g))))
    (fun ρ hρ => by
      filter_upwards [P472.ae_full4 P1719.critMap P460.Q13_trunk_of q2 q3 H.cut.dense H.cut.clock H.meas H.law hρ, H.cut.clock ρ hρ] with p ⟨h, g, hs, E⟩ hc
      have e : cutReadout 2 p = cutReadout 2 (p.1, g) := P472.same_run hs
      have hP := hc.2.1
      rw [e] at hP
      exact ⟨h, g, hs, E, hP⟩) P hP c
  filter_upwards [fresh_ctx hL P201.U6_1a_new P201.U6_2a_full P221.L6_5_closed H.line P1719.critMap H.signed P hP c, hfull, b,
    P1904.forks H.fork hL P hP c, Measure.quasiMeasurePreserving_fst.ae (ordinary hL hP).2] with ⟨⟨d, x, y⟩, h⟩ ⟨X, _⟩ F hb hf hm
  have Y : Disk d c x y h := ⟨X, F, fun i j hij k => hij (hm.2.1 (congrArg pt k)), fun j => (hb j).1.1, hf.2, (hb 0).2⟩
  exact Y.fan (fun j => (hb j).1.2.1) (fun j => (hb j).1.2.2.1) fun j => (hb j).1.2.2.2

/-- **All callers of almost every exploration**, for every law on the class of the marked sphere. -/
theorem fan_callers (H : Inputs) {Λ : Measure K13.Input} [IsProbabilityMeasure Λ] (hΛ : K13.OnSphere Λ) {q : Kernel K13.Input K13.Data}
    (hq : K13.IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, K13.Met r.2.1 n → Fan (marks r n) (height r n) (filling r n) := by
  filter_upwards [P1902.Gap3_of H.sphere H.walls Λ q inferInstance hΛ hq, transfer P472.limit4 (fan_ae H) Λ q inferInstance hΛ hq] with r h1 h2 n hn
  obtain ⟨k, hk⟩ := h1.2 n hn
  exact h2 n hn k hk

end CriticalFK.P2005
