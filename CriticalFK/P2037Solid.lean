import CriticalFK.P1904Law
import CriticalFK.P929Tours
import CriticalFK.P472Source

/-! P2037, part 2: everything which is used of the branches of a fresh disk (`Solid`, `Fan`), almost surely (`fan_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open S05 (rawCut quantumClock completeAt duration)
open S07 P1862
open S10 (MarkSample heightGap)

/-- One branch with its clock: the clock is continuous, returns at every cut, no two cuts have one quantum time, positive cuts are dense in time. -/
structure Solid (p : CutSample) : Prop where
  fine : P1904.Fine p
  cont : Continuous (quantumClock 2 p.1 p.2)
  back : ∀ n x, rawCut 2 p.1 p.2 n = some x → completeAt 2 p.1 p.2 (quantumClock 2 p.1 p.2 x.time).toNNReal = x.time
  one : ∀ n m x y, rawCut 2 p.1 p.2 n = some x → rawCut 2 p.1 p.2 m = some y →
    quantumClock 2 p.1 p.2 x.time = quantumClock 2 p.1 p.2 y.time → n = m
  alive : ∀ n x, rawCut 2 p.1 p.2 n = some x → 0 < quantumClock 2 p.1 p.2 x.time ∧
    ((quantumClock 2 p.1 p.2 x.time).toNNReal : ℝ≥0∞) < duration 2 p.1 p.2
  dense : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → ENNReal.ofReal t₂ ≤ duration 2 p.1 p.2 →
    ∃ n x, rawCut 2 p.1 p.2 n = some x ∧ quantumClock 2 p.1 p.2 x.time ∈ Ioo t₁ t₂
  below : ∀ s, ENNReal.ofReal (quantumClock 2 p.1 p.2 s) < duration 2 p.1 p.2
  recov : P229.PathRecovery (branchPath (cutReadout 2 p))
  key : P474.DyadicKey p.1 p.2

theorem same_clock {d : S05.MarkedD} {g g' : S05.Geometry} (e : P114.Same g g') : quantumClock 2 d g = quantumClock 2 d g' := by
  funext s; unfold S05.quantumClock; rw [P472.same_raw e]

theorem same_key {d : S05.MarkedD} {g g' : S05.Geometry} (e : P114.Same g g') (h : P474.DyadicKey d g') : P474.DyadicKey d g := by
  obtain ⟨a, b, c, e⟩ := e
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  exact h

theorem solid_mix (h5 : S44.P5_3) (hx : S44.P5_3_mixed) (hd : S44.Q13_dense) (hc : S44.Q17_clock) {σ : Measure (ℝ × ℝ)} (hσ : S44.SplitLaw σ) :
    ∀ᵐ p ∂S44.cutMix σ, Solid p := by
  filter_upwards [P472.ae_smp (P474.critMap_exists_of h5) P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new)
      (P460.Q13_meet_of P201.U6_1a_new) hd hc hσ, P1904.fine_mix h5 hx hd hc hσ, P474.cutMix_path_recovery h5 hσ] with p ⟨h, g₀, S, e⟩ hf hr
  have e1 := same_clock (d := p.1) e
  have e2 := P472.same_raw (d := p.1) e
  have e3 : ∀ t, completeAt 2 p.1 p.2 t = completeAt 2 p.1 g₀ t := fun t => by unfold S05.completeAt; rw [e1]
  have e4 : duration 2 p.1 p.2 = duration 2 p.1 g₀ := by unfold S05.duration; rw [e1]
  have hd := fun s => S.lt_dur s
  refine ⟨hf, e1 ▸ S.cont, fun n x hn => ?_, fun n m x y hn hm => ?_, fun n x hn => ?_, fun t₁ t₂ h0 h1 h2 => ?_, fun s => ?_, hr, same_key e ?_⟩
  · rw [e1, e3]; exact S.back_at (e2 ▸ hn)
  · rw [e1]; exact S.one (e2 ▸ hn) (e2 ▸ hm)
  · rw [e1, e4]
    have := S.alive (e2 ▸ hn)
    exact ⟨Real.toNNReal_pos.1 this.1, this.2⟩
  · rw [e4] at h2
    obtain ⟨n, ⟨x, hx, -⟩, h3⟩ := S.dense h0 h1 h2
    refine ⟨n, x, e2 ▸ hx, ?_⟩
    rw [e1, (P230.raw_fields hx).2.1]; exact h3
  · rw [e1, e4]; exact S.lt_dur s
  · exact P474.dyadicKey_of S.matched S.clock fun s => by
      obtain ⟨n, hn, hl⟩ := S.late s
      exact ⟨n, hn, hl⟩

/-- The branches of one disk with source and targets in one field. -/
structure Fan (m : MarkSample) (c : ℝ) (J : Fld dWin) : Prop where
  solid : ∀ j, Solid (S44.signedSample (c * heightGap) (P1904.mark j m, J))
  len : ∃ s, 0 < s ∧ S04.CircleLength (m.1.2.2 : Measure ℂ) s
  circle : ∀ j, ‖m.2.2 j‖ = 1
  inj : Function.Injective m.2.2
  fork : ∀ j i, m.2.2 j ≠ m.2.2 i → P474.ForkAtMarks (c * heightGap) (m.2.1, m.2.2 j, m.2.2 i) J
  tour : ∀ j, ∃ K, S44.IsTour K (S44.geo (c * heightGap) m.2.1 (m.2.2 j) J)

theorem fan_ae (h5 : S44.P5_3) (hx : S44.P5_3_mixed) (hd : S44.Q13_dense) (hc : S44.Q17_clock) (hf : S44.Q13_fork) : OnFresh Fan := by
  intro P hP c
  have hL : S04.L4_4_limit := P472.limit4
  have := hP.1
  have := P475.level_prob (c * heightGap)
  have b := P1904.branches (q := fun p => Solid p ∧ ∃ s, 0 < s ∧ S04.CircleLength (p.1.1.1.2.2 : Measure ℂ) s) (fun ρ hρ h0 => by
    filter_upwards [show ∀ᵐ p ∂P1863.cutsOf ρ, Solid p from P475.ae_mixed h0 fun σ hσ => solid_mix h5 hx hd hc hσ,
      P1863.ae_fair h5 (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) hd hc ρ hρ h0] with p a b using ⟨a, b.disk.ok.len⟩) P hP c
  have ho := (ordinary hL hP).2
  have t : ∀ᵐ w ∂P.prod (S44.levelLaw (c * heightGap)), ∀ j, S44.IsTour (S44.chordField (c * heightGap) w.1.2.1 (w.1.2.2 j) w.2)
      (S44.geo (c * heightGap) w.1.2.1 (w.1.2.2 j) w.2) := ae_all_iff.2 fun j =>
    P929.random_tour h5 P463.Q13_transport_of P (c * heightGap) (X := fun m : MarkSample => m.2.1) (Y := fun m => m.2.2 j)
      measurable_snd.fst ((measurable_pi_apply j).comp measurable_snd.snd) (ho.mono fun m hm => P212.ordinary_marks hm j)
  filter_upwards [b, P1904.forks hf hL P hP c, Measure.quasiMeasurePreserving_fst.ae ho, t] with w b f o t
  exact ⟨fun j => (b j).1, (b 0).2, f.1, fun a b h => o.2.1 (congrArg pt h), f.2, fun j => ⟨_, t j⟩⟩

end CriticalFK.P2037
