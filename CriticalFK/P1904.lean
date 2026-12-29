import CriticalFK.P1904Nest
import CriticalFK.P1904Cross
import CriticalFK.P1904Law
import CriticalFK.P1862Plan

/-! P1904: **`P1862.Gap5`** (nesting). If the target i stays on the negative disk which the branch j cuts off at the time t, then everything which
the branch i cuts off after t lies in this disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1904
open S07 P1862 P933
open S10 (MarkSample heightGap)

variable {m : MarkSample} {c : ℝ} {J : Fld dWin}

/-- One sample. -/
theorem nested (hy : ∀ j, ‖m.2.2 j‖ = 1) (hi : Function.Injective m.2.2)
    (hf : ∀ j i, m.2.2 j ≠ m.2.2 i → P474.ForkAtMarks (c * heightGap) (m.2.1, m.2.2 j, m.2.2 i) J)
    (hF : ∀ j, Fine (S44.signedSample (c * heightGap) (mark j m, J))) (hl : ∃ s, 0 < s ∧ S04.CircleLength (m.1.2.2 : Measure ℂ) s)
    {i j : ℕ} {e e' : ℝ≥0 × S07.Side} {k k' : S05.PinchDisk S05.D} (hk : Piece m c J j e k) (hS : Stay m c J j e i) (hlt : e.1 < e'.1)
    (hk' : Piece m c J i e' k') : S10.childDomain k' ⊆ S10.childDomain k := by
  obtain ⟨s, hs, H⟩ := hl
  have F := hF j
  have F' := hF i
  have hR : CornerRegular (branchPath (br m c J j)) := F.corner
  have hc := crossing_of hR hk.1 hS
  have hu : 0 < between m j e.2 i := (side_nonneg hR e.2 e.1).trans_lt hc.2.1
  have hne : m.2.2 j ≠ m.2.2 i := fun he => by
    obtain rfl := hi he
    rw [between_self hs H (hy j)] at hu; exact lt_irrefl _ hu
  obtain ⟨R⟩ := P980.crossingChild_exists (c := c * heightGap) (w := inp m J j) F.matched hc
  have hRk : R.ch = k := Option.some.inj (R.selected.symm.trans hk.2)
  have hrim := crossed_rim F hu hc R
  have hpt : (parentComponent (mark j m)).point (toBool e.2) (between m j e.2 i) = m.2.2 i := point_between (h := J) hs H (hy i) (hy j) hne e.2
  rw [show (parentComponent (mark j m, J).1).point (toBool e.2) (between m j e.2 i) = m.2.2 i from hpt] at hrim
  obtain ⟨n', hn', ht', -⟩ := P229.component_mem hk'.2
  obtain ⟨raw', hr', rfl⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 (mark i m) (S44.geo (c * heightGap) m.2.1 (m.2.2 i) J) n').map
    (S05.pinchChild 2 (mark i m) (S44.geo (c * heightGap) m.2.1 (m.2.2 i) J)) = some k' from hn')
  have ht : (S05.quantumClock 2 (mark j m) (S44.geo (c * heightGap) m.2.1 (m.2.2 j) J) R.raw.time).toNNReal = e.1 := by
    have := R.time_eq
    rw [R.pinched] at this; exact this
  have hq : S05.quantumClock 2 (mark j m) (S44.geo (c * heightGap) m.2.1 (m.2.2 j) J) R.raw.time <
      S05.quantumClock 2 (mark i m) (S44.geo (c * heightGap) m.2.1 (m.2.2 i) J) raw'.time := by
    by_contra hn
    have h1 := Real.toNNReal_mono (not_lt.1 hn)
    rw [ht] at h1
    exact absurd (h1.trans_lt hlt) (not_lt.2 ht'.ge)
  have h := nest (d := mark j m) (e := mark i m) rfl F.marks F'.marks F.fair F'.fair F.ends F'.ends rfl rfl (hf j i hne) F'.mono R.raw_eq hrim hr' hq
  have hch : k.chart = R.raw.chart := by rw [← hRk, R.pinched]; rfl
  show raw'.chart '' IGBlueprint.D ⊆ k.chart '' IGBlueprint.D
  rw [hch]; exact h

/-- **`P1862.Gap5`.** -/
theorem Gap5_of (h5 : CriticalFK.S44.P5_3) (hx : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock)
    (hf : CriticalFK.S44.Q13_fork) : CriticalFK.P1862.Gap5 := by
  intro P hP c
  have hL : S04.L4_4_limit := P472.limit4
  have := hP.1
  have := P475.level_prob (c * heightGap)
  have b := branches (q := fun p => Fine p ∧ ∃ s, 0 < s ∧ S04.CircleLength (p.1.1.1.2.2 : Measure ℂ) s) (fun ρ hρ h0 => by
    filter_upwards [show ∀ᵐ p ∂P1863.cutsOf ρ, Fine p from P475.ae_mixed h0 fun σ hσ => fine_mix h5 hx hd hc hσ,
      P1863.ae_fair h5 (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) hd hc ρ hρ h0] with p a b using ⟨a, b.disk.ok.len⟩) P hP c
  filter_upwards [b, forks hf hL P hP c, Measure.quasiMeasurePreserving_fst.ae (ordinary hL hP).2] with w b f o
  intro i j e e' k k' hk _ hS hlt hk'
  exact nested f.1 (fun a b h => o.2.1 (congrArg pt h)) f.2 (fun j => (b j).1) (b 0).2 hk hS hlt hk'

end CriticalFK.P1904
#print axioms CriticalFK.P1904.Gap5_of
#check (CriticalFK.P1904.Gap5_of : CriticalFK.S44.P5_3 → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock →
  CriticalFK.S44.Q13_fork → CriticalFK.P1862.Gap5)
