import CriticalFK.P470Corner
import CriticalFK.P230Law
import CriticalFK.P230Main
import CriticalFK.P101DiskLaw
import CriticalFK.S44Splits
import CriticalFK.P470Full

/-! P470: multiplication of all lengths by a factor: cuts, jumps, kernels. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open S07 S44 P230
open S05 (MarkedD Geometry PinchDisk rawCut pinchRun pinchChild incomingPrime duration parentTrace quantumClock componentChart bornRegion pulledDisk
  rationalPoint jumpPayload cutAt K J)

/-- The factor on a rooted disk. -/
def reD (a : ℝ) (S : S05.D) : S05.D := (resc a S.1, S.2)

theorem measurable_reD (a : ℝ) : Measurable (reD a) := ((P230.measurable_resc a).comp measurable_fst).prodMk measurable_snd

variable {a : ℝ} {d d' : MarkedD} {g : Geometry}

/-- The cuts of the scaled disk. -/
theorem child_scale (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (hk : Key d g) {n : ℕ} {c : PinchDisk S05.D}
    (hc : (pinchRun 2 d g).offspring n = some c) :
    ∃ c', (pinchRun 2 d' g).offspring n = some c' ∧ c'.time = fac a * c.time ∧ c'.side = c.side ∧ c'.positive = c.positive ∧
      c'.disk = reD a c.disk ∧ c'.perimeter = fac a * c.perimeter := by
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some c at hc
  obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨h1, h2, h0⟩ := P100.raw_iff.1 hc₀
  obtain ⟨c', k1, k2, k3, k4, k5⟩ := h.raw hc₀
  obtain ⟨-, -, k0⟩ := P100.raw_iff.1 k1
  have hf := P100.Cht.conf (h1.chart hd hg) h1.sub
  have e3 := (h.geom g).2.2.1
  have hD : c'.disk.1 = resc a c₀.disk.1 := by
    rw [k0, h0]
    show pulledDisk 2 d'.1.1 (componentChart (bornRegion d' g _)) = _
    rw [e3]; exact h.pulled hf
  have hr : c'.root = c₀.root := by
    rw [k0, h0]
    show parentTrace d' g (S05.birthTime d' g _).toNNReal = parentTrace d g (S05.birthTime d g _).toNNReal
    rw [h.trace, (h.geom g).2.1]
  have hp : incomingPrime d' g c' = incomingPrime d g c₀ := by
    have : S05.incomingTimes d' g c' = S05.incomingTimes d g c₀ := by
      unfold S05.incomingTimes; rw [h.trace, k2, k5, hr]
    unfold incomingPrime
    rw [this, h.trace, k2, k5]
  refine ⟨pinchChild 2 d' g c', ?_, ?_, k3, k4, Prod.ext hD hp, ?_⟩
  · show (rawCut 2 d' g n).map _ = _
    rw [k1]; rfl
  · show (quantumClock 2 d' g c'.time).toNNReal = fac a * (quantumClock 2 d g c₀.time).toNNReal
    rw [k2, h.clock hd hg hk, Real.toNNReal_mul (NNReal.coe_nonneg _), Real.toNNReal_coe]
  · show c'.perimeter = _ * c₀.perimeter
    have e1 : ∀ {d : MarkedD} {n : ℕ} {c : PinchDisk S05.D}, rawCut 2 d g n = some c → c.perimeter = ((c.disk.1.2.2 : Measure ℂ) univ).toReal := by
      intro d n c hc
      obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hc
      rfl
    rw [e1 k1, e1 hc₀, hD, resc_mass, fac_coe]

theorem payload_find {e : S05.E} {q : ℝ≥0 × Bool} (G : S05.D → ℝ≥0∞) :
    (∀ (H : ∃ n c, e.offspring n = some c ∧ c.time = q.1 ∧ c.side = q.2), ∃ c, e.offspring (Nat.find H) = some c ∧ jumpPayload e q G = G c.disk) ∧
      ((¬ ∃ n c, e.offspring n = some c ∧ c.time = q.1 ∧ c.side = q.2) → jumpPayload e q G = 0) := by
  constructor
  · intro H
    obtain ⟨c, h1, -⟩ := Nat.find_spec H
    refine ⟨c, h1, ?_⟩
    unfold jumpPayload cutAt
    rw [dite_eq_left H, h1]
  · intro H
    unfold jumpPayload cutAt
    rw [dite_eq_right H]

/-- The jump disk of the scaled disk. -/
theorem payload_scale (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (hk : Key d g) (t : ℝ≥0) (i : Bool) (G : S05.D → ℝ≥0∞) :
    jumpPayload (pinchRun 2 d' g) (fac a * t, i) G = jumpPayload (pinchRun 2 d g) (t, i) fun S => G (reD a S) := by
  have hb := fac_pos a
  have hiff : ∀ n, (∃ c, (pinchRun 2 d' g).offspring n = some c ∧ c.time = fac a * t ∧ c.side = i) ↔
      ∃ c, (pinchRun 2 d g).offspring n = some c ∧ c.time = t ∧ c.side = i := by
    intro n
    constructor
    · rintro ⟨c', h1, h2, h3⟩
      have hR := h.run hd hg hk
      obtain ⟨c, k1, k2, k3, -⟩ := hR.offspring' n c' h1
      exact ⟨c, k1, mul_left_cancel₀ hb.ne' (k2.symm.trans h2), k3.symm.trans h3⟩
    · rintro ⟨c, h1, h2, h3⟩
      obtain ⟨c', k1, k2, k3, -⟩ := child_scale h hd hg hk h1
      exact ⟨c', k1, by rw [k2, h2], k3.trans h3⟩
  by_cases H : ∃ n c, (pinchRun 2 d g).offspring n = some c ∧ c.time = t ∧ c.side = i
  · have H' : ∃ n c, (pinchRun 2 d' g).offspring n = some c ∧ c.time = fac a * t ∧ c.side = i := by simpa only [hiff] using H
    obtain ⟨c, h1, h2⟩ := (payload_find (q := (t, i)) fun S => G (reD a S)).1 H
    obtain ⟨c', h1', h2'⟩ := (payload_find (q := (fac a * t, i)) G).1 H'
    have hn : Nat.find H' = Nat.find H := Nat.find_congr' fun {n} => hiff n
    rw [h2, h2']
    obtain ⟨c'', k1, -, -, -, k2, -⟩ := child_scale h hd hg hk h1
    rw [hn, k1] at h1'
    rw [← Option.some.inj h1', k2]
  · have H' : ¬ ∃ n c, (pinchRun 2 d' g).offspring n = some c ∧ c.time = fac a * t ∧ c.side = i := by simpa only [hiff] using H
    rw [(payload_find (q := (t, i)) _).2 H, (payload_find (q := (fac a * t, i)) _).2 H']

end CriticalFK.P470
