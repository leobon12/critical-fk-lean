import CriticalFK.P1751Sum
import CriticalFK.P1402Plan

/-! P1751. PLAN for the peeling product at fixed marks, for the repaired good event. Eight pieces, independent of each other; the assembly is complete. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1751
open I01 P1299 P1402

/-- CODE LAW. The maps with the same data as a whole chart x have the
mass z(P) * `fullMass`, z(P) being the inverse of the normalizer of `S48.mixedCode`; it converges, because the
ring kernel has a bounded total mass and k/P has a smooth limit density (P660, P1596Norm). Equality version of
P1302.Gap3 and Gap4: P1595* (tree of callers) and P1596* (from one disk to the Palm map) prove the bound from above.
`P659.pairLaw_readCode` gives the ring word and two critical disks; r₀+1 words have the same runs. A fresh
source is uniform, and so is each entry of a target list up to `poolLen` (all are fixed by `full`). Whether a map
is a whole chart is read from these data, up to a null set of seeds; private seeds are not read. -/
def Gap1 : Prop := ∃ (z : ℝ → ℝ) (z₀ : ℝ), 0 < z₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ ClassLaw z

/-- REARRANGEMENT. Two whole charts agree in the raw key, `hidden` and `npart`
iff they agree in `full`: by `NoGap` and `Linked` the pieces of a caller follow each other, their places stand in
`hidden`; slices tile their rings (P1597 `filled_of`); Y contains sources, recorded targets, bridges, outer
counts; a retained item is read from its block. The product `fullMass` is sorted into `keyPart`, `hiddenMass`,
`npMass`: geometric masses of the slices of a ring give 2^-(length+sum) of `markedWeight`; step mass = raw mass
times `stepDecorationMass`; r₀+1 is 2 * `headBias` if the head is retained. Files: P1596Words, P1598Sum, P1302Tied. -/
def Gap2 : Prop := Splits

/-- EXCHANGE OF THE NUISANCE DATA. In a whole chart whose
key is near a good scale, decorations of nuisance sweeps, runs of nuisance chunks and free terminal disks may be
replaced by any others of positive weight with balanced rings: again a chart of the same code, key and hidden data.
Glue the disks (`S48`, P659: a code of positive weight is a map), then compare the clauses of `Realized`: they read
the lengths only. The ranks of the jumps do not change, because U leaves out paths with a jump exactly at a cutoff
of the code (a closed set) and the two sides of a ring differ by at most P^(3/4); in the same way for the
signs of the interfaces. -/
def Gap3 : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
    AtKeys c P ok U fun _ j k => ∀ m, boundedChartMarks c bound m → ∀ x, Live c (P j) m x →
      rawChartKey c x (P j) m = k → ∀ n, npMass c (P j) m x n ≠ 0 → Even c (P j) n →
        ∃ y, y ∈ box c (P j) m k (hidden c (P j) m x) n

/-- NUISANCE DATA HAVE MASS ONE AND BALANCED RINGS. Decorations, runs and disks sum to 1: `P529.ReferenceDecorationNormalization_of`,
`P529.terminal_mass_sum`; the runs with given number and sum are counted by a binomial coefficient, and with the
weight r₀+1 by the next one. Near a good scale a sweep has at most C T steps with moves of size at most C P; given
one side of a ring the other one differs by more than P^(3/4) with probability at most exp(-c √P) up to a power
of P: `P1756.side_exchange`, `P1755Step`. -/
def Gap4 : Prop := OnScales fun c _ P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
    AtKeys c P ok U fun δ j k => ∀ m x, Live c (P j) m x → rawChartKey c x (P j) m = k →
      ∑' n, npMass c (P j) m x n ≤ 1 ∧
      ENNReal.ofReal (1 - δ) ≤ ∑' n, if Even c (P j) n then npMass c (P j) m x n else 0

/-- PERIMETERS FOLLOW THE SCALES. Size, last perimeter and rim of each caller, divided by P, are close to
continuous functions of the scales. The central ring is the sum of its slices, a child of a jump is a bridge
coordinate or a sum of outer counts, the last perimeter is the size plus all side changes; the
discrepancies cost at most C P^(3/4) (`KeyTypical`, tube). The function is an affine form in the first coordinates; it
is not constant by `Compilable` (`Independent`), so its zero set is a closed null set, which U leaves out; where it
is negative no chart exists and σ may be 1. Compare P1302Sizes, `P1753.coord_close`, P1298 for the
Gaussian part of the limit scales. -/
def Gap5 : Prop := OnScales fun c _ P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales) (σ : ℕ → ChartScales → ℝ), Usual c P ok ∧ Full c P U ∧
    Sizes c P ok U σ

/-- LIMIT OF THE KEY PART. Given the perimeters, `keyPart` is h(S) * `gaussRatio` * `unitWeight`. Local central
limit theorem: `runsMass` of n runs with discrepancy e is `std` * `gaussRatio` at e/√P, over √P (P1299Gauss,
Stirling). f(p) = 8 log p/(π² p²) (1 + o(1)) (S03.U3_criticalDisk): a jump costs 1/(T P), f(end)/f(start) converges. Each recorded
source or target is one entry of `c.key.marks` and costs 1/P. Powers: chunks + bridges - ringCuts = 1 + jumps,
and a sweep which ends at no mark ends before a jump, so sweeps ≤ clockCuts + jumps. If a jump has no such sweep a
factor 1/T is left and h = 0. -/
def Gap6 : Prop := OnScales fun c _ P =>
  ∀ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales) (σ : ℕ → ChartScales → ℝ), Usual c P ok → Full c P U →
    Sizes c P ok U σ →
    ∃ (ok' : ℕ → RawChartKey c → Prop) (h : ChartScales → ℝ) (U' : Set ChartScales), Usual c P ok' ∧ Full c P U' ∧
      ContinuousOn h U' ∧ (∀ s ∈ U', 0 ≤ h s) ∧
      AtKeys c P ok' U' fun δ j k => ∀ m x, Live c (P j) m x → rawChartKey c x (P j) m = k →
        keyPart c (P j) m x ≠ ∞ ∧
        |(keyPart c (P j) m x).toReal - h (keyPair c (P j) k).1 *
          gaussRatio (chunkScale c (keyPair c (P j) k).1) (keyPair c (P j) k).2 * unitWeight c (P j) k| ≤
            δ * unitWeight c (P j) k

/-- SUM OVER THE HIDDEN DATA. The sides of the jumps and the places of the pieces have finitely many values, and
near a good scale the possible ones do not depend on key and marks of the cell. An entry of a target list which
no coordinate records lies outside of the eligible arcs of the callers which read a later entry; these are finitely
many intervals of the rim whose ends over P converge, so the sum of 1/rim over the entry converges to a
fraction. Near a good scale either all balanced charts are `Closed` or none is (then φ = 0): this is read
from requests and ranks of the jumps. U leaves out coincidences of ends and cutoffs. -/
def Gap7 : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (φ : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
    ContinuousOn φ U ∧ (∀ s ∈ U, 0 ≤ φ s) ∧
    AtKeys c P ok U fun δ j k => ∀ m ∈ markCell c bound (P j) k, hiddenSum c (P j) m k ≠ ∞ ∧
      |(hiddenSum c (P j) m k).toReal - φ (keyPair c (P j) k).1| ≤ δ

/-- OPEN CHARTS ARE RARE. If a chart leaves a survivor or a disk cut off by a designated jump
without a terminal, this region contains no triangle. If its perimeter is of order P the cost is θ^P with θ < 1.
A bounded survivor of a caller with recorded pieces is impossible near a good scale (an affine form of the scales vanishes).
If a caller which carries no request jumps to a child and leaves a bounded survivor, then its own target, which no
coordinate records, lies in this survivor: a factor 1/P, and the bounded data are summed with θ^size. All other factors
are bounded as in P1302.Gap6 (P1598*: sum of the weights over all codes with one key; P1595*, P1596*: mass of a code). -/
def Gap8 : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
    AtKeys c P ok U fun δ j k => ∀ m ∈ markCell c bound (P j) k,
      (pairLaw (P j)).real {x | (c.Realized x (P j) m ∧ Balanced c (P j) x m) ∧ rawChartKey c x (P j) m = k ∧
        ¬ Closed c (P j) m x} ≤ δ * unitWeight c (P j) k

variable {c : FiniteChartCode} {P : ℕ → ℝ}

theorem AtKeys.and {ok ok' : ℕ → RawChartKey c → Prop} {U U' : Set ChartScales} {Q Q' : ℝ → ℕ → RawChartKey c → Prop}
    (h : AtKeys c P ok U Q) (h' : AtKeys c P ok' U' Q') :
    AtKeys c P (fun j k => ok j k ∧ ok' j k) (U ∩ U') fun δ j k => Q δ j k ∧ Q' δ j k := by
  intro s hs K hK δ hδ
  obtain ⟨V, o, m, e⟩ := h s hs.1 K hK δ hδ
  obtain ⟨V', o', m', e'⟩ := h' s hs.2 K hK δ hδ
  refine ⟨V ∩ V', o.inter o', ⟨m, m'⟩, ?_⟩
  filter_upwards [e, e'] with j a a' k hk hV hT
  exact ⟨a k ⟨hk.1, hk.2.1⟩ hV.1 hT, a' k ⟨hk.1, hk.2.2⟩ hV.2 hT⟩

theorem full_and {U U' : Set ChartScales} (h : Full c P U) (h' : Full c P U') : Full c P (U ∩ U') :=
  ⟨h.1.inter h'.1, fun R₀ hR => by rw [compl_inter]; exact measure_union_null (h.2 R₀ hR) (h'.2 R₀ hR)⟩

theorem unitWeight_nonneg {P : ℝ} (hP : 1 < P) (k : RawChartKey c) : 0 ≤ unitWeight c P k := by
  have := P1300.peelingTime_pos hP
  have : 0 < P := by linarith
  have := weight_nonneg c hP k
  unfold unitWeight P1300.markUnit
  positivity

/-- One key at one mark. -/
theorem one_mark {z : ℝ → ℝ} (hz : ClassLaw z) (hS : Splits) (hc : c.Separable) {P : ℝ} (hP : 1 < P) {bound : ℕ}
    {k : RawChartKey c} {m : MosaicMarks} (hm : m ∈ markCell c bound P k) {η z₀ a b δ : ℝ} (hη1 : η ≤ 1)
    (hz0 : 0 ≤ z P)
    (hlim : ∀ v : ℝ, |v - b| ≤ η → 0 ≤ v →
      z P * (a + η) * v ≤ z₀ * (a * b) + δ ∧ z₀ * (a * b) - δ ≤ z P * (a - η) * (1 - η) * v)
    (h3 : ∀ m, boundedChartMarks c bound m → ∀ x, Live c P m x → rawChartKey c x P m = k →
      ∀ n, npMass c P m x n ≠ 0 → Even c P n → ∃ y, y ∈ box c P m k (hidden c P m x) n)
    (h4 : ∀ m x, Live c P m x → rawChartKey c x P m = k → ∑' n, npMass c P m x n ≤ 1 ∧
      ENNReal.ofReal (1 - η) ≤ ∑' n, if Even c P n then npMass c P m x n else 0)
    (h6 : ∀ m x, Live c P m x → rawChartKey c x P m = k → keyPart c P m x ≠ ∞ ∧
      |(keyPart c P m x).toReal - a * unitWeight c P k| ≤ η * unitWeight c P k)
    (h7 : hiddenSum c P m k ≠ ∞ ∧ |(hiddenSum c P m k).toReal - b| ≤ η)
    (h8 : (pairLaw P).real {x | (c.Realized x P m ∧ Balanced c P x m) ∧ rawChartKey c x P m = k ∧
        ¬ Closed c P m x} ≤ δ * unitWeight c P k) :
    |(pairLaw P).real (mapsAt c P k m) - z₀ * (a * b) * unitWeight c P k| ≤ 2 * δ * unitWeight c P k := by
  have hP0 : 0 < P := by linarith
  have := P659.pairLaw_probability P505.ring_law hP0
  set u := unitWeight c P k
  have hu : 0 ≤ u := unitWeight_nonneg hP k
  set A := {x | Whole c P m x ∧ rawChartKey c x P m = k}
  set B := {x | (c.Realized x P m ∧ Balanced c P x m) ∧ rawChartKey c x P m = k ∧ ¬ Closed c P m x}
  have hsub : A ⊆ mapsAt c P k m := fun x hx => ⟨hx.1.1, hx.2⟩
  have hcov : mapsAt c P k m ⊆ A ∪ B := fun x hx => by
    by_cases hq : Closed c P m x
    · exact .inl ⟨⟨hx.1, hq⟩, hx.2⟩
    · exact .inr ⟨hx.1, hx.2, hq⟩
  have m1 := measureReal_mono hsub (measure_ne_top (pairLaw P) _)
  have m2 := (measureReal_mono hcov (measure_ne_top (pairLaw P) _)).trans (measureReal_union_le _ _)
  have hE : ∀ x, Live c P m x → rawChartKey c x P m = k →
      ENNReal.ofReal ((a - η) * u) ≤ keyPart c P m x ∧ keyPart c P m x ≤ ENNReal.ofReal ((a + η) * u) := by
    intro x hx hk
    obtain ⟨f, g⟩ := h6 m x hx hk
    have g := abs_le.1 g
    exact ⟨ENNReal.ofReal_le_of_le_toReal (by linarith [g.1]),
      (ENNReal.le_ofReal_iff_toReal_le f (by linarith [g.2, ENNReal.toReal_nonneg (a := keyPart c P m x)])).2
        (by linarith [g.2])⟩
  obtain ⟨lo, hi⟩ := whole_bounds hz hS hc hP k hE (h4 m) (h3 m hm.1)
  set v := (hiddenSum c P m k).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  obtain ⟨l1, l2⟩ := hlim v h7.2 hv0
  have hvv : hiddenSum c P m k = ENNReal.ofReal v := (ENNReal.ofReal_toReal h7.1).symm
  have hAu : (pairLaw P).real A ≤ (z₀ * (a * b) + δ) * u := by
    by_cases ha : 0 ≤ a + η
    · refine le_trans (ENNReal.toReal_le_of_le_ofReal (b := z P * ((a + η) * u) * v) (by positivity) ?_) ?_
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hz0, ← hvv]; exact hi
      · calc _ = z P * (a + η) * v * u := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right l1 hu
    · by_cases hA : (pairLaw P).real A ≤ 0
      · by_cases hu0 : u = 0
        · rw [hu0, mul_zero]; exact hA
        by_cases he : (hiddenOf c P m k).Nonempty
        · obtain ⟨_, x, hx, hk, -⟩ := he
          have g := (abs_le.1 (h6 m x hx hk).2).2
          have : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          have : (a + η) * u < 0 := mul_neg_of_neg_of_pos (not_le.1 ha) this
          linarith [ENNReal.toReal_nonneg (a := keyPart c P m x)]
        · have h0 : hiddenSum c P m k = 0 := by
            have : IsEmpty (hiddenOf c P m k) := ⟨fun q => he ⟨q.1, q.2⟩⟩
            simp [hiddenSum]
          have v0 : v = 0 := by rw [hv, h0]; rfl
          rw [v0, mul_zero] at l1
          exact hA.trans (mul_nonneg l1 hu)
      · exfalso
        have h0 : pairLaw P A ≤ 0 := hi.trans (by
          rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_le.1 ha).le hu)]; simp)
        exact hA (by rw [measureReal_def, le_antisymm h0 zero_le]; simp)
  have hAl : (z₀ * (a * b) - δ) * u ≤ (pairLaw P).real A := by
    have h1η : 0 ≤ 1 - η := by linarith
    calc (z₀ * (a * b) - δ) * u ≤ z P * (a - η) * (1 - η) * v * u := mul_le_mul_of_nonneg_right l2 hu
      _ ≤ _ := by
        by_cases ha : 0 ≤ a - η
        · refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (le_trans (le_of_eq ?_) lo)
          rw [hvv, ← ENNReal.ofReal_mul hz0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · refine le_trans ?_ measureReal_nonneg
          have : z P * (a - η) * (1 - η) * v * u = -(z P * -(a - η) * (1 - η) * v * u) := by ring
          rw [this, neg_nonpos]
          have : 0 ≤ -(a - η) := by linarith
          positivity
  have hδu : 0 ≤ δ * u := measureReal_nonneg.trans h8
  rw [abs_le]
  constructor <;> nlinarith [hAu, hAl, m1, m2, h8]

/-- THE PLAN: the repaired peeling product at fixed marks. -/
theorem repaired_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7)
    (h8 : Gap8) : FixedMarks := by
  intro c hc bound P hP hlim
  obtain ⟨z, z₀, hz₀, hzl, hz⟩ := h1
  obtain ⟨ok₃, U₃, u₃, f₃, a₃⟩ := h3 c hc bound P hP hlim
  obtain ⟨ok₄, U₄, u₄, f₄, a₄⟩ := h4 c hc bound P hP hlim
  obtain ⟨ok₅, U₅, σ, u₅, f₅, a₅⟩ := h5 c hc bound P hP hlim
  obtain ⟨ok₆, h, U₆, u₆, f₆, ch, ph, a₆⟩ := h6 c hc bound P hP hlim ok₅ U₅ σ u₅ f₅ a₅
  obtain ⟨ok₇, φ, U₇, u₇, f₇, cφ, pφ, a₇⟩ := h7 c hc bound P hP hlim
  obtain ⟨ok₈, U₈, u₈, f₈, a₈⟩ := h8 c hc bound P hP hlim
  have hF := full_and (full_and f₃ f₄) (full_and (full_and f₆ f₇) f₈)
  have hA := (a₃.and a₄).and ((a₆.and a₇).and a₈)
  refine ⟨_, fun s => z₀ * (h s * φ s), _, (u₃.and u₄).and ((u₆.and u₇).and u₈), hF,
    continuousOn_const.mul ((ch.mono fun s hs => hs.2.1.1).mul (cφ.mono fun s hs => hs.2.1.2)),
    fun s hs => mul_nonneg hz₀.le (mul_nonneg (ph s hs.2.1.1) (pφ s hs.2.1.2)), ?_⟩
  intro s hs K hK δ hδ
  obtain ⟨cl, C, hcl, hC, hgb⟩ := gauss_bounds (ι := Nuis c) hK
  obtain ⟨V₁, o₁, m₁, b₁⟩ := near_value f₆.1 ch hs.2.1.1
  obtain ⟨V₂, o₂, m₂, b₂⟩ := near_value f₇.1 cφ hs.2.1.2
  let D := (|h s| + 1) * C + (|φ s| + 1)
  have hD : 0 ≤ D := by positivity
  obtain ⟨η, hη, hη1, hl⟩ := four_limits (z₀ := z₀) hD (half_pos hδ)
  obtain ⟨V, o, mV, e⟩ := hA s hs K hK η hη
  obtain ⟨V', o', mV', e'⟩ := a₈ s hs.2.2 K hK (δ / 2) (half_pos hδ)
  refine ⟨(V ∩ V') ∩ ((V₁ ∩ V₂) ∩ (U₆ ∩ U₇)), (o.inter o').inter ((o₁.inter o₂).inter (f₆.1.inter f₇.1)),
    ⟨⟨mV, mV'⟩, ⟨m₁, m₂⟩, hs.2.1.1, hs.2.1.2⟩, ?_⟩
  have ez : ∀ᶠ j in atTop, |z (P j) - z₀| ≤ η ∧ 0 ≤ z (P j) := by
    have t := hzl.comp hlim
    refine ((Metric.tendsto_nhds.1 t η hη).mono fun j hj => (Real.dist_eq _ _ ▸ hj).le).and
      ((t.eventually (Ioi_mem_nhds hz₀)).mono fun j hj => (le_of_lt hj : 0 ≤ z (P j)))
  filter_upwards [e, e', ez] with j ej e'j zj k hk hV hT m hm
  obtain ⟨⟨q3, q4⟩, ⟨q6, q7⟩, -⟩ := ej k hk hV.1.1 hT
  have q8 := e'j k ⟨hk.1, hk.2.2.2⟩ hV.1.2 hT m hm
  set S := (keyPair c (P j) k).1
  set g := gaussRatio (chunkScale c S) (keyPair c (P j) k).2
  have hg0 : 0 ≤ g := gaussRatio_nonneg _ _
  have hgC : g ≤ C := (hgb _ _ hT).2
  have ha0 : 0 ≤ h S * g := mul_nonneg (ph S hV.2.2.1) hg0
  have hb0 : 0 ≤ φ S := pφ S hV.2.2.2
  have haD : h S * g ≤ D := by
    have : h S * g ≤ (|h s| + 1) * C :=
      mul_le_mul ((le_abs_self _).trans (b₁ S hV.2.1.1)) hgC hg0 (by positivity)
    have : 0 ≤ |φ s| + 1 := by positivity
    simp only [D]; linarith
  have hbD : φ S ≤ D := by
    have := (le_abs_self _).trans (b₂ S hV.2.1.2)
    have : 0 ≤ (|h s| + 1) * C := by positivity
    simp only [D]; linarith
  have r := one_mark hz h2 hc (hP j) hm (a := h S * g) (b := φ S) hη1 zj.2
    (fun v hv hv0 => hl (z (P j)) (h S * g) (φ S) zj.1 ha0 haD hb0 hbD v hv zj.2 hv0) q3 q4 q6 (q7 m hm) q8
  have e1 : z₀ * (h S * φ S) * g * (P1300.markUnit c (P j) * weight c (P j) k) =
      z₀ * (h S * g * φ S) * unitWeight c (P j) k := by unfold unitWeight; ring
  have e2 : δ * (P1300.markUnit c (P j) * weight c (P j) k) = 2 * (δ / 2) * unitWeight c (P j) k := by
    unfold unitWeight; ring
  change |(pairLaw (P j)).real (mapsAt c (P j) k m) - z₀ * (h S * φ S) * g *
    (P1300.markUnit c (P j) * weight c (P j) k)| ≤ δ * (P1300.markUnit c (P j) * weight c (P j) k)
  rw [e1, e2]
  exact r

/-- The text of the task follows as soon as `P1300.Balanced` carries the two clauses. See `Gap1_plan`. -/
theorem Gap1_of_installed (hI : ∀ (c : FiniteChartCode) (P : ℝ) (x : PalmSample) (m : MosaicMarks),
    P1300.Balanced c P x m ↔ Balanced c P x m) (h : FixedMarks) : P1402.Gap1 := by
  have e : ∀ (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) (m : MosaicMarks),
      mapsAt c P k m = P1300.mapsAt P1300.At.now c P k m := fun c P k m => by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, (hI c P x m).2 hx.1.2⟩, hx.2⟩, fun hx => ⟨⟨hx.1.1, (hI c P x m).1 hx.1.2⟩, hx.2⟩⟩
  have e' : ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c),
      markCell c bound P k = P1300.markCell P1300.At.now c bound P k := fun c bound P k => by
    unfold markCell P1300.markCell
    simp only [e]
  intro c hc bound P hP hlim
  have := h c hc bound P hP hlim
  simp only [e, e'] at this
  exact this

theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) : P1402.Gap1 :=
  Gap1_of_installed (fun _ _ _ _ => ⟨fun h => ⟨h, h.2.1, h.2.2.1⟩, fun h => h.1⟩) (repaired_plan h1 h2 h3 h4 h5 h6 h7 h8)

#print axioms repaired_plan
#print axioms Gap1_plan
end CriticalFK.P1751
