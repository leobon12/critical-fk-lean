import CriticalFK.P231Branch

/-! P231: the cut of a disk reads the force point only through the SIGN of `driver - force`. So a geometry may be replaced
by one with the gap `± √t`, which is covariant under Brownian scaling. This is needed for `S44.crit`, whose force point is
given by distances of times and does not scale like the driver. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open IGBlueprint (Sph dWin)
open S04 (DiskAut autMap)
open P100 (Cov Scaled Fine2 state)

/-- The gap is negative. -/
def Neg (g : Geometry) (t : ℝ≥0) : Prop := g.driver t - g.force t < 0

/-- Excursions are not degenerate. -/
def Proper (g : Geometry) : Prop := ∀ n a b, g.excursion n = some (a, b) → a < b

/-- The same geometry with the gap `± √t`. -/
def regap (g : Geometry) : Geometry :=
  { g with force := fun t => g.driver t - (if Neg g t then -Real.sqrt t else Real.sqrt t) }

theorem neg_regap {g : Geometry} {t : ℝ≥0} (ht : 0 < t) : Neg (regap g) t ↔ Neg g t := by
  have h : 0 < Real.sqrt t := Real.sqrt_pos.2 (by exact_mod_cast ht)
  show g.driver t - (g.driver t - (if Neg g t then -Real.sqrt t else Real.sqrt t)) < 0 ↔ _
  by_cases hn : Neg g t
  · simp only [hn, if_true, iff_true]; linarith
  · simp only [hn, if_false, iff_false]; linarith

section same
variable {d : MarkedD} {g : Geometry}

theorem target_regap (s : ℝ≥0) : targetComponent d (regap g) s = targetComponent d g s := rfl
theorem birth_regap (q : ℂ) : birthTime d (regap g) q = birthTime d g q := rfl
theorem born_regap (q : ℂ) : bornRegion d (regap g) q = bornRegion d g q := rfl
theorem trace_regap (t : ℝ≥0) : parentTrace d (regap g) t = parentTrace d g t := rfl
theorem state_regap (s : ℝ≥0) : state 2 d (regap g) s = state 2 d g s := rfl

theorem side_pos {q : ℂ} (h : ∃ n a, g.excursion n = some (a, (birthTime d g q).toNNReal)) :
    birthSide d g q = decide (Neg g ((S05.startOf g h + (birthTime d g q).toNNReal) / 2)) := by
  unfold birthSide
  exact (dite_eq_left h).trans (decide_eq_decide.2 Iff.rfl)

theorem side_neg {q : ℂ} (h : ¬ ∃ n a, g.excursion n = some (a, (birthTime d g q).toNNReal)) :
    birthSide d g q = decide (∀ᶠ u in 𝓝[<] ((birthTime d g q).toNNReal : ℝ),
      (QuantumZipper.fwdMap (fun t => g.driver t.toNNReal) u
        (IGBlueprint.value (IGBlueprint.InverseOn (parentChart d) IGBlueprint.half (IGBlueprint.pt q)))).re < 0) := by
  unfold birthSide
  exact dite_eq_right h

theorem side_regap (hp : Proper g) (q : ℂ) : birthSide d (regap g) q = birthSide d g q := by
  by_cases h : ∃ n a, g.excursion n = some (a, (birthTime d g q).toNNReal)
  · have hlt := hp _ _ _ (S05.startOf_spec g h)
    refine (side_pos (g := regap g) h).trans ((decide_eq_decide.2 (neg_regap (g := g) ?_)).trans (side_pos h).symm)
    exact div_pos (lt_of_le_of_lt (zero_le) (lt_of_lt_of_le hlt le_add_self)) two_pos
  · exact (side_neg (g := regap g) h).trans (side_neg h).symm

theorem cut_regap (hp : Proper g) : rawCut 2 d (regap g) = rawCut 2 d g := by
  funext n
  unfold rawCut
  simp only [side_regap hp, birth_regap, born_regap, target_regap]
  rfl

theorem clock_regap (hp : Proper g) : quantumClock 2 d (regap g) = quantumClock 2 d g := by
  funext s; unfold quantumClock; rw [cut_regap hp]
theorem complete_regap (hp : Proper g) : completeAt 2 d (regap g) = completeAt 2 d g := by
  funext s; unfold completeAt; rw [clock_regap hp]
theorem duration_regap (hp : Proper g) : S05.duration 2 d (regap g) = S05.duration 2 d g := by
  unfold S05.duration; rw [clock_regap hp]
theorem split_regap (s : ℝ≥0) : splitAt 2 d (regap g) s = splitAt 2 d g s := rfl
theorem len_regap (hp : Proper g) : rawLen d (regap g) = rawLen d g := by
  funext t; unfold rawLen; rw [duration_regap hp, complete_regap hp]; rfl
/-- `S05.lengthReadout` is a function of the raw path. -/
def readLen (z : ℝ≥0 → Split) : LengthPath := if h : IsCadlag z then ⟨z, h⟩ else constantLengths 0
theorem lengths_regap (hp : Proper g) : lengthReadout 2 d (regap g) = lengthReadout 2 d g := by
  rw [lengthReadout_two, lengthReadout_two]
  exact pathReadout_congr (ae_of_all _ fun t _ => congrFun (len_regap hp) t.toNNReal)

theorem prime_regap (c : PinchDisk S05.D) : incomingPrime d (regap g) c = incomingPrime d g c := rfl
theorem child_regap (hp : Proper g) (c : PinchDisk S05.D) : pinchChild 2 d (regap g) c = pinchChild 2 d g c := by
  unfold pinchChild; simp only [prime_regap, clock_regap hp]

theorem offspring_regap (hp : Proper g) : (pinchRun 2 d (regap g)).offspring = (pinchRun 2 d g).offspring := by
  funext n
  show (rawCut 2 d (regap g) n).map (pinchChild 2 d (regap g)) = (rawCut 2 d g n).map (pinchChild 2 d g)
  rw [cut_regap hp]
  exact congrArg (fun f => (rawCut 2 d g n).map f) (funext (child_regap hp))

theorem path_regap (hp : Proper g) :
    S07.branchPath (S07.cutReadout 2 (d, regap g)) = S07.branchPath (S07.cutReadout 2 (d, g)) :=
  Prod.ext (duration_regap hp) (lengths_regap hp)

theorem segment_regap (hp : Proper g) (f : ℂ → Sph) (s t : ℝ≥0) :
    S11.fullSegment (S07.cutReadout 2 (d, regap g)) f s t = S11.fullSegment (S07.cutReadout 2 (d, g)) f s t := by
  unfold S11.fullSegment
  have e : (S07.cutReadout 2 (d, regap g)).exploration.geometry.complete =
      (S07.cutReadout 2 (d, g)).exploration.geometry.complete := complete_regap hp
  rw [e]; rfl

theorem trunk_regap (hp : Proper g) (t : ℝ≥0) : (S07.cutReadout 2 (d, regap g)).exploration.geometry.trunk t =
    (S07.cutReadout 2 (d, g)).exploration.geometry.trunk t := by
  show parentTrace d (regap g) (completeAt 2 d (regap g) t) = parentTrace d g (completeAt 2 d g t)
  rw [complete_regap hp]; rfl

theorem Sound.regap (hp : Proper g) (h : Sound d g) : Sound d (regap g) := by
  refine ⟨⟨⟨h.fin.gen.tame, h.fin.gen.full0, h.fin.gen.cont, h.fin.gen.zero, h.fin.gen.gen⟩, h.fin.uniq⟩, ?_, ?_⟩
  · intro n c hc; rw [cut_regap hp] at hc; exact h.cuts n c hc
  · filter_upwards [h.post] with t ht ht0 hq
    rw [duration_regap hp] at hq
    rw [complete_regap hp]
    exact ht ht0 hq

end same

/-- `g'` is `g` run in the scaled half-plane, times divided by `c`; of the gap only the sign is compared. -/
structure Similar (c : ℝ≥0) (g g' : Geometry) : Prop where
  pos : 0 < c
  full : ∀ s, g'.full s = g.full (c * s) / (Real.sqrt c : ℂ)
  driver : ∀ s, g'.driver s = g.driver (c * s) / Real.sqrt c
  sign : ∀ s, Neg g' s ↔ Neg g (c * s)
  exc : ∀ s e, (∃ n, g'.excursion n = some (s, e)) ↔ ∃ n, g.excursion n = some (c * s, c * e)

theorem Similar.scaled {c : ℝ≥0} {g g' : Geometry} (h : Similar c g g') : Scaled c (regap g) (regap g') := by
  refine ⟨h.pos, h.full, h.driver, fun s => ?_, h.exc⟩
  have hc : 0 < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast h.pos)
  have hs : Real.sqrt ((c * s : ℝ≥0) : ℝ) = Real.sqrt c * Real.sqrt s := by
    rw [NNReal.coe_mul, Real.sqrt_mul c.coe_nonneg]
  show g'.driver s - (if Neg g' s then -Real.sqrt s else Real.sqrt s) =
    (g.driver (c * s) - (if Neg g (c * s) then -Real.sqrt ((c * s : ℝ≥0) : ℝ) else Real.sqrt ((c * s : ℝ≥0) : ℝ))) / Real.sqrt c
  rw [hs, h.driver]
  by_cases hn : Neg g (c * s)
  · rw [if_pos hn, if_pos ((h.sign s).2 hn)]; field_simp
  · rw [if_neg hn, if_neg fun h' => hn ((h.sign s).1 h')]; field_simp

/-- **The full branches of similar geometries agree on the sphere.** -/
theorem same_branch_similar {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry} (hp : Proper g) (hp' : Proper g')
    (h : Sound d g) (h' : Sound d' g') (k : Cov 2 A c d d') (s : Similar c g g')
    {f f' : ℂ → Sph} (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f' z = f (autMap A z)) :
    S11.SameFullBranch (S07.cutReadout 2 (d, g)) (S07.cutReadout 2 (d', g')) f f' := by
  have key := same_branch (h.regap hp) (h'.regap hp') k s.scaled hf
  obtain ⟨k1, k2⟩ := key
  have e1 := path_regap (d := d) hp
  have e2 := path_regap (d := d') hp'
  have a1 : (S07.cutReadout 2 (d, regap g)).exploration.lifetime = (S07.cutReadout 2 (d, g)).exploration.lifetime :=
    congrArg Prod.fst e1
  have a2 : (S07.cutReadout 2 (d', regap g')).exploration.lifetime = (S07.cutReadout 2 (d', g')).exploration.lifetime :=
    congrArg Prod.fst e2
  have b1 : (S07.cutReadout 2 (d, regap g)).exploration.lengths = (S07.cutReadout 2 (d, g)).exploration.lengths :=
    congrArg Prod.snd e1
  have b2 : (S07.cutReadout 2 (d', regap g')).exploration.lengths = (S07.cutReadout 2 (d', g')).exploration.lengths :=
    congrArg Prod.snd e2
  refine ⟨by rw [← a1, ← a2]; exact k1, fun t ht => ?_⟩
  obtain ⟨c1, c2, c3⟩ := k2 t (by rw [a1]; exact ht)
  refine ⟨?_, ?_, ?_⟩
  · rw [← b1, ← b2]; exact c1
  · rw [← trunk_regap hp, ← trunk_regap hp']; exact c2
  · rw [← segment_regap hp, ← segment_regap hp']; exact c3

end CriticalFK.P231
