import CriticalFK.P1449Law

/-! P1449: the runs inside child `u` of the actual sample, read through a shift of the iid
array, are the runs of the isolated child with its own shorter tapes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1449
open I01 F14 S19 P574 P573

variable {d : ℕ}

def seedT (T : SegmentTrace) (t : Fin d → ℤ) (u k : ℕ) : Option ℕ :=
  if h : k / 2 < d then
    T.apertureSlot u (T.label (t ⟨k/2,h⟩).toNat (if k % 2 = 0 then 0 else 1)) else none

def decT (T : SegmentTrace) (t : Fin d → ℤ) (u : ℕ) (h : S20.HelperHistory) :
    S20.HelperHistory :=
  { h with
    mainWord := T.steps.map Prod.fst
    retainedMainBlocks := [⟨0, (T.steps.eraseIdx u).map fun x => ⟨x.1,x.2,[],[],[],[]⟩⟩]
    originalSeeds := (List.range (2*d)).map fun i => (seedT T t u i).getD 0 }

lemma outer_seed (z : FiniteBalancedSample) (t : Fin d → ℤ) (u : ℕ) :
    outerSeed z t u = seedT (balancedTrace z.code) t u := rfl

lemma outer_dec (z : FiniteBalancedSample) (t : Fin d → ℤ) (u : ℕ) (h : S20.HelperHistory) :
    decorateHistory z t u h = decT (balancedTrace z.code) t u h := rfl

lemma outside_seed {u : ℕ} {T T' : SegmentTrace} (h : Outside u T T') (t : Fin d → ℤ) :
    seedT T t u = seedT T' t u := by
  funext k
  simp only [seedT, slot_congr h.1 h.2.1, (label_congr h.1 h.2.1).2.2]

lemma outside_dec {u : ℕ} {T T' : SegmentTrace} (h : Outside u T T') (t : Fin d → ℤ) :
    decT T t u = decT T' t u := by
  funext η
  simp only [decT, h.2.1, h.2.2, outside_seed h]

/-! ### The local tapes as a part of the array -/

def localWith (d : ℕ) (J : S08.Filling) (ω : Tapes) : LocalSample :=
  (J, List.ofFn fun i : Fin (2*d) =>
    ⟨coinsAt ω i (loops J), List.ofFn fun l : Fin (localLength J) => tailAt ω i l⟩)

theorem localTapes_eq (d : ℕ) (J : S08.Filling) :
    localTapes d J = tapeLaw.map (localWith d J) := by
  unfold localTapes
  rw [← cut_law (2*d) (S03.diskLoops J.2) (localLength J),
    Measure.map_map (measurable_of_countable _) (by fun_prop)]
  rfl

lemma measurable_localWith (d : ℕ) (J : S08.Filling) : Measurable (localWith d J) := by
  have h : localWith d J = (fun w : Fin (2*d) →
      (Fin (S03.diskLoops J.2) → Bool) × (Fin (localLength J) → S08.RawMove) =>
        ((J, List.ofFn fun i => ⟨List.ofFn (w i).1, List.ofFn (w i).2⟩) : LocalSample)) ∘
      (fun (ω : Tapes) i => ((fun c => (ω (i.val,false,c.val)).1),
        (fun l => (ω (i.val,true,l.val)).2))) := rfl
  rw [h]
  exact (measurable_of_countable _).comp (by fun_prop)

def shift (c : ℕ) (ω : Tapes) : Tapes := fun s => ω (c+s.1,s.2)

lemma measurable_shift (c : ℕ) : Measurable (shift c) := by unfold shift; fun_prop

lemma shift_law (c : ℕ) : tapeLaw.map (shift c) = tapeLaw :=
  iid_comp (I01.coinLaw.prod rho) (f := fun s : Site => (c+s.1,s.2)) fun a b h => by
    simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at h
    exact Prod.ext h.1 h.2

/-! ### Pathwise comparison -/

lemma run_none (P : PolygonState) (c : List Bool) : P.run none c = none := rfl

lemma before_none (J : S08.Filling) {seed : ℕ → Option ℕ} (hs : ∀ i, seed i = none)
    (c : ℕ → List Bool) (k : ℕ) : polygonsBefore J seed c k = initialPolygons J := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [polygonsBefore, hs, run_none]; exact ih

section Path
variable (z : FiniteBalancedSample) (ω : Tapes) (t : Fin d → ℤ) (u : ℕ)

/-- The isolated child which belongs to the actual sample. -/
def child : LocalSample :=
  localWith d ((balancedTrace z.code).fillingAt u) (shift (u*(2*d)) ω)

lemma main_tape (hu : u ≤ z.word.length) {i : ℕ} (hi : i < 2*d) :
    runTape (withTapes d z ω) d u i = ⟨coinsAt ω (u*(2*d)+i) (S03.diskLoops z.disk.1),
      List.ofFn fun l : Fin (tapeLength z) => tailAt ω (u*(2*d)+i) l⟩ := by
  have h : u*(2*d)+i < (z.word.length+1)*(2*d) := by
    have := Nat.mul_le_mul_right (2*d) (Nat.succ_le_succ hu)
    rw [Nat.succ_mul] at this
    exact lt_of_lt_of_le (by omega) this
  simp [runTape, withTapes, h]

lemma child_tape {i : ℕ} (hi : i < 2*d) :
    localTape (child (d := d) z ω u) i =
      ⟨coinsAt (shift (u*(2*d)) ω) i (loops ((balancedTrace z.code).fillingAt u)),
        List.ofFn fun l : Fin (localLength ((balancedTrace z.code).fillingAt u)) =>
          tailAt (shift (u*(2*d)) ω) i l⟩ := by
  simp [localTape, child, localWith, hi]

lemma coins_agree (hu : u ≤ z.word.length) {i : ℕ} (hi : i < 2*d) :
    ∀ j < loops ((balancedTrace z.code).fillingAt u),
      (runTape (withTapes d z ω) d u i).coins[j]?.getD false =
        (localTape (child (d := d) z ω u) i).coins[j]?.getD false := by
  intro j hj
  rw [main_tape z ω u hu hi, child_tape z ω u hi]
  dsimp only
  rw [coinsAt_get _ _ hj, coinsAt_get _ _ (hj.trans_le (main_loops z u))]
  rfl

lemma late_seed (hu : z.word.length < u) (i : ℕ) : seedT (balancedTrace z.code) t u i = none := by
  have h0 : ∀ H, (balancedTrace z.code).apertureSlot u H = none := fun H => by
    refine Option.eq_none_iff_forall_ne_some.2 fun y hy => ?_
    have h1 := slot_le hy
    rw [trace_length] at h1
    exact absurd h1 (not_le.2 hu)
  unfold seedT
  by_cases h : i / 2 < d
  · rw [dite_eq_left h, h0]
  · rw [dite_eq_right h]

theorem polygons_agree {k : ℕ} (hk : k < 2*d) : helperPolygons (withTapes d z ω) t u k =
    localPolygons (child (d := d) z ω u) (outerSeed z t u) k := by
  change polygonsBefore ((balancedTrace z.code).fillingAt u) (seedT (balancedTrace z.code) t u) _ k =
    polygonsBefore ((balancedTrace z.code).fillingAt u) (seedT (balancedTrace z.code) t u) _ k
  by_cases hu : u ≤ z.word.length
  · exact before_congr _ _ k fun i hi => coins_agree z ω u hu (hi.trans hk)
  · rw [before_none _ (late_seed z t u (not_le.1 hu)), before_none _ (late_seed z t u (not_le.1 hu))]

theorem run_agree {k : ℕ} (hk : k < 2*d) : scheduledRun (withTapes d z ω) t u k =
    localRun (child (d := d) z ω u) (outerSeed z t u) k := by
  change helperRun ((balancedTrace z.code).fillingAt u) (seedT (balancedTrace z.code) t u) _ k =
    helperRun ((balancedTrace z.code).fillingAt u) (seedT (balancedTrace z.code) t u) _ k
  by_cases hu : u ≤ z.word.length
  · exact helperRun_congr _ _ k fun i hi => coins_agree z ω u hu (hi.trans_lt hk)
  · unfold helperRun
    rw [late_seed z t u (not_le.1 hu)]
    rfl

theorem unused_agree {k : ℕ} (hk : k < 2*d) :
    fillingState (unusedPolygons (withTapes d z ω) t u k) =
      localUnused (child (d := d) z ω u) (outerSeed z t u) k := by
  unfold unusedPolygons localUnused
  rw [polygons_agree z ω t u hk]

theorem history_agree {k : ℕ} (hk : k < 2*d) : helperHistory (withTapes d z ω) t u k =
    decT (balancedTrace z.code) t u
      (localHistory (child (d := d) z ω u) (outerSeed z t u) k) := by
  have h1 : (List.range k).filterMap (fun i =>
      (scheduledRun (withTapes d z ω) t u i).map fun q => q.trace.steps.map Prod.fst) =
      (List.range k).filterMap fun i =>
        (localRun (child (d := d) z ω u) (outerSeed z t u) i).map
          fun q => q.trace.steps.map Prod.fst :=
    List.filterMap_congr fun i hi => by
      rw [run_agree z ω t u ((List.mem_range.1 hi).trans hk)]
  have h2 : (unusedPolygons (withTapes d z ω) t u k).map Sigma.fst =
      (localUnused (child (d := d) z ω u) (outerSeed z t u) k).1 :=
    congrArg Sigma.fst (unused_agree z ω t u hk)
  simp only [helperHistory, decT, localHistory, h1, h2, run_agree z ω t u hk]
  rfl

lemma ofFn_get (y : ℕ → S08.RawMove) {n i : ℕ} (h : i < n) (a : S08.RawMove) :
    (List.ofFn fun l : Fin n => y l)[i]?.getD a = y i := by simp [h]

theorem augmented_agree {k : ℕ} (hk : k < 2*d) : helperAugmentedWord (withTapes d z ω) t u k =
    localAugmented (child (d := d) z ω u) (outerSeed z t u) k := by
  have he := run_agree z ω t u hk
  unfold helperAugmentedWord localAugmented
  rw [← he]
  cases hr : scheduledRun (withTapes d z ω) t u k with
  | none => rfl
  | some r =>
    dsimp only
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have hu : u ≤ z.word.length := by
      by_contra hu
      have h0 : scheduledRun (withTapes d z ω) t u k = none := by
        change PolygonState.run _ (seedT (balancedTrace z.code) t u k) _ = none
        rw [late_seed z t u (not_le.1 hu)]; rfl
      rw [h0] at hr; cases hr
    have h1 : segmentBudget r.filling.1 ≤ tapeLength z := by
      have hm : (withTapes d z ω).main = z := rfl
      have h0 := P587.run_tape (x := withTapes d z ω) hr
      rwa [hm] at h0
    have h2 : segmentBudget r.filling.1 ≤ localLength ((balancedTrace z.code).fillingAt u) := by
      have h3 : P587.weight r.filling ≤ P587.weight ((balancedTrace z.code).fillingAt u) :=
        P587.before_weight ((balancedTrace z.code).fillingAt u) (seedT (balancedTrace z.code) t u)
          (fun i => (runTape (withTapes d z ω) d u i).coins) k _ _ (run_some hr).1
      have h4 : r.filling.1 ≤ P587.weight r.filling := by unfold P587.weight; omega
      have h5 : r.filling.1 ∈ Finset.range
          (P587.weight ((balancedTrace z.code).fillingAt u) + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (h4.trans h3))
      unfold localLength
      exact Finset.le_sup (f := segmentBudget) h5
    rw [main_tape z ω u hu hk, child_tape z ω u hk]
    unfold HelperRun.increment
    dsimp only
    split
    · rfl
    · rw [ofFn_get _ (by omega), ofFn_get _ (by omega)]
      rfl

end Path
end CriticalFK.P1449
