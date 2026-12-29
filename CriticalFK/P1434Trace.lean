import CriticalFK.P1434Step
import CriticalFK.P1434Mass
import CriticalFK.P1434Repair
import CriticalFK.P1254

/-! P1434: along one trunk of the sphere the ring steps give distinct interfaces, each met by
the curve at the time of its step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1434
open I01

/-- The letters of the word are the steps of the iterated survivors. -/
theorem word_step (p : ℕ) : ∀ (fuel : ℕ) (c : F14.DiskCode) (i : ℕ) (a : F14.Step),
    (F14.runSegment p fuel c).word[i]? = some a → a = ((F14.DiskCode.retained^[i]) c).step := by
  intro fuel
  induction fuel with
  | zero => intro c i a h; simp [F14.runSegment] at h
  | succ fuel ih =>
    intro c i a h
    rw [F14.runSegment] at h
    split_ifs at h with hb
    · cases i with
      | zero => exact (Option.some.inj h).symm
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact ih _ i a (by simpa [F14.SegmentOutput.prepend] using h)
    · simp at h

/-- The state before step `i`. -/
def stateAt {n : ℕ+} {M : ST1.Decorated n} (z : EmbeddedCode M) (i : ℕ) : EmbeddedDisk M :=
  (embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2)[i]?.getD z.2

variable {n : ℕ+} {M : ST1.Decorated n}

theorem steps {z : EmbeddedCode M} (hz : P1253.Good z) :
    (embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2).length =
      (S19.balancedSegment z.1).word.length + 1 ∧
    ∀ i < (S19.balancedSegment z.1).word.length,
      ((F14.DiskCode.retained^[i]) z.1).WellFormed ∧ P506.DiskGeometry (stateAt z i) ∧
      P506.DiskGeometry (stateAt z (i+1)) ∧
      retainedEmbedding ((F14.DiskCode.retained^[i]) z.1) (stateAt z i) = some (stateAt z (i+1)) := by
  obtain ⟨h1, -, h3⟩ := P1288.Gap8_of P1282.Gap2_of P1283.Gap3_of P1253.inheritance _ _
    z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2 hz.wf hz.rep hz.geo
  have h1 : (embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2).length =
      (S19.balancedSegment z.1).word.length + 1 := h1
  refine ⟨h1, fun i hi => ?_⟩
  have hi' : i+1 < (embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2).length := by
    omega
  obtain ⟨h4, h5, h6, h7, -⟩ := h3 i hi'
  have e : (embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2)[i+1]?.getD
      ((embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2)[i]?.getD z.2) =
      stateAt z (i+1) := P506.list_default_irrelevant _ (i+1) hi' _ _
  rw [e] at h6 h7
  exact ⟨h4, h5, h6, h7⟩

/-- Later states have only darts of the earlier ones. -/
theorem states_anti {z : EmbeddedCode M} (hz : P1253.Good z) {i : ℕ} :
    ∀ k, i + k ≤ (S19.balancedSegment z.1).word.length →
      range (stateAt z (i+k)).dart ⊆ range (stateAt z i).dart := by
  intro k
  induction k with
  | zero => intro _; exact subset_rfl
  | succ k ih =>
    intro hk
    exact (retained_range ((steps hz).2 (i+k) (by omega)).2.2.2).trans (ih (by omega))

/-- Both perimeters lie between `m` and `8m`. -/
def Sized (M : ST1.Decorated n) (m : ℝ) (L : ST1.Interface M.1.val M.2) : Prop :=
  (m ≤ (S03.bluePerimeter M L : ℝ) ∧ (S03.bluePerimeter M L : ℝ) ≤ 8*m) ∧
    m ≤ (S03.redPerimeter M L : ℝ) ∧ (S03.redPerimeter M L : ℝ) ≤ 8*m

/-- One big letter gives one interface with both perimeters large. -/
theorem big_step {z : EmbeddedCode M} (hz : P1253.Good z) {i : ℕ} {m : ℝ} {a : F14.Step}
    (hi : (S19.balancedSegment z.1).word[i]? = some a) (ha : a ∈ Big m) :
    ∃ t₀ : ST1.Flag n, (stateAt z i).tip ∈ range (ST1.flagInclusion M.1.val t₀) ∧
      (∀ u, (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u =
          (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t₀ →
        .inl u ∈ range (stateAt z i).dart ∧ .inl u ∉ range (stateAt z (i+1)).dart) ∧
      Sized M m ((ST1.interfaceGraph M.1.val M.2).connectedComponentMk t₀) := by
  obtain ⟨s, runs, rfl, h1, h2, h1', h2'⟩ := ha
  have hi' : i < (S19.balancedSegment z.1).word.length := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨-, g1, -, hr⟩ := (steps hz).2 i hi'
  have hs := word_step _ _ _ _ _ hi
  revert hr hs
  generalize (F14.DiskCode.retained^[i]) z.1 = d
  intro hr hs
  cases d with
  | point =>
    exfalso
    cases he : embeddedSplit .point (stateAt z i) <;> simp [retainedEmbedding, he] at hr
  | bridge a b =>
    simp only [F14.DiskCode.step] at hs
    split_ifs at hs
  | ring p s' runs' a b =>
    simp only [F14.DiskCode.step, F14.Step.face.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨t₀, h3, h4, h5⟩ := ring_step g1 hr
    refine ⟨t₀, h3, h4, ?_⟩
    unfold Sized
    rcases h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [h6, h7]; exact ⟨⟨h1, h1'⟩, h2, h2'⟩
    · rw [h6, h7]; exact ⟨⟨h2, h2'⟩, h1, h1'⟩

/-- The curve at the time of step `i` is at the tip of the state before the step. -/
theorem curve_at (hd : DiskEncoding) {n : ℕ} (x : FiniteSample n)
    (z : EmbeddedCode (ST1.representative x.1.1)) (hz : z ∈ sphereBalancedCodes x) {i : ℕ}
    (hi : i < (S19.balancedSegment z.1).word.length) :
    (originalTrunk x.1 z).curve (i / F14.segmentBudget z.1.perimeter) =
      ST4.uniformization (ST1.representative x.1.1).1 x.1.2 (stateAt z i).tip := by
  have hg := (P1253.sphere_good hd x z hz).1
  have hc := (P1254.realization hd x z hz).1
  have hB : (F14.segmentBudget z.1.perimeter : ℝ) ≠ 0 := by
    exact_mod_cast (F14.segmentBudget_pos _).ne'
  obtain ⟨hl, hs⟩ := steps hg
  obtain ⟨hw, h1, h2, h3⟩ := hs i hi
  have e : (originalTrunk x.1 z).curve (i / F14.segmentBudget z.1.perimeter) =
      originalTrunkPoint x.1 z (i / F14.segmentBudget z.1.perimeter) := by
    simp only [originalTrunk, dite_eq_left hc, ContinuousMap.coe_mk]
  rw [e, P1254.trunkPoint_eq_chain]
  dsimp only
  rw [mul_div_cancel₀ _ hB, hl, Nat.add_sub_cancel]
  have hm : max 0 (min (((S19.balancedSegment z.1).word.length : ℕ) : ℝ) (i:ℝ)) = i := by
    rw [min_eq_right (by exact_mod_cast hi.le), max_eq_right (Nat.cast_nonneg i)]
  simp only [P506.clampedChain, hm, Nat.floor_natCast]
  rw [min_eq_left (show i ≤ (S19.balancedSegment z.1).word.length - 1 by omega), sub_self]
  have e2 : (embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2)[i+1]?.getD
      ((embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2)[i]?.getD z.2) =
      stateAt z (i+1) := P506.list_default_irrelevant _ (i+1) (by omega) _ _
  rw [e2]
  exact (P1254.drawing hd x.1 _ _ _ hw h1 h2 h3).2.1

/-- Two big letters at the steps `u < v` give two interfaces of size `m`, met in `[a,b]`. -/
theorem two_loops (hd : DiskEncoding) {n : ℕ} (x : FiniteSample n)
    (z : EmbeddedCode (ST1.representative x.1.1)) (hz : z ∈ sphereBalancedCodes x) {i l : ℕ} {m : ℝ}
    (hw : TwoIn (Big m) i l (S19.balancedSegment z.1).word) {a b : ℝ}
    (ha : a * F14.segmentBudget z.1.perimeter ≤ i)
    (hb : (i + l : ℕ) ≤ b * F14.segmentBudget z.1.perimeter) :
    let M := ST1.representative x.1.1
    let φ := ST4.uniformization M.1 x.1.2
    ∃ t u : ST1.Flag (ST4.size n),
      (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t ≠
        (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u ∧
      Sized M m ((ST1.interfaceGraph M.1.val M.2).connectedComponentMk t) ∧
      Sized M m ((ST1.interfaceGraph M.1.val M.2).connectedComponentMk u) ∧
      (∃ v ∈ Icc a b, (originalTrunk x.1 z).curve v ∈ φ '' range (ST1.flagInclusion M.1.val t)) ∧
      ∃ v ∈ Icc a b, (originalTrunk x.1 z).curve v ∈ φ '' range (ST1.flagInclusion M.1.val u) := by
  have hg := (P1253.sphere_good hd x z hz).1
  obtain ⟨u, v, hu, huv, hv, ⟨a₁, h1, h1'⟩, a₂, h2, h2'⟩ := hw
  obtain ⟨t₁, p1, q1, r1⟩ := big_step hg h1' h1
  obtain ⟨t₂, p2, q2, r2⟩ := big_step hg h2' h2
  have l1 := (List.getElem?_eq_some_iff.1 h1').1
  have l2 := (List.getElem?_eq_some_iff.1 h2').1
  have hp : (0:ℝ) < F14.segmentBudget z.1.perimeter := by exact_mod_cast F14.segmentBudget_pos _
  have time : ∀ j : ℕ, i ≤ j → j < i + l → (j / F14.segmentBudget z.1.perimeter : ℝ) ∈ Icc a b := by
    intro j h3 h4
    have h3 : (i:ℝ) ≤ j := by exact_mod_cast h3
    have h4 : (j:ℝ) ≤ (i + l : ℕ) := by exact_mod_cast h4.le
    exact ⟨(le_div_iff₀ hp).2 (ha.trans h3), (div_le_iff₀ hp).2 (h4.trans hb)⟩
  refine ⟨t₁, t₂, ?_, r1, r2, ⟨_, time u hu (by omega), ?_⟩, ⟨_, time v (by omega) hv, ?_⟩⟩
  · intro h
    refine (q1 t₂ h.symm).2 ?_
    obtain ⟨k, rfl⟩ : ∃ k, v = u + 1 + k := ⟨v - (u+1), by omega⟩
    exact states_anti hg k (by omega) (q2 t₂ rfl).1
  · rw [curve_at hd x z hz l1]; exact mem_image_of_mem _ p1
  · rw [curve_at hd x z hz l2]; exact mem_image_of_mem _ p2

theorem loop_pair (hd : DiskEncoding) {n : ℕ} (x : FiniteSample n)
    (z : EmbeddedCode (ST1.representative x.1.1)) (hz : z ∈ sphereBalancedCodes x) {i l : ℕ} {m : ℝ}
    (hw : TwoIn (Big m) i l (S19.balancedSegment z.1).word) {a b ε : ℝ}
    (ha : a * F14.segmentBudget z.1.perimeter ≤ i)
    (hb : (i + l : ℕ) ≤ b * F14.segmentBudget z.1.perimeter)
    (hε : ε * S03.B (n+1) ≤ m) (hB : 0 < S03.B (n+1)) :
    LoopPair x (originalTrunk x.1 z) a b ε := by
  obtain ⟨t, u, h1, h2, h3, ⟨v, hv, h4⟩, v', hv', h5⟩ := two_loops hd x z hz hw ha hb
  have big : ∀ {k : ℕ}, m ≤ (k:ℝ) → ε ≤ (k:ℝ) / S03.B (n+1) := fun h =>
    (le_div_iff₀ hB).2 (hε.trans h)
  exact ⟨_, _, h1, ⟨v, hv, t, rfl, h4⟩, ⟨v', hv', u, rfl, h5⟩,
    big h2.1.1, big h2.2.1, big h3.1.1, big h3.2.1⟩

end CriticalFK.P1434
