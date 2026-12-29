import CriticalFK.P158Cuts
import CriticalFK.P223Loops
import CriticalFK.P140Loops

/-! Measurable readings: optional records, functions given piecewise, images of the disk. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S05 S07 P156

section general
variable {Ω : Type*} [MeasurableSpace Ω]

theorem opt_meas {X : Type} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {g : Option X → Y}
    (hg : Measurable fun x => g (some x)) : Measurable g := by
  intro B hB
  have h1 : MeasurableSet (some '' ((fun x => g (some x)) ⁻¹' B) : Set (Option X)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hg hB, rfl⟩)
  have h2 : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  by_cases h : g none ∈ B
  · convert h1.union h2 using 1
    ext o; cases o <;> simp [h]
  · convert h1 using 1
    ext o; cases o <;> simp [h]

theorem glue {ι : Type*} [Countable ι] {Y : Type*} [MeasurableSpace Y] {F : Ω → Y} {M : ι → Set Ω}
    (hM : ∀ i, MeasurableSet (M i)) {g : ι → Ω → Y} (hg : ∀ i, Measurable (g i))
    (h : ∀ i, ∀ ω ∈ M i, F ω = g i ω) {y : Y} (h0 : ∀ ω, (∀ i, ω ∉ M i) → F ω = y) : Measurable F := by
  intro B hB
  have e : F ⁻¹' B = (⋃ i, M i ∩ g i ⁻¹' B) ∪ ((⋃ i, M i)ᶜ ∩ (fun _ => y) ⁻¹' B) := by
    ext ω
    by_cases hω : ∃ i, ω ∈ M i
    · obtain ⟨i, hi⟩ := hω
      constructor
      · intro hF
        exact Or.inl (mem_iUnion.2 ⟨i, hi, by rw [mem_preimage, ← h i ω hi]; exact hF⟩)
      · rintro (hx | hx)
        · obtain ⟨j, hj, hx⟩ := mem_iUnion.1 hx
          rw [mem_preimage, h j ω hj]; exact hx
        · exact absurd (mem_iUnion.2 ⟨i, hi⟩) hx.1
    · have hn : ∀ i, ω ∉ M i := fun i hi => hω ⟨i, hi⟩
      constructor
      · intro hF
        exact Or.inr ⟨fun hx => hω (mem_iUnion.1 hx), by rw [mem_preimage, ← h0 ω hn]; exact hF⟩
      · rintro (hx | hx)
        · obtain ⟨j, hj, -⟩ := mem_iUnion.1 hx; exact absurd hj (hn j)
        · rw [mem_preimage, h0 ω hn]; exact hx.2
  rw [e]
  exact (MeasurableSet.iUnion fun i => (hM i).inter (hg i hB)).union
    ((MeasurableSet.iUnion hM).compl.inter (measurable_const hB))

theorem dball : IGBlueprint.D = Metric.ball (0 : ℂ) 1 := P104.ball_eq

/-- A point of the image of the disk, read at countably many points. -/
theorem image_iff {f : ℂ → ℂ} (hf : ContinuousOn f IGBlueprint.D) (z : ℂ) :
    z ∈ f '' IGBlueprint.D ↔ ∃ r : ℕ, ∀ m : ℕ, ∃ i : ℕ,
      ‖TopologicalSpace.denseSeq ℂ i‖ ≤ 1 - 1 / ((r : ℝ) + 2) ∧
        dist (f (TopologicalSpace.denseSeq ℂ i)) z < 1 / ((m : ℝ) + 1) := by
  rw [dball] at *
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff] at hy
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
    have hr' : ‖y‖ < 1 - 1 / ((r : ℝ) + 2) := by
      have : 1 / ((r : ℝ) + 2) ≤ 1 / ((r : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    refine ⟨r, fun m => ?_⟩
    have hρ : 1 - 1 / ((r : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((r : ℝ) + 2) := by positivity
      linarith
    have hc : ContinuousAt f y := hf.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa using hy))
    have h1 : ∀ᶠ x in 𝓝 y, dist (f x) (f y) < 1 / ((m : ℝ) + 1) :=
      hc.eventually (Metric.ball_mem_nhds _ (by positivity))
    have h2 : ∀ᶠ x in 𝓝 y, ‖x‖ < 1 - 1 / ((r : ℝ) + 2) :=
      continuous_norm.continuousAt.eventually (Iio_mem_nhds hr')
    obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 (h1.and h2)
    obtain ⟨x, hx, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty O hOo ⟨y, hyO⟩
    exact ⟨i, (hO hx).2.le, (hO hx).1⟩
  · rintro ⟨r, h⟩
    choose i h1 h2 using h
    have hρ : 1 - 1 / ((r : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((r : ℝ) + 2) := by positivity
      linarith
    obtain ⟨y, hy, φ, hφ, hl⟩ := (isCompact_closedBall (0 : ℂ) (1 - 1 / ((r : ℝ) + 2))).tendsto_subseq
      (x := fun m => TopologicalSpace.denseSeq ℂ (i m)) fun m => by simpa using h1 m
    have hyD : y ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hy; rw [mem_ball_zero_iff]; linarith
    refine ⟨y, hyD, ?_⟩
    have hc : ContinuousAt f y := hf.continuousAt (Metric.isOpen_ball.mem_nhds hyD)
    have t1 := hc.tendsto.comp hl
    have t2 : Tendsto (fun m => f (TopologicalSpace.denseSeq ℂ (i m))) atTop (𝓝 z) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => (h2 m).le) tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique t1 (t2.comp hφ.tendsto_atTop)

/-- The image of the disk under a random continuous map. -/
theorem image_meas {f : Ω → ℂ → ℂ} {L : Set Ω} (hL : MeasurableSet L)
    (hf : ∀ ω ∈ L, ContinuousOn (f ω) IGBlueprint.D)
    (hm : ∀ y ∈ IGBlueprint.D, Measurable fun ω => if ω ∈ L then f ω y else 0) (z : ℂ) :
    MeasurableSet {ω | ω ∈ L ∧ z ∈ f ω '' IGBlueprint.D} := by
  have e : {ω | ω ∈ L ∧ z ∈ f ω '' IGBlueprint.D} = L ∩ ⋃ r : ℕ, ⋂ m : ℕ, ⋃ i : ℕ,
      {ω | ‖TopologicalSpace.denseSeq ℂ i‖ ≤ 1 - 1 / ((r : ℝ) + 2) ∧
        dist (if ω ∈ L then f ω (TopologicalSpace.denseSeq ℂ i) else 0) z < 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    refine and_congr_right fun hω => ?_
    rw [image_iff (hf ω hω)]
    simp only [ite_eq_left hω]
  rw [e]
  refine hL.inter (.iUnion fun r => .iInter fun m => .iUnion fun i => ?_)
  by_cases h : ‖TopologicalSpace.denseSeq ℂ i‖ ≤ 1 - 1 / ((r : ℝ) + 2)
  · simp only [h, true_and]
    refine measurableSet_lt ((hm _ ?_).dist measurable_const) measurable_const
    have : 0 < 1 / ((r : ℝ) + 2) := by positivity
    rw [dball, mem_ball_zero_iff]; linarith
  · simp only [h, false_and]; exact .const _

end general

/-! ### The records -/

lemma meas_off (n : ℕ) : Measurable fun b : CriticalBranch => b.exploration.offspring n := by
  have hB : Measurable (fun b : CriticalBranch => (b.parent, b.exploration)) := comap_measurable _
  have hE : Measurable (fun e : S05.Exploration S05.D =>
      (e.geometry, e.lengths, e.lifetime, e.remaining, e.offspring)) := comap_measurable _
  exact (measurable_pi_apply n).comp (hE.comp hB.snd).snd.snd.snd.snd

lemma meas_parent : Measurable fun b : CriticalBranch => b.parent.disk := by
  have hB : Measurable (fun b : CriticalBranch => (b.parent, b.exploration)) := comap_measurable _
  have hC : Measurable (fun c : S05.Component S05.D => (c.disk, c.chart, c.source, c.target,
    c.prime, c.boundary)) := comap_measurable _
  exact (hC.comp hB.fst).fst

lemma meas_pinch : Measurable fun c : S05.PinchDisk S05.D => (c.disk, c.time, c.side, c.positive,
    c.perimeter, c.root, c.chart, c.prime, c.boundary) := comap_measurable _

/-- The label `k` of a branch leads to its cut disk with index `n`. -/
def Ck (k n : ℕ) : Set CriticalBranch :=
  {b | lj k (branchPath b) ≠ 0 ∧ (b.exploration.offspring n).elim (0, false, false)
    (fun ch => (ch.time, ch.side, true)) =
      ((P142.code (jumpEnumeration (branchPath b) k)).2.1,
        toBool (P142.code (jumpEnumeration (branchPath b) k)).2.2, true)}

lemma meas_Ck (k n : ℕ) : MeasurableSet (Ck k n) := by
  have h1 : Measurable fun o : Option (S05.PinchDisk S05.D) =>
      o.elim ((0 : ℝ≥0), false, false) fun ch => (ch.time, ch.side, true) :=
    opt_meas (meas_pinch.snd.fst.prodMk (meas_pinch.snd.snd.fst.prodMk measurable_const))
  have h2 := (measurable_code k).comp (measurable_branchPath (D := S05.D))
  have h3 : Measurable toBool := measurable_from_top
  refine (measurable_branchPath (measurableSet_lj k)).inter (measurableSet_eq_fun (h1.comp (meas_off n)) ?_)
  exact h2.snd.fst.prodMk ((h3.comp h2.snd.snd).prodMk measurable_const)

theorem Ck_iff {b : CriticalBranch} (hM : MatchedJumps b) {k n : ℕ} :
    b ∈ Ck k n ↔ lj k (branchPath b) ≠ 0 ∧ cutIndex b k = some n := by
  refine and_congr_right fun hk => ?_
  obtain ⟨j, m, ch, a1, a2, a3, a4, a5, -⟩ := label_child hM hk
  have hc : (P142.code (jumpEnumeration (branchPath b) k)).2 = j := by rw [a1]; rfl
  rw [hc]
  constructor
  · intro h
    rcases ho : b.exploration.offspring n with _ | ch'
    · rw [ho] at h; exact absurd (congrArg (fun x => x.2.2) h) (by simp)
    · rw [ho] at h
      have e1 : ch'.time = j.1 := congrArg Prod.fst h
      have e2 : ch'.side = toBool j.2 := congrArg (fun x => x.2.1) h
      have hJ : IsJump (branchPath b) j := ((P142.isJumpEnumeration.2 _).1 j).2 ⟨k, a1⟩
      have : m = n := (hM.2 _ hJ).unique ⟨ch, a3, a4, a5⟩ ⟨ch', ho, e1, e2⟩
      rw [a2, this]
  · intro h
    have : m = n := Option.some.inj (a2.symm.trans h)
    subst this
    rw [a3, ← a4, ← a5]; rfl

/-- The loops of the record. -/
theorem meas_loops (n : ℕ) : Measurable fun Γ : ST3.LoopCollection => loopAt Γ n := by
  have he : Measurable fun Γ => loopEnumerator Γ n :=
    (measurable_pi_apply n).comp P140.LoopEnumeration_exists_of.1
  have hg : Measurable fun o : Option (ST3.NonconstantLoop × ℕ) =>
      (match o with | none => ∅ | some p => OnePoint.some ⁻¹' p.1.val.trace : Set ℂ) := by
    refine opt_meas (measurable_set_iff.2 fun z => ?_)
    have h := P223.measurable_mem_trace (z : OnePoint ℂ)
    exact (measurableSet_setOfPred.1 h).comp (measurable_subtype_coe.comp measurable_fst)
  exact hg.comp he

end CriticalFK.P158
