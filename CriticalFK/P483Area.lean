import CriticalFK.P483Volumes
import CriticalFK.P483Law
import CriticalFK.P142Enumeration
import IGBlueprint.Lib.N63_6FinAut
import CriticalFK.S48StatementsStep

/-! P483: `S48.StepArea`, no hypotheses. On one good sample the areas of finitely many matched pieces are below
the area of the finite disk, and their limits add up to the area of the limit disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483
open F14 S08

/-! ### The limit: areas of the pieces add up -/

lemma ext_measurable {φ : S07.ClosureMap} {d d' : S04.DiskState} (h : S48.CutDisk d (S48.ext φ) d') (μ : Measure ℂ) :
    AEMeasurable (S48.ext φ) (μ.restrict (Metric.ball 0 1)) :=
  h.1.continuousOn.aemeasurable Metric.isOpen_ball.measurableSet

/-- Total area as a sum over the pieces. -/
theorem area_sum {S : S48.StepData} (h : S48.StepGeometry S)
    (hk : ∀ n, (S.piece n).isSome → S48.RegularDisk (S.kids n)) :
    S.disk.area univ = ∑' n, match S.piece n with
      | none => 0 | some c => ENNReal.ofReal (c.perimeter ^ 2) * (S.kids n).area univ := by
  obtain ⟨⟨-, -, h0, -, -, -⟩, -, -, -, -, -, -, -, -, hg, hd, -, -, -, hz, -⟩ := h
  let I : Set ℕ := {n | (S.piece n).isSome}
  let U : ℕ → Set ℂ := fun n => S.map n '' Metric.ball 0 1
  have hcut : ∀ n ∈ I, ∃ c, S.piece n = some c := fun n hn => Option.isSome_iff_exists.1 hn
  have hopen : ∀ n ∈ I, IsOpen (U n) := by
    intro n hn
    obtain ⟨c, hc⟩ := hcut n hn
    obtain ⟨-, -, hcd, -, -⟩ := hg n c hc
    exact QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hcd.1 hcd.2.1
  have hsub : ∀ n ∈ I, U n ⊆ Metric.ball 0 1 := by
    intro n hn
    obtain ⟨c, hc⟩ := hcut n hn
    exact (hg n c hc).2.1.image_subset
  have e1 : S.disk.area univ = S.disk.area (⋃ n ∈ I, U n) := by
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    calc S.disk.area univ ≤ S.disk.area ((⋃ n ∈ I, U n) ∪ ((Metric.ball 0 1 \ ⋃ n ∈ I, U n) ∪ (Metric.ball 0 1)ᶜ)) := by
          refine measure_mono fun z _ => ?_
          by_cases h1 : z ∈ ⋃ n ∈ I, U n
          · exact Or.inl h1
          · by_cases h2 : z ∈ Metric.ball (0 : ℂ) 1
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
            · exact Or.inr (Or.inr h2)
      _ ≤ S.disk.area (⋃ n ∈ I, U n) + (S.disk.area (Metric.ball 0 1 \ ⋃ n ∈ I, U n) +
            S.disk.area (Metric.ball 0 1)ᶜ) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = _ := by rw [h0]; change _ + (S.disk.area (Metric.ball 0 1 \ ⋃ n ∈ {n | (S.piece n).isSome}, _) + 0) = _; rw [hz]; simp
  rw [e1, measure_biUnion (Set.to_countable I)
    (fun n hn m hm hnm => hd n m hnm hn hm) (fun n hn => (hopen n hn).measurableSet)]
  rw [tsum_subtype I (fun n => S.disk.area (U n))]
  refine tsum_congr fun n => ?_
  cases hc : S.piece n with
  | none => rw [indicator_of_notMem (by simp [I, hc])]
  | some c =>
    have hn : n ∈ I := by simp [I, hc]
    rw [indicator_of_mem hn]
    obtain ⟨-, -, hcd, -, har, -⟩ := hg n c hc
    have hr := (hk n hn).2.2.1
    have h1 := congrArg (fun μ : Measure ℂ => μ univ) har
    simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at h1
    rw [Measure.map_apply_of_aemeasurable (ext_measurable hcd _) .univ, preimage_univ,
      Measure.restrict_apply_univ] at h1
    simp only
    rw [show S.disk.area (U n) = _ from h1]
    congr 1
    refine le_antisymm (measure_mono (subset_univ _)) ?_
    calc (S.kids n).area univ ≤ (S.kids n).area (Metric.ball 0 1) + (S.kids n).area (Metric.ball 0 1)ᶜ := by
          rw [← union_compl_self (Metric.ball (0 : ℂ) 1)]; exact measure_union_le _ _
      _ = _ := by rw [hr, add_zero]

/-- Real form: finitely many pieces carry almost the whole area. -/
theorem area_finite {S : S48.StepData} (h : S48.StepGeometry S)
    (hk : ∀ n, (S.piece n).isSome → S48.RegularDisk (S.kids n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, (∀ n ∈ F, (S.piece n).isSome) ∧
      S.disk.totalArea - ε ≤ ∑ n ∈ F, match S.piece n with
        | none => 0 | some c => c.perimeter ^ 2 * (S.kids n).totalArea := by
  let a : ℕ → ℝ≥0∞ := fun n => match S.piece n with
    | none => 0 | some c => ENNReal.ofReal (c.perimeter ^ 2) * (S.kids n).area univ
  have hs : S.disk.area univ = ∑' n, a n := area_sum h hk
  have hfin : ∀ y : S48.LoopDisk, y.area univ ≠ ⊤ := fun y => measure_ne_top (y.1.1.2.1 : Measure ℂ) univ
  have hne : ∑' n, a n ≠ ⊤ := hs ▸ hfin _
  have ha : ∀ n, a n ≠ ⊤ := fun n => ENNReal.ne_top_of_tsum_ne_top hne n
  have hH : HasSum (fun n => (a n).toReal) S.disk.totalArea := by
    have := ENNReal.hasSum_toReal hne
    rw [← ENNReal.tsum_toReal_eq ha, ← hs] at this
    exact this
  have hev := (hH.eventually_const_lt (show S.disk.totalArea - ε < S.disk.totalArea by linarith)).exists
  obtain ⟨F, hF⟩ := hev
  refine ⟨F.filter fun n => (S.piece n).isSome, fun n hn => (Finset.mem_filter.1 hn).2, hF.le.trans (le_of_eq ?_)⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  cases hc : S.piece n with
  | none => simp [a, hc]
  | some c =>
    simp only [a, hc, Option.isSome_some, ite_true, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]; rfl

/-! ### The finite side -/

/-- The area unit of a piece in the unit of the disk. -/
lemma unit_ratio {k p : ℕ → ℕ} {s : ℝ} (hs : 0 < s) (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun n => (p n : ℝ) / k n) atTop (𝓝 s)) :
    Tendsto (fun n => S48.areaUnit (k n) / S48.areaUnit (p n)) atTop (𝓝 (s ^ 2)) := by
  have hkr : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hpr : Tendsto (fun n => (p n : ℝ)) atTop atTop := by
    refine (hp.pos_mul_atTop hs hkr).congr' ?_
    filter_upwards [hkr.eventually_gt_atTop 0] with n hn; field_simp
  have hlk := Real.tendsto_log_atTop.comp hkr
  have hlp := Real.tendsto_log_atTop.comp hpr
  -- the logarithms have ratio 1
  have h1 : Tendsto (fun n => Real.log (k n) / Real.log (p n)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n => Real.log ((p n : ℝ) / k n)) atTop (𝓝 (Real.log s)) :=
      (Real.continuousAt_log hs.ne').tendsto.comp hp
    have h3 : Tendsto (fun n => 1 - Real.log ((p n : ℝ) / k n) / Real.log (p n)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (h2.div_atTop hlp)
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hkr.eventually_gt_atTop 0, hpr.eventually_gt_atTop 1] with n h4 h5
    have h6 := Real.log_pos h5
    rw [Real.log_div (by positivity) h4.ne']; field_simp; ring
  have h4 := (h1.pow 2).mul (hp.pow 2)
  rw [one_pow, one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [hkr.eventually_gt_atTop 0, hpr.eventually_gt_atTop 1] with n h5 h6
  have h7 := Real.log_pos h6
  have h8 : (0 : ℝ) < p n := by linarith
  unfold S48.areaUnit S03.v
  field_simp

lemma areaUnit_nonneg (k : ℕ) : 0 ≤ S48.areaUnit k := by unfold S48.areaUnit S03.v; positivity

variable {Ω : Type} [MeasurableSpace Ω]

/-- Different jumps have different steps, for large `n`. -/
lemma steps_ne {T : S48.TreeSpace Ω} {ω : Ω} {L : S48.LevelData} (h : S48.Level T ω L) {i j : ℕ} (hij : i ≠ j)
    (hi : (T.piece ω i).isSome) (hj : (T.piece ω j).isSome) : ∀ᶠ n in atTop, L.step i n ≠ L.step j n := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨cj, hcj⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨-, -, -, -, -, hJ, -⟩ := h
  -- time and side of a piece are those of its jump
  have key : ∀ (m : ℕ) (c : S05.PinchDisk S05.D), T.piece ω m = some c →
      ∃ q, S07.jumpEnumeration (T.path ω) m = some q ∧ c.time = q.1 ∧ c.side = S07.toBool q.2 := by
    intro m c hc
    change (match S07.jumpEnumeration (T.path ω) m with
      | none => none | some j => S07.jumpComponent (T.step ω).branch j.1 j.2) = some c at hc
    cases hq : S07.jumpEnumeration (T.path ω) m with
    | none => rw [hq] at hc; simp at hc
    | some q =>
      rw [hq] at hc
      simp only [S07.jumpComponent] at hc
      split_ifs at hc with hex
      obtain ⟨c', h1, h2, h3⟩ := Nat.find_spec hex
      rw [h1, Option.some.injEq] at hc
      subst hc
      exact ⟨q, rfl, h2, h3⟩
  obtain ⟨qi, h1, h2, h3⟩ := key i ci hci
  obtain ⟨qj, h4, h5, h6⟩ := key j cj hcj
  have hq : qi ≠ qj := fun he => hij ((P142.isJumpEnumeration.2 _).2 i j qj (he ▸ h1) h4)
  have hB : Function.Injective S07.toBool := by intro a b h; cases a <;> cases b <;> simp_all [S07.toBool]
  have hC : Function.Injective S08.continuumSide := by intro a b h; cases a <;> cases b <;> simp_all [S08.continuumSide]
  by_cases ht : ci.time = cj.time
  · have hs : ci.side ≠ cj.side := fun he => hq (Prod.ext (by rw [← h2, ← h5, ht]) (hB (by rw [← h3, ← h6, he])))
    filter_upwards [hJ i ci hci 1 one_pos, hJ j cj hcj 1 one_pos] with n hn hn' he
    obtain ⟨a, ha, s, -, hs1, -, hs2, -⟩ := hn
    obtain ⟨a', ha', s', -, hs1', -, hs2', -⟩ := hn'
    rw [he, hs1', Option.some.injEq] at hs1
    subst hs1
    exact hs (by rw [← ha, ← ha', ← hs2, ← hs2'])
  · have hd : 0 < |(ci.time : ℝ) - cj.time| := abs_pos.2 (sub_ne_zero.2 fun h => ht (NNReal.coe_injective h))
    filter_upwards [hJ i ci hci _ (half_pos hd), hJ j cj hcj _ (half_pos hd)] with n hn hn' he
    obtain ⟨a, -, s, -, -, -, -, -, h7, -⟩ := hn
    obtain ⟨a', -, s', -, -, -, -, -, h7', -⟩ := hn'
    rw [he] at h7
    have h8 := abs_sub_abs_le_abs_sub ((ci.time : ℝ) - cj.time) 0
    have h9 : |(ci.time : ℝ) - cj.time| ≤ |S08.stepTime (L.size n) (L.step j n) - ci.time| +
        |S08.stepTime (L.size n) (L.step j n) - cj.time| := by
      calc |(ci.time : ℝ) - cj.time| = |(S08.stepTime (L.size n) (L.step j n) - cj.time) -
            (S08.stepTime (L.size n) (L.step j n) - ci.time)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_comm _ _).le
    linarith

/-- The perimeter of a piece is the size of its jump. -/
lemma piece_jump {S : S48.StepData} (h : S07.MatchedJumps S.branch) {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : S.piece j = some c) : ∀ a, S07.toBool a = c.side → c.perimeter = |S07.sideJump S.path a c.time| := by
  intro a ha
  have hB : Function.Injective S07.toBool := by intro a b h; cases a <;> cases b <;> simp_all [S07.toBool]
  change (match S07.jumpEnumeration S.path j with
    | none => none | some q => S07.jumpComponent S.branch q.1 q.2) = some c at hc
  cases hq : S07.jumpEnumeration S.path j with
  | none => rw [hq] at hc; simp at hc
  | some q =>
    rw [hq] at hc
    simp only [S07.jumpComponent] at hc
    split_ifs at hc with hex
    obtain ⟨a', h1, -, h2, -⟩ := h.1 _ c hc
    rw [h2, hB (h1.trans ha.symm)]; rfl

/-- The perimeters of the matched pieces. -/
lemma child_ratio {T : S48.TreeSpace Ω} {ω : Ω} {L : S48.LevelData} (h : S48.Level T ω L) {j : ℕ}
    {c : S05.PinchDisk S05.D} (hc : T.piece ω j = some c) :
    Tendsto (fun n => ((L.child j n).1.1 : ℝ) / L.size n) atTop (𝓝 c.perimeter) := by
  obtain ⟨-, hE, -, hG, -, hJ, -⟩ := h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hJ j c hc ε hε] with n hn
  obtain ⟨a, ha, s, -, hs, -, -, -, -, -, h1, -⟩ := hn
  have h2 : (L.child j n).1.1 = s.child := kid_perimeter (hE n) hs
  have h3 := piece_jump hG.2.2.2.2.2.2.1 hc a ha
  rw [Real.dist_eq, h2, h3]; exact h1

/-- **One good sample: the lower limit of the areas is at least the area of the limit disk.** -/
theorem lower_area {T : S48.TreeSpace Ω} {ω : Ω} {L : S48.LevelData} (h : S48.Level T ω L)
    (hA : ∀ j, (T.piece ω j).isSome →
      Tendsto (fun n => S48.finiteArea (L.child j n)) atTop (𝓝 (T.disk (T.shift j ω)).totalArea)) :
    ∀ ε > 0, ∀ᶠ n in atTop, (T.disk ω).totalArea - ε ≤ S48.finiteArea (L.x n) := by
  intro ε hε
  have h' := h
  obtain ⟨hk, hE, -, hG, hR, -, -⟩ := h'
  obtain ⟨F, hF, hle⟩ := area_finite hG (fun n _ => hR n) (half_pos hε)
  have h1 : ∀ᶠ n in atTop, ∀ i ∈ F, ∀ j ∈ F, L.step i n = L.step j n → i = j := by
    refine (eventually_all_finset F).2 fun i hi => (eventually_all_finset F).2 fun j hj => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ _ => hij
    · filter_upwards [steps_ne h hij (hF i hi) (hF j hj)] with n hn he using absurd he hn
  have h2 : Tendsto (fun n => ∑ j ∈ F, S48.areaUnit (L.size n) / S48.areaUnit (L.child j n).1.1 *
      S48.finiteArea (L.child j n)) atTop (𝓝 (∑ j ∈ F, match T.piece ω j with
        | none => 0 | some c => c.perimeter ^ 2 * (T.disk (T.shift j ω)).totalArea)) := by
    refine tendsto_finsetSum F fun j hj => ?_
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hF j hj)
    have e : (match T.piece ω j with
        | none => 0 | some c => c.perimeter ^ 2 * (T.disk (T.shift j ω)).totalArea) =
        c.perimeter ^ 2 * (T.disk (T.shift j ω)).totalArea := by
      rw [show T.piece ω j = some c from hc]
    rw [e]
    exact (unit_ratio (S48.piece_perimeter_pos hG hc) hk (child_ratio h hc)).mul (hA j (hF j hj))
  filter_upwards [h1, h2.eventually_const_lt (sub_lt_self _ (half_pos hε))] with n h3 h4
  have h5 := kids_volume (hE n) F (fun j => L.step j n) h3
  have h6 : ∑ j ∈ F, S48.areaUnit (L.size n) / S48.areaUnit (L.child j n).1.1 * S48.finiteArea (L.child j n) ≤
      S48.finiteArea (L.x n) := by
    calc _ ≤ ∑ j ∈ F, S48.areaUnit (L.size n) * S03.diskVolume (L.child j n).1.2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h7 := areaUnit_nonneg (L.size n)
          unfold S48.finiteArea
          by_cases h8 : S48.areaUnit (L.child j n).1.1 = 0
          · rw [h8]; simp only [div_zero, zero_mul]; positivity
          · apply le_of_eq; field_simp
      _ = S48.areaUnit (L.size n) * ((∑ j ∈ F, S03.diskVolume (L.child j n).1.2 : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ S48.areaUnit (L.size n) * S03.diskVolume (L.x n).1.2 := by
          have h7 := areaUnit_nonneg (L.size n)
          gcongr; exact h5
      _ = _ := mul_comm _ _
  have h7 : (T.disk ω).totalArea - ε / 2 ≤ ∑ j ∈ F, match T.piece ω j with
      | none => 0 | some c => c.perimeter ^ 2 * (T.disk (T.shift j ω)).totalArea := hle
  linarith

/-- **C5, p. 82.** -/
theorem StepArea_of : CriticalFK.S48.StepArea := by
  intro Ω _ T hT k Q hk ⟨hQ, h1, h2⟩ hL
  have hT' := hT
  obtain ⟨-, hd, -, -, -, hu, -⟩ := hT'
  have mX : ∀ n, Measurable fun z : (ℕ → S48.FDisk) × Ω => S48.finiteArea (z.1 n) := fun n =>
    measurable_finiteArea.comp ((measurable_pi_apply n).comp measurable_fst)
  have mA : Measurable fun z : (ℕ → S48.FDisk) × Ω => (T.disk z.2).totalArea :=
    measurable_totalArea.comp (hd.comp measurable_snd)
  refine subsequence mX mA ?_ ?_
  · have e1 : ∀ n, ∫ z, squash (S48.finiteArea (z.1 n)) ∂Q = ∫ x, squash (S48.finiteArea x) ∂S48.finiteLaw (k n) := by
      intro n
      have hn : Measurable fun z : (ℕ → S48.FDisk) × Ω => z.1 n := (measurable_pi_apply n).comp measurable_fst
      have hs : AEStronglyMeasurable (fun x => squash (S48.finiteArea x)) (Q.map fun z => z.1 n) :=
        (squash.continuous.measurable.comp measurable_finiteArea).aestronglyMeasurable
      rw [← h1 n]; exact (integral_map hn.aemeasurable hs).symm
    have e2 : ∫ z, squash (T.disk z.2).totalArea ∂Q = ∫ y, squash (S48.LoopDisk.totalArea y) ∂S48.unitLaw := by
      have hn : Measurable (T.disk ∘ (Prod.snd : (ℕ → S48.FDisk) × Ω → Ω)) := hd.comp measurable_snd
      have hs : AEStronglyMeasurable (fun y => squash (S48.LoopDisk.totalArea y))
          (Q.map (T.disk ∘ (Prod.snd : (ℕ → S48.FDisk) × Ω → Ω))) :=
        (squash.continuous.measurable.comp measurable_totalArea).aestronglyMeasurable
      rw [← hu, ← h2, Measure.map_map hd measurable_snd]; exact (integral_map hn.aemeasurable hs).symm
    simp_rw [e1, e2]
    exact (area_limit squash).comp hk
  · filter_upwards [hL] with z hz
    obtain ⟨L, h3, h4, h5⟩ := hz
    have := lower_area h4 h5
    rwa [h3] at this

end CriticalFK.P483
#print axioms CriticalFK.P483.StepArea_of
