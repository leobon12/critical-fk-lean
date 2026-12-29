import CriticalFK.P183Labels
import CriticalFK.P143Contour
import CriticalFK.S48DefsLimit

/-! P2064: the label map of a frontier. Labels of small height are near the target (`low_label`); states which converge with
their time and their side length converge as states (`state_lim`, `label_lim`). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2064
open S07 S09

variable {D : Type} {b : S07.Branch D}

theorem near_before (v : CornerPath) (a : Side) (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    ∃ s < t, contourBefore v a t - δ < contourAfter v a s := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  obtain ⟨s, h1, h2⟩ := (((P183.tendsto_after v a t).eventually (lt_mem_nhds (sub_lt_self _ hδ))).and self_mem_nhdsWithin).exists
  exact ⟨s, h2, h1⟩

/-- A state with converging time tends to the state before or after the limit. -/
theorem state_lim (hb : LabelInput b) {ι : Type*} {U : Ultrafilter ι} {a : Side} {t : ℝ≥0} {post : Bool} (ht : (t : ℝ≥0∞) < (branchPath b).1)
    (h0 : post = false → 0 < t) {s : ι → ℝ≥0} {p : ι → Bool} (hs : ∀ᶠ n in U, (s n : ℝ≥0∞) < (branchPath b).1 ∧ (p n = false → 0 < s n))
    (h1 : Tendsto (fun n => (s n : ℝ)) U (𝓝 t))
    (h2 : Tendsto (fun n => stateHeight (branchPath b) a (s n) (p n)) U (𝓝 (stateHeight (branchPath b) a t post))) :
    Tendsto (fun n => stateCoordinate (branchPath b) a (s n) (p n)) U (𝓝 (stateCoordinate (branchPath b) a t post)) := by
  set v := branchPath b with hv
  have hm : ∀ (q : Bool) {r : ℝ≥0}, (r : ℝ≥0∞) < v.1 → 1 ≤ stateCoordinate v a r q ∧ stateCoordinate v a r q < contourEnd v a :=
    fun q _ hr => P183.coordinate_mem hb a q hr
  have hle : ∀ q : Bool, ∀ r, contourBefore v a r ≤ stateCoordinate v a r q ∧ stateCoordinate v a r q ≤ contourAfter v a r := fun q r => by
    have := P183.before_le_after v a r
    cases q <;> simp [stateCoordinate, this]
  have hs1 : Tendsto s U (𝓝 t) := NNReal.tendsto_coe.1 h1
  -- one of the two copies
  have key : ∃ q : Bool, (q = false → 0 < t) ∧ Tendsto (fun n => stateCoordinate v a (s n) (p n)) U (𝓝 (stateCoordinate v a t q)) := by
    by_cases c1 : ∀ᶠ n in U, t < s n
    · refine ⟨true, by simp, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((P143.tendsto_after_right v a t).comp (tendsto_nhdsWithin_iff.2 ⟨hs1, c1⟩)) ?_ (Eventually.of_forall fun n => (hle (p n) (s n)).2)⟩
      filter_upwards [c1] with n hn
      exact ((P183.after_lt_before v a hn).trans_le (hle (p n) (s n)).1).le
    · by_cases c2 : ∀ᶠ n in U, s n < t
      · have ht0 : 0 < t := by obtain ⟨n, hn⟩ := c2.exists; exact pos_of_gt hn
        refine ⟨false, fun _ => ht0, tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
        · obtain ⟨r, r1, r2⟩ := near_before v a t (sub_pos.2 hx) ht0
          filter_upwards [hs1.eventually (lt_mem_nhds r1)] with n hn
          have := (P183.after_lt_before v a hn).trans_le (hle (p n) (s n)).1
          simp only [stateCoordinate, Bool.false_eq_true, ite_false] at r2 this ⊢
          linarith
        · filter_upwards [c2] with n hn
          exact ((hle (p n) (s n)).2.trans_lt (P183.after_lt_before v a hn)).trans hx
      · have c3 : ∀ᶠ n in U, s n = t := by
          filter_upwards [Ultrafilter.eventually_not.2 c1, Ultrafilter.eventually_not.2 c2] with n h3 h4
          exact le_antisymm (not_lt.1 h3) (not_lt.1 h4)
        by_cases c4 : ∀ᶠ n in U, p n = true
        · exact ⟨true, by simp, tendsto_const_nhds.congr' (by filter_upwards [c3, c4] with n h3 h4; rw [h3, h4])⟩
        · have c5 := Ultrafilter.eventually_not.2 c4
          refine ⟨false, fun _ => ?_, tendsto_const_nhds.congr' (by filter_upwards [c3, c5] with n h3 h4; rw [h3, Bool.eq_false_iff.2 h4])⟩
          obtain ⟨n, h3, h4, h5⟩ := (c3.and (c5.and hs)).exists
          rw [← h3]; exact h5.2 (by simpa using h4)
  obtain ⟨q, hq, hlim⟩ := key
  -- the heights agree
  have m1 := hm q ht
  have hc := (hb.2.2.2 a).1 (stateCoordinate v a t q) ⟨zero_le_one.trans m1.1, m1.2.le⟩
  have hlim' : Tendsto (fun n => stateCoordinate v a (s n) (p n)) U (𝓝[Icc 0 (contourEnd v a)] (stateCoordinate v a t q)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, hs.mono fun n hn => ⟨zero_le_one.trans (hm (p n) hn.1).1, (hm (p n) hn.1).2.le⟩⟩
  have h3 : Tendsto (fun n => stateHeight v a (s n) (p n)) U (𝓝 (contourHeight v a (stateCoordinate v a t q))) :=
    (hc.tendsto.comp hlim').congr' (hs.mono fun n hn => P183.height_state hb a (p n) hn.1 hn.2)
  have h4 := tendsto_nhds_unique h3 h2
  rw [P183.height_state hb a q ht hq] at h4
  suffices h : stateCoordinate v a t q = stateCoordinate v a t post by rwa [h] at hlim
  by_contra hne
  have hj : contourBefore v a t < contourAfter v a t := by
    refine (P183.before_le_after v a t).lt_of_ne fun he => hne ?_
    cases q <;> cases post <;> simp [stateCoordinate, he]
  have hJ := P143.jump_of_lt hj
  refine hJ.2.2 ?_
  unfold sideJump
  cases q <;> cases post <;> simp [stateHeight] at h4 hne ⊢ <;> linarith

variable (hb : LabelInput b)
include hb

theorem label_dom {a : Side} {t : ℝ≥0} {post : Bool} {h : ℝ} (ht : (t : ℝ≥0∞) < (branchPath b).1) (h0 : post = false → 0 < t) (h1 : 0 ≤ h)
    (h2 : h ≤ stateHeight (branchPath b) a t post) : 0 ≤ stateCoordinate (branchPath b) a t post ∧
      stateCoordinate (branchPath b) a t post ≤ contourEnd (branchPath b) a ∧ 0 ≤ h ∧
      h ≤ contourHeight (branchPath b) a (stateCoordinate (branchPath b) a t post) := by
  have m1 := P183.coordinate_mem hb a post ht
  exact ⟨zero_le_one.trans m1.1, m1.2.le, h1, by rw [P183.height_state hb a post ht h0]; exact h2⟩

/-- **Labels converge with time, side length and height.** -/
theorem label_lim {ι : Type*} {l : Filter ι} {a : Side} {t : ℝ≥0} {post : Bool} {h : ℝ} (ht : (t : ℝ≥0∞) < (branchPath b).1)
    (h0 : post = false → 0 < t) (hh : 0 ≤ h) (hh' : h ≤ stateHeight (branchPath b) a t post) {s : ι → ℝ≥0} {p : ι → Bool} {k : ι → ℝ}
    (hs : ∀ᶠ n in l, (s n : ℝ≥0∞) < (branchPath b).1 ∧ (p n = false → 0 < s n) ∧ 0 ≤ k n ∧ k n ≤ stateHeight (branchPath b) a (s n) (p n))
    (h1 : Tendsto (fun n => (s n : ℝ)) l (𝓝 t)) (h2 : Tendsto (fun n => stateHeight (branchPath b) a (s n) (p n)) l (𝓝 (stateHeight (branchPath b) a t post)))
    (h3 : Tendsto k l (𝓝 h)) : Tendsto (fun n => Bstate b a (s n) (p n) (k n)) l (𝓝 (Bstate b a t post h)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hsU := hs.filter_mono hU
  have h4 := state_lim hb ht h0 (hsU.mono fun n hn => ⟨hn.1, hn.2.1⟩) (h1.mono_left hU) (h2.mono_left hU)
  have hc := (P183.D5_B_of D b hb).2.1 a
  let z : BranchPrefixDomain b a := ⟨(stateCoordinate (branchPath b) a t post, h), label_dom hb ht h0 hh hh'⟩
  let y : ι → BranchPrefixDomain b a := fun n => if g : _ then ⟨(stateCoordinate (branchPath b) a (s n) (p n), k n), g⟩ else z
  have hy : ∀ᶠ n in (U : Filter ι), (y n).1 = (stateCoordinate (branchPath b) a (s n) (p n), k n) := by
    filter_upwards [hsU] with n hn
    simp only [y]; rw [dite_eq_left (label_dom hb hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
  have hz : Tendsto y U (𝓝 z) := tendsto_subtype_rng.2 ((h4.prodMk_nhds (h3.mono_left hU)).congr' (hy.mono fun n hn => hn.symm))
  refine ((hc.tendsto z).comp hz).congr' (hy.mono fun n hn => ?_)
  change B b a (y n).1.1 (y n).1.2 = _
  rw [hn]; rfl

/-- **Labels of small height are near the target.** -/
theorem low_label {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (a : Side) (t : ℝ≥0) (post : Bool) (h : ℝ), (t : ℝ≥0∞) < (branchPath b).1 →
    (post = false → 0 < t) → 0 ≤ h → h ≤ stateHeight (branchPath b) a t post → h < δ →
      dist (Bstate b a t post h) (b.parent.chart b.parent.target) < ε := by
  by_contra hcon
  push Not at hcon
  choose a t post h h1 h2 h3 h4 h5 h6 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨A, hA⟩ : ∃ A : Side, ∀ᶠ n in (U : Filter ℕ), a n = A := by
    by_cases c : ∀ᶠ n in (U : Filter ℕ), a n = .left
    · exact ⟨_, c⟩
    · exact ⟨.right, (Ultrafilter.eventually_not.2 c).mono fun n hn => by cases hx : a n <;> simp_all⟩
  set v := branchPath b
  let u : ℕ → ℝ := fun n => stateCoordinate v (a n) (t n) (post n)
  have hu : ∀ n, _ := fun n => label_dom hb (h1 n) (h2 n) (h3 n) (h4 n)
  obtain ⟨x, hx, hlim⟩ : ∃ x ∈ Icc 0 (contourEnd v A), Tendsto u U (𝓝 x) :=
    isCompact_Icc.ultrafilter_le_nhds' (U.map u) (hA.mono fun n hn => by rw [← hn]; exact ⟨(hu n).1, (hu n).2.1⟩)
  have hh : Tendsto h U (𝓝 0) := squeeze_zero (fun n => h3 n) (fun n => (h5 n).le) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU)
  have hc := (P183.D5_B_of D b hb).2.1 A
  have hx0 : 0 ≤ contourHeight v A x := P183.height_nonneg hb.1 A hx.1
  let z : BranchPrefixDomain b A := ⟨(x, 0), hx.1, hx.2, le_rfl, hx0⟩
  let y : ℕ → BranchPrefixDomain b A := fun n => if g : _ then ⟨(u n, h n), g⟩ else z
  have hy : ∀ᶠ n in (U : Filter ℕ), (y n).1 = (u n, h n) := by
    filter_upwards [hA] with n hn
    have g := hu n
    simp only [y]; rw [dite_eq_left (by rw [← hn]; exact g)]
  have hz : Tendsto y U (𝓝 z) := tendsto_subtype_rng.2 ((hlim.prodMk_nhds hh).congr' (hy.mono fun n hn => hn.symm))
  have h7 : Tendsto (fun n => Bstate b (a n) (t n) (post n) (h n)) U (𝓝 (b.parent.chart b.parent.target)) := by
    rw [← (P183.D5_B_of D b hb).2.2.1 A x hx.1 hx.2 hx0]
    refine ((hc.tendsto z).comp hz).congr' ?_
    filter_upwards [hy, hA] with n hn hn'
    change B b A (y n).1.1 (y n).1.2 = _
    rw [hn]; simp only [u, Bstate, hn']; rfl
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 h7 ε hε).exists
  exact absurd hn (not_lt.2 (h6 n))

end CriticalFK.P2064
