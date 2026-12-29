import CriticalFK.P662Raw
import CriticalFK.P149CornerLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P662
open F04 S07

lemma distinct_shiftstop {w : RawPath} (hw : JumpDistinct w ⊤) (H : ℝ≥0) (z : ℝ × ℝ) :
    JumpDistinct (P145.stopPath H (P145.shiftPath z w)) H := by
  intro j hj k hk he
  have hjH : j.1 < H := ENNReal.coe_lt_coe.1 hj.2.1
  have hkH : k.1 < H := ENNReal.coe_lt_coe.1 hk.2.1
  have ej := P149.jump_shiftstop hjH z w j.2
  have ek := P149.jump_shiftstop hkH z w k.2
  refine hw ⟨hj.1, ENNReal.coe_lt_top, ?_⟩ ⟨hk.1, ENNReal.coe_lt_top, ?_⟩ ?_
  · change sideJump (0, w) j.2 j.1 ≠ 0
    rw [← ej]
    exact hj.2.2
  · change sideJump (0, w) k.2 k.1 ≠ 0
    rw [← ek]
    exact hk.2.2
  · simpa only [ej, ek] using he

lemma accum_shiftstop {w : RawPath} (hw : Accum w) {H : ℝ≥0} (hH : 0 < H) (z : ℝ × ℝ) :
    Accum (P145.stopPath H (P145.shiftPath z w)) :=
  accum_congr_local hH (fun t ht => (P149.jump_shiftstop ht z w .left).symm) hw

/-- Both jump facts pass through the locally absolutely continuous corner transform. -/
theorem corner_good {P : Measure RawPath} (hP : IsRawCauchyLaw P)
    {Q : Measure CornerPath} {z : ℝ × ℝ} (hQ : S07.IsCornerTransform P z Q) :
    ∀ᵐ v ∂ Q, JumpDistinct v.2 v.1 ∧
      {j : ℝ≥0 × Side | IsJump v j}.Infinite := by
  have hD (H : ℝ≥0) : ∀ᵐ v ∂ Q, (H : ℝ≥0∞) < v.1 →
      JumpDistinct (P145.stopPath H v.2) H := by
    have h := P149.corner_prefix_avoids hQ H
      (B := {w | JumpDistinct w H}ᶜ)
      (fun μ _ => (jumpDistinct_null H μ).compl)
      ((raw_good hP).mono fun w hw => not_not.mpr (distinct_shiftstop hw.1 H z))
    simpa only [Set.mem_compl_iff, mem_setOf_eq, not_not] using h
  have hA (H : ℝ≥0) : ∀ᵐ v ∂ Q, 0 < H → (H : ℝ≥0∞) < v.1 →
      Accum (P145.stopPath H v.2) := by
    by_cases hH : 0 < H
    · exact (P149.corner_prefix_avoids hQ H (B := {w | Accum w}ᶜ)
        (fun μ _ => (accum_null μ).compl)
        ((raw_good hP).mono fun w hw => not_not.mpr (accum_shiftstop hw.2 hH z))).mono
          fun v hv _ hsurv => not_not.mp (hv hsurv)
    · exact .of_forall fun _ hp => False.elim (hH hp)
  let D := TopologicalSpace.denseSeq ℝ≥0
  filter_upwards [ae_all_iff.2 (fun n : ℕ => hD (D n)),
    ae_all_iff.2 (fun n : ℕ => hA (D n)), hQ.2.2.1] with v hvD hvA hv
  have horizon (t : ℝ≥0) (ht : (t : ℝ≥0∞) < v.1) :
      ∃ n, t < D n ∧ (D n : ℝ≥0∞) < v.1 := by
    have ht' : t < v.1.toNNReal := ENNReal.coe_lt_coe.1
      (by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using ht)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.2 ht')
    exact ⟨n, hn.1, by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using
      ENNReal.coe_lt_coe.2 hn.2⟩
  refine ⟨?_, ?_⟩
  · intro j hj k hk he
    obtain ⟨n, hn, hnT⟩ := horizon (max j.1 k.1) (by simpa using max_lt hj.2.1 hk.2.1)
    have hjn := (le_max_left j.1 k.1).trans_lt hn
    have hkn := (le_max_right j.1 k.1).trans_lt hn
    refine hvD n hnT ⟨hj.1, ENNReal.coe_lt_coe.2 hjn, ?_⟩
      ⟨hk.1, ENNReal.coe_lt_coe.2 hkn, ?_⟩ ?_
    · change jump (P145.stopPath (D n) v.2) j.2 j.1 ≠ 0
      rw [jump_stop hjn]
      exact hj.2.2
    · change jump (P145.stopPath (D n) v.2) k.2 k.1 ≠ 0
      rw [jump_stop hkn]
      exact hk.2.2
    · simpa only [jump_stop hjn, jump_stop hkn] using he
  · obtain ⟨n, hn, hnT⟩ := horizon 0 (by simpa using hv.2.1)
    have hi := accum_infinite (hvA n hn hnT) hn
    have hinj : Set.InjOn (fun t : ℝ≥0 => (t, Side.left))
        {t | t ∈ Ioo 0 (D n) ∧ jump (P145.stopPath (D n) v.2) .left t ≠ 0} :=
      fun _ _ _ _ he => congrArg Prod.fst he
    apply (hi.image hinj).mono
    rintro j ⟨t, ⟨ht, hj⟩, rfl⟩
    refine ⟨ht.1, (ENNReal.coe_lt_coe.2 ht.2).trans hnT, ?_⟩
    change jump v.2 .left t ≠ 0
    simpa only [jump_stop ht.2] using hj

end CriticalFK.P662
