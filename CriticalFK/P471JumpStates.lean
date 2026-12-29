import CriticalFK.P471PostRegular
import CriticalFK.P471IntrinsicClock
import CriticalFK.P114HorizontalMain
import CriticalFK.P151Match

/-! A countable family of length stopping times covers all jumps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S07

theorem pathStop_lengthStop {T : LengthPath → ℝ≥0} (hT : P114.PathStop T) :
    IsLengthStop (fun e : E => T e.lengths) := by
  intro t
  refine MeasurableSpace.measurableSet_iInf.2 fun u => ?_
  obtain ⟨B, hB, he⟩ := hT t
  have hm : Measurable fun w : ℝ≥0 → Split => fun s => w (min s t) :=
    measurable_pi_iff.2 fun s => measurable_pi_apply _
  refine ⟨(fun w : ℝ≥0 → Split => fun s => w (min s t)) ⁻¹' B, hm hB, ?_⟩
  ext e
  have h1 : (fun s => stoppedPath e.lengths u.val (min s t)) = stoppedPath e.lengths t := by
    funext s
    simp only [stoppedPath]
    rw [min_eq_left ((min_le_right s t).trans u.2.le)]
  have h2 : T e.lengths ≤ t ↔ stoppedPath e.lengths t ∈ B := by
    change e.lengths ∈ {z | T z ≤ t} ↔ _
    rw [← he]; rfl
  simp only [mem_preimage, h1]
  exact h2.symm

theorem intrinsic_activity {v : CornerPath} (h : IntrinsicClock v)
    {a b : ℝ≥0} (hab : a < b) (hb : (b : ℝ≥0∞) < v.1) :
    ∃ u ∈ Ioc a b, sideJump v .left u ≠ 0 := by
  by_contra! hno
  have he (ε : ℝ) (hε : 0 < ε) :
      S07.positiveCount v .left ε a = S07.positiveCount v .left ε b := by
    unfold S07.positiveCount
    congr 2
    ext n
    constructor
    · rintro ⟨j, hj, hs, ht, hsize⟩
      exact ⟨j, hj, hs, ht.trans hab.le, hsize⟩
    · rintro ⟨j, hj, hs, ht, hsize⟩
      refine ⟨j, hj, hs, ?_, hsize⟩
      by_contra hn
      rw [hno j.1 ⟨lt_of_not_ge hn, ht⟩] at hsize
      exact (hε.trans hsize).false
  have ha := intrinsic_tendsto h ((ENNReal.coe_le_coe.2 hab.le).trans_lt hb) Side.left
  have hb' := intrinsic_tendsto h hb Side.left
  have hab' : (a : ℝ) = b := tendsto_nhds_unique ha (by
    convert hb' using 1
    funext n
    rw [he _ (by positivity)])
  exact hab.ne (NNReal.coe_injective hab')

theorem measurableSet_activity (L a b : ℝ≥0) :
    MeasurableSet {e : E | Survives e L →
      ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0} := by
  have he : {e : E | Survives e L →
      ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0} =
      (⋂ n : ℕ, P114.quiet L a b (1 / ((n : ℝ) + 1)))ᶜ := by
    ext e
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iInter]
    constructor
    · intro h hq
      obtain ⟨i, u, hu, hne⟩ := h (hq 0).1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
      exact (hq n).2 ⟨i, u, hu, hn⟩
    · intro h hs
      by_contra hno
      refine h fun n => ⟨hs, fun ⟨i, u, hu, hi⟩ => hno ⟨i, u, hu, ?_⟩⟩
      exact abs_pos.1 ((Nat.one_div_pos_of_nat (α := ℝ)).trans hi)
  rw [he]
  exact (MeasurableSet.iInter fun n =>
    P114.measurableSet_quiet L a b Nat.one_div_pos_of_nat).compl

theorem measurableSet_survives_selected {T : E → ℝ≥0} (hT : Measurable T) :
    MeasurableSet {e : E | Survives e (T e) → SelectedJump e (T e)} := by
  have he : {e : E | Survives e (T e) → SelectedJump e (T e)} =
      {e : E | Survives e (T e)}ᶜ ∪ {e | SelectedJump e (T e)} := by
    ext e; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
  rw [he]
  exact (measurableSet_lt (measurable_coe_nnreal_ennreal.comp hT)
    P114.measurable_lifetime).compl.union (P114.measurableSet_selected hT)

theorem matched_selected {b : CriticalBranch} (h : MatchedJumps b)
    {t : ℝ≥0} (ht : Survives b.exploration t)
    (hj : ∃ i, sideValue (jump b.exploration.lengths t) i ≠ 0) :
    SelectedJump b.exploration t := by
  obtain ⟨i, hi⟩ := hj
  obtain ⟨a, rfl⟩ := P151.exists_side i
  have heq : sideValue (jump b.exploration.lengths t) (S07.toBool a) =
      sideJump (branchPath b) a t := P184.jump_eq (branchPath b) a t
  rw [heq] at hi
  have hpos : 0 < t := by
    by_contra hn
    have he : t = 0 := le_antisymm (not_lt.1 hn) bot_le
    exact hi (by rw [he, P151.jump_zero])
  obtain ⟨n, ⟨c, hc, hct, -⟩, -⟩ := h.2 (t, a) ⟨hpos, ht, hi⟩
  exact ⟨n, c, hc, hct⟩

theorem ae_post_regular_all_jumps {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → CriticalBranch}
    (hm : AEMeasurable X μ) (hP : MarkedPastLaw μ X)
    (hreg : ∀ᵐ w ∂μ, CornerRegular (branchPath (X w)))
    (hmatch : ∀ᵐ w ∂μ, MatchedJumps (X w))
    (hclock : ∀ᵐ w ∂μ, IntrinsicClock (branchPath (X w))) :
    ∀ᵐ w ∂μ, ∀ j, IsJump (branchPath (X w)) j →
      ∃ b, (X w).exploration.remaining j.1 = some b ∧ P114.Reg b.disk.1.2.2 := by
  let Y : Ω → E := fun w => (X w).exploration
  have hY : AEMeasurable Y μ := P231.measurable_explore.comp_aemeasurable hm
  let P := μ.map Y
  have hact : ∀ L a b : ℝ≥0, a < b → b ≤ L → ∀ᵐ e ∂P, Survives e L →
      ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0 := by
    intro L a b hab hbL
    refine (ae_map_iff hY (measurableSet_activity L a b)).2 ?_
    filter_upwards [hclock] with w hw hs
    obtain ⟨u, hu, hj⟩ := intrinsic_activity hw hab ((ENNReal.coe_le_coe.2 hbL).trans_lt hs)
    have heq : sideValue (jump (Y w).lengths u) (S07.toBool Side.left) =
        sideJump (branchPath (X w)) Side.left u := P184.jump_eq (branchPath (X w)) Side.left u
    exact ⟨S07.toBool Side.left, u, hu, by rwa [heq]⟩
  have hsel : ∀ T : E → ℝ≥0, Measurable T →
      (∀ᵐ e ∂P, Survives e (T e) → ∃ i, sideValue (jump e.lengths (T e)) i ≠ 0) →
      ∀ᵐ e ∂P, Survives e (T e) → SelectedJump e (T e) := by
    intro T hT hj
    refine (ae_map_iff hY (measurableSet_survives_selected hT)).2 ?_
    filter_upwards [hmatch, ae_of_ae_map hY hj] with w hw hjw hs
    exact matched_selected hw hs (hjw hs)
  have hf := fun j : ℚ × ℕ × ℕ => P114.exists_state hact hsel (j.1 : ℝ).toNNReal
    j.2.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := j.2.2))
  choose T hadm hfirst using hf
  have hg (j : ℚ × ℕ × ℕ) : ∀ᵐ w ∂μ, (j.1 : ℝ).toNNReal < j.2.1 →
      Survives (Y w) (T j (Y w)) →
      ∃ b, (Y w).remaining (T j (Y w)) = some b ∧ P114.Reg b.disk.1.2.2 := by
    by_cases hq : (j.1 : ℝ).toNNReal < j.2.1
    · obtain ⟨⟨T0, hT0, he⟩, -, hj⟩ := (hfirst j hq).1
      have ht : IsLengthStop (T j) := by rw [he]; exact pathStop_lengthStop hT0
      exact (ae_stopping_post_regular hm hP hreg ht (ae_of_ae_map hY hj)).mono
        fun w hw _ => hw
    · exact ae_of_all _ fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.2 hg] with w hw j hj
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 hj.2.2)
  obtain ⟨N, hN⟩ := exists_nat_ge j.1
  obtain ⟨q, hq, hmin⟩ := P114.exists_rat_before (Y w).lengths hj.1 N
    (Nat.one_div_pos_of_nat (α := ℝ) (n := m))
  have heq : sideValue (jump (Y w).lengths j.1) (S07.toBool j.2) =
      sideJump (branchPath (X w)) j.2 j.1 := P184.jump_eq (branchPath (X w)) j.2 j.1
  have he := (hfirst (q, N, m) (hq.trans_le hN)).2 (Y w) j.1 (toBool j.2)
    ⟨hq, hN⟩ (by rwa [heq]) hmin
  have hp := hw (q, N, m) (hq.trans_le hN)
  rw [he] at hp
  exact hp hj.2.1

#print axioms ae_post_regular_all_jumps
end CriticalFK.P471
