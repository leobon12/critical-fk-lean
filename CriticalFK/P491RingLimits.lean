import CriticalFK.P491JumpLimits
import CriticalFK.P491RingRanks

/-! Both ring perimeters and the cyclic letter ranks at a fixed jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P491
open S48 S08 S09 P187 F14

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}
  {𝒱 : Ultrafilter ℕ}

lemma jump_face_limits (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop)
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d)
    {s : ℕ → F14.Side} {runs : ℕ → List ℕ}
    (hr : ∀ᶠ n in 𝒱, (L.word n)[L.step j n]? = some (.face (s n) (runs n))) :
    d.positive = true ∧
    Tendsto (fun n => ((runs n).length : ℝ) / L.size n) 𝒱 (𝓝 d.perimeter) ∧
    Tendsto (fun n => ((runs n).sum : ℝ) / L.size n) 𝒱 (𝓝 d.perimeter) ∧
    ∀ ε > 0, ∀ᶠ n in 𝒱, ¬ RingDiscrepancy (runs n) ε := by
  obtain ⟨a,_,hJ⟩ := exists_isJ hL.2.2.2.1 hj
  have hincr : Tendsto (fun n => (((runs n).length : ℝ) - 2) / L.size n) 𝒱
      (𝓝 (S07.sideJump (T.path ω) a d.time)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hr,h𝒱 (jump_near hL hj hJ hε)] with n hn ⟨v,c,hv,_,_,_,_,hd,_⟩
    obtain rfl := Option.some.inj (hn.symm.trans hv)
    simpa [Step.increment, Real.dist_eq] using hd
  have hinv : Tendsto (fun n => 1 / (L.size n : ℝ)) 𝒱 (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (size_lim hL)).mono_left h𝒱
  have hlen := hincr.add (hinv.const_mul 2)
  simp only [mul_zero,add_zero] at hlen
  have hlen : Tendsto (fun n => ((runs n).length : ℝ) / L.size n) 𝒱
      (𝓝 (S07.sideJump (T.path ω) a d.time)) :=
    hlen.congr (fun n => by ring)
  have hp : 0 < S07.sideJump (T.path ω) a d.time :=
    lt_of_le_of_ne (ge_of_tendsto' hlen (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      hJ.jump.2.2.symm
  have hper0 : d.perimeter = |S07.sideJump (T.path ω) a d.time| := hJ.per
  have hper : S07.sideJump (T.path ω) a d.time = d.perimeter :=
    (hper0.trans (abs_of_pos hp)).symm
  rw [hper] at hlen
  refine ⟨hJ.pos.mpr hp,hlen,?_,?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hr,h𝒱 (jump_near hL hj hJ hε)] with n hn ⟨v,c,hv,_,_,_,_,_,hd,_⟩
    obtain rfl := Option.some.inj (hn.symm.trans hv)
    simpa only [Step.child,Real.dist_eq,← hper0] using hd
  · intro ε hε
    filter_upwards [hr,h𝒱 (jump_near hL hj hJ hε)] with n hn ⟨v,c,hv,_,_,_,_,_,_,_,hd⟩
    obtain rfl := Option.some.inj (hn.symm.trans hv)
    exact hd

lemma jump_positive_face (hL : Level T ω L) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) (hp : d.positive = true) :
    ∀ᶠ n in atTop, ∃ s runs, (L.word n)[L.step j n]? = some (.face s runs) := by
  obtain ⟨a,_,hJ⟩ := exists_isJ hL.2.2.2.1 hj
  filter_upwards [jump_near hL hj hJ one_pos] with n ⟨v,c,hv,_,_,hs,_⟩
  have hpos : 0 < (v.increment : ℝ) :=
    sign_eq_one_iff.mp (hs.trans (sign_pos (hJ.pos.mp hp)))
  cases v with
  | face s runs => exact ⟨s,runs,hv⟩
  | bridge s k =>
    simp [Step.increment] at hpos
    linarith [Nat.cast_nonneg (α := ℝ) k]

lemma jump_ring_rank_limit (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop)
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d)
    {s : ℕ → F14.Side} {runs : ℕ → List ℕ}
    (hr : ∀ᶠ n in 𝒱, (L.word n)[L.step j n]? = some (.face (s n) (runs n)))
    (hlen : ∀ᶠ n in 𝒱, 0 < (runs n).length)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in 𝒱, m n ≤ (I01.runWord (s n) (runs n)).length) :
    Tendsto (fun n => (Rank.ct (I01.runWord (s n) (runs n)) false (m n) : ℝ) / (runs n).length -
      (Rank.ct (I01.runWord (s n) (runs n)) true (m n) : ℝ) / (runs n).length) 𝒱 (𝓝 0) := by
  obtain ⟨_,hl,_,hd⟩ := jump_face_limits hL h𝒱 hj hr
  have hp := piece_perimeter_pos hL.2.2.2.1 hj
  have hinv : Tendsto (fun n => 1 / ((runs n).length : ℝ)) 𝒱 (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (size_lim hL)).mono_left h𝒱).div hl hp.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hlen] with n hn
    have h1 : (L.size n : ℝ) ≠ 0 := (zero_lt_one.trans (size_one hL n)).ne'
    have h2 : ((runs n).length : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (1 / (L.size n : ℝ)) / (((runs n).length : ℝ) / L.size n) = _
    field_simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hm,hlen,hd (ε/4) (by positivity),hinv.eventually (gt_mem_nhds (half_pos hε))]
    with n hm hn hd hi
  rw [Real.dist_eq,sub_zero]
  exact (Rank.ring_counts hd (s n) hn hm).trans_lt (by linarith)

end CriticalFK.P491
