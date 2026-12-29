import CriticalFK.P164Fork
import CriticalFK.P166Discrete
import CriticalFK.P165Path

/-! At a strict swallowing the discrete fork is made exactly at the time which every good
time change assigns to the swallowing time. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14

/-- Hypotheses on the parent route and the request. -/
structure Swallows (P : ℕ → ℝ) (b : ℕ → SideLengths) (w : ℕ → PeelingSequence)
    (v : S07.CornerPath) (a : Side) (h : ℕ → ℕ) (u : ℝ) (τ : ℝ≥0) : Prop where
  one : ∀ n, 1 < P n
  top : Tendsto P atTop atTop
  marked : MarkedPreterminal P b w v
  lim : Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 u)
  inside : ∀ᶠ n in atTop, h n < (b n).get a
  strict : StrictSwallow v (continuumSide a) u
  time : swallowingTime v (continuumSide a) u = τ
  pos : 0 < S07.sidePath v (continuumSide a) τ

lemma mesh_succ {P : ℝ} (hP : 1 < P) (i : ℕ) :
    (((i + 1 : ℕ) * P164.mesh P : ℝ≥0) : ℝ) = stepTime P i := by
  have hp := P164.peelingTime_pos hP
  rw [NNReal.coe_mul, NNReal.coe_natCast, P164.mesh, Real.coe_toNNReal _ (by positivity), mul_one_div,
    stepTime]
  push_cast; rfl

lemma mesh_tendsto {P : ℕ → ℝ} (h1 : ∀ n, 1 < P n) (h : Tendsto P atTop atTop) :
    Tendsto (fun n => ((P164.mesh (P n) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 := (h2.comp h).mul_const (2 / Real.pi ^ 2)
  rw [zero_mul] at h3
  refine h3.congr fun n => ?_
  have hp := P164.peelingTime_pos (h1 n)
  have h4 : P n ≠ 0 := by have := h1 n; positivity
  have h5 : Real.log (P n) ≠ 0 := (Real.log_pos (h1 n)).ne'
  rw [P164.mesh, Real.coe_toNNReal _ (by positivity), F05.peelingTime]
  simp only [Function.comp_apply]
  field_simp

variable {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}
  {a : Side} {h : ℕ → ℕ} {u : ℝ} {τ : ℝ≥0}

lemma fork_here (hτ : swallowingTime v (continuumSide a) u = τ) :
    S07.coordinate (continuumSide a) (forkSplit v a u) = S07.sideLeft v (continuumSide a) τ - u := by
  unfold forkSplit
  rw [hτ, ENNReal.toNNReal_coe]
  cases a <;> rfl

lemma fork_other (hτ : swallowingTime v (continuumSide a) u = τ) :
    S07.coordinate (continuumSide a.other) (forkSplit v a u) =
      u - S07.sidePath v (continuumSide a) τ := by
  unfold forkSplit
  rw [hτ, ENNReal.toNNReal_coe]
  cases a <;> rfl

namespace Swallows
variable (S : Swallows P b w v a h u τ)
include S

lemma time_lt : (τ : ℝ≥0∞) < v.1 := S.time ▸ S.strict.1
lemma time_pos : 0 < τ := by
  have := S.strict.2.1; rw [S.time] at this; exact_mod_cast this
lemma left_gt : u < S07.sideLeft v (continuumSide a) τ := by
  have := S.strict.2.2.1; rwa [S.time, ENNReal.toNNReal_coe] at this
lemma value_lt : S07.sidePath v (continuumSide a) τ < u := by
  have := S.strict.2.2.2.1; rwa [S.time, ENNReal.toNNReal_coe] at this

/-- Uniform gap before the swallowing time. -/
lemma gap : ∃ ε > (0 : ℝ), ∀ t < τ, u + ε ≤ S07.sidePath v (continuumSide a) t := by
  have hcomp := S.strict.2.2.2.2
  rw [S.time] at hcomp
  have hL := S.left_gt
  set L := S07.sideLeft v (continuumSide a) τ
  have hl : Tendsto (S07.sidePath v (continuumSide a)) (𝓝[<] τ) (𝓝 L) :=
    (P165.side_cadlag v _).tendsto_nhdsLT_leftLim τ
  obtain ⟨g, hg, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' S.time_pos).mp
    (hl.eventually_const_lt (show (u + L) / 2 < L by linarith))
  obtain ⟨r, hr1, hr2⟩ := exists_between (show g < τ from hg)
  obtain ⟨ε, hε, hr⟩ := hcomp r (ENNReal.coe_lt_coe.mpr hr2)
  refine ⟨min ε ((L - u) / 2), lt_min hε (by linarith), fun t ht => ?_⟩
  rcases le_or_gt t r with h1 | h1
  · linarith [(hr t h1).1, min_le_left ε ((L - u) / 2)]
  · have : (u + L) / 2 < S07.sidePath v (continuumSide a) t := hsub ⟨hr1.trans h1, ht⟩
    linarith [min_le_right ε ((L - u) / 2)]

/-- The discrete fork, with all scaling limits on the side `a`. -/
theorem exists_fork : ∃ (i : ℕ → ℕ) (d : ℕ → SideLengths) (j : ℕ → ℕ) (c : ℕ → SideLengths),
    (∀ᶠ n in atTop, ForkAt (b n) (w n) a (h n) (i n) (d n) (j n) (c n) ∧
      forkData (b n) (w n) a (h n) =
        some (i n, c n, .bridge a.other ((d n).perimeter - j n - 2))) ∧
    Tendsto (fun n => stepTime (P n) (i n)) atTop (𝓝 (τ : ℝ)) ∧
    Tendsto (fun n => ((c n).left : ℝ) / P n) atTop (𝓝 (forkSplit v a u).1) ∧
    Tendsto (fun n => ((c n).right : ℝ) / P n) atTop (𝓝 (forkSplit v a u).2) ∧
    Tendsto (fun n => ((d n).get a : ℝ) / P n) atTop (𝓝 (S07.sideLeft v (continuumSide a) τ)) ∧
    Tendsto (fun n => (j n : ℝ) / P n) atTop
      (𝓝 (S07.sideLeft v (continuumSide a) τ - S07.sidePath v (continuumSide a) τ)) := by
  have hpos := S.pos
  obtain ⟨i, c, s, h1, h2, h3, h4⟩ := P164.fork_transmission S.one S.top S.marked S.lim S.strict
    (by rw [S.time, ENNReal.toNNReal_coe]; exact hpos)
  rw [S.time, ENNReal.toNNReal_coe] at h2
  have hex : ∀ n, ∃ d j, forkData (b n) (w n) a (h n) = some (i n, c n, s n) →
      ForkAt (b n) (w n) a (h n) (i n) d j (c n) ∧ s n = .bridge a.other (d.perimeter - j - 2) := by
    intro n
    by_cases hf : forkData (b n) (w n) a (h n) = some (i n, c n, s n)
    · obtain ⟨d, j, hd⟩ := fork_spec hf
      exact ⟨d, j, fun _ => hd⟩
    · exact ⟨⟨0, 0⟩, 0, fun h => absurd h hf⟩
  choose d j hd using hex
  have hev : ∀ᶠ n in atTop, ForkAt (b n) (w n) a (h n) (i n) (d n) (j n) (c n) ∧
      forkData (b n) (w n) a (h n) = some (i n, c n, .bridge a.other ((d n).perimeter - j n - 2)) := by
    filter_upwards [h1] with n hn
    obtain ⟨F, e⟩ := hd n hn
    exact ⟨F, e ▸ hn⟩
  have hca : Tendsto (fun n => ((c n).get a : ℝ) / P n) atTop
      (𝓝 (S07.sideLeft v (continuumSide a) τ - u)) := by
    rw [← fork_here S.time]
    cases a
    · exact h3
    · exact h4
  have hco : Tendsto (fun n => ((c n).get a.other : ℝ) / P n) atTop
      (𝓝 (u - S07.sidePath v (continuumSide a) τ)) := by
    rw [← fork_other S.time]
    cases a
    · exact h4
    · exact h3
  have h1P := P164.tendsto_const_div S.top 1
  have hda : Tendsto (fun n => ((d n).get a : ℝ) / P n) atTop
      (𝓝 (S07.sideLeft v (continuumSide a) τ)) := by
    have := (hca.add S.lim).add h1P
    rw [show S07.sideLeft v (continuumSide a) τ - u + u + 0 = S07.sideLeft v (continuumSide a) τ by
      ring] at this
    refine this.congr' ?_
    filter_upwards [hev] with n hn
    have e1 := hn.1.here
    have e2 := hn.1.high
    have : ((d n).get a : ℝ) = (c n).get a + h n + 1 := by
      have : (d n).get a = (c n).get a + h n + 1 := by omega
      exact_mod_cast this
    rw [this]; ring
  refine ⟨i, d, j, c, hev, h2, h3, h4, hda, ?_⟩
  have := ((hco.add hda).sub S.lim).add h1P
  rw [show u - S07.sidePath v (continuumSide a) τ + S07.sideLeft v (continuumSide a) τ - u + 0 =
    S07.sideLeft v (continuumSide a) τ - S07.sidePath v (continuumSide a) τ by ring] at this
  refine this.congr' ?_
  filter_upwards [hev] with n hn
  have e1 := hn.1.other
  have e2 := hn.1.high
  have e3 := hn.1.low
  have e4 := hn.1.size
  have : (j n : ℝ) = (c n).get a.other + (d n).get a - h n + 1 := by
    have : j n + h n = (c n).get a.other + (d n).get a + 1 := by omega
    have : (j n : ℝ) + h n = (c n).get a.other + (d n).get a + 1 := by exact_mod_cast this
    linarith
  rw [this]; ring
end Swallows

end CriticalFK.P166
