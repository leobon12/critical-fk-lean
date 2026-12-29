import CriticalFK.P469Nest
import CriticalFK.P469Path
import CriticalFK.P142Link

/-! Every identified cell is a jump of the prescribed side, size and sign. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

lemma cell_nonempty_address {s : IGBlueprint.Side} {x : S44.Duo}
    {σ : List ℕ} {v : S44.Node} (hv : S44.cell s x σ = some v) : σ ≠ [] := by
  intro h
  simp [S44.cell, h] at hv

lemma cell_nest_some {s : IGBlueprint.Side} {x : S44.Duo}
    {σ : List ℕ} {v : S44.Node} (hv : S44.cell s x σ = some v) :
    ∃ p, S44.nestLens s x σ = some p := by
  have hσ := cell_nonempty_address hv
  simp only [S44.cell, hσ, ite_false] at hv
  obtain ⟨w, hw, -⟩ := Option.bind_eq_some_iff.1 hv
  simp only [S44.nestLens, hσ, ite_false, hw, Option.map_some]
  exact ⟨_, rfl⟩

lemma foundAt_bounds {N : S42.Nest} (hF : S42.Fills N)
    {p q : ℝ × (ℝ × ℝ)} (h0 : N [] = some p)
    {σ : List ℕ} (hσ : N σ = some q) :
    0 ≤ S44.foundAt N σ ∧ S44.foundAt N σ ≤ p.2.2 := by
  have h := P457.desc_start hF σ (σ := []) (by simpa using hσ) h0
  simp only [List.append_nil, S42.Nest.start, zero_add] at h
  have hq := (hF.pos σ q hσ).2
  unfold S44.foundAt
  split_ifs
  · exact ⟨h.1, by linarith [h.2]⟩
  · simp only [hσ, Option.map_some, Option.getD_some]
    exact ⟨by linarith [h.1], h.2⟩

lemma jump_zero (v : CornerPath) (s : Side) : sideJump v s 0 = 0 := by
  rw [sideJump, P142.sideLeft_zero, sub_self]

/-- The regular killed path has no jump at its lifetime. -/
lemma jump_life {v : CornerPath} (hv : CornerRegular v) (s : Side) :
    sideJump v s v.1.toNNReal = 0 := by
  rw [sideJump, P142.sidePath_life hv, P142.sideLeft_life hv, sub_self]

lemma nonzero_jump_isJump {v : CornerPath} (hv : CornerRegular v)
    {t : ℝ≥0} {s : Side} (hn : sideJump v s t ≠ 0) : IsJump v (t, s) := by
  have ht0 : 0 < t := by
    by_contra h
    have hz : t = 0 := le_antisymm (not_lt.1 h) bot_le
    exact hn (by rw [hz, jump_zero])
  refine ⟨ht0, ?_, hn⟩
  by_contra ht
  have hle : v.1.toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hv.2.1.ne]
    exact not_lt.1 ht
  rcases hle.eq_or_lt with he | he
  · exact hn (he ▸ jump_life hv s)
  have hz : ∀ r : ℝ≥0, v.1.toNNReal ≤ r → sidePath v s r = 0 := by
    intro r hr
    have h0 := hv.2.2.2.2.2.1 r (by
      rw [← ENNReal.coe_toNNReal hv.2.1.ne]
      exact ENNReal.coe_le_coe.2 hr)
    unfold sidePath
    rw [h0]
    cases s <;> rfl
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  have hl : sideLeft v s t = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_gt_nhds he).filter_mono nhdsWithin_le_nhds] with r hr
    exact (hz r hr.le).symm
  exact hn (by rw [sideJump, hz t hle, hl, sub_self])

/-- The first direction in `MatchedJumps`, for one cell. The assumptions here
are the sample clauses supplied by `Q15_lengths` and corner regularity. -/
theorem child_is_jump {d : S05.MarkedD} {b : CriticalBranch} {s : IGBlueprint.Side}
    {x : S44.Duo} {σ : List ℕ} {j : ℕ} {ch : S05.PinchDisk S05.D}
    (hc : S44.IsChildOf d b s x σ j) (hch : b.exploration.offspring j = some ch)
    (hF : S42.Fills (S44.nestLens s x))
    (hT : S42.Traces (S44.nestLens s x) (S42.trunkPath (branchPath b) (S44.side7 s)))
    (hreg : CornerRegular (branchPath b))
    (ht : (ch.time : ℝ) = 2 / Real.pi * S44.foundAt (S44.nestLens s x) σ)
    (hp : ch.perimeter = (S44.cellLens s (S44.nestLens s x) σ).1 +
      (S44.cellLens s (S44.nestLens s x) σ).2) :
    toBool (S44.side7 s) = ch.side ∧ IsJump (branchPath b) (ch.time, S44.side7 s) ∧
      ch.perimeter = |sideJump (branchPath b) (S44.side7 s) ch.time| ∧
      (ch.positive = true ↔ 0 < sideJump (branchPath b) (S44.side7 s) ch.time) := by
  obtain ⟨v, ch', hv, hch', -, hside, hsign⟩ := hc
  have he : ch' = ch := Option.some.inj (hch'.symm.trans hch)
  subst ch'
  have hσ := cell_nonempty_address hv
  obtain ⟨q, hq⟩ := cell_nest_some hv
  have habs := traces_jump_abs hF hT s hσ hq
  have hpos := traces_jump_pos_iff hF hT s hσ hq
  rw [trunkPath_jump, ← ht, Real.toNNReal_coe] at habs hpos
  have hn : sideJump (branchPath b) (S44.side7 s) ch.time ≠ 0 := by
    intro h
    have := cellLens_sum_pos hF s hq
    rw [h, abs_zero] at habs
    linarith
  exact ⟨(S44.toBool_side7 s).trans hside.symm, nonzero_jump_isJump hreg hn,
    hp.trans habs.symm, hsign.trans hpos.symm⟩

/-- The forward half of jump matching, using only the named earlier Q15
inputs. Corner regularity remains an implication on each sample. -/
theorem children_are_jumps_of (h1 : CriticalFK.S44.Q15_children)
    (h2 : CriticalFK.S44.Q15_lengths) :
    ∀ c : ℝ, S44.ForSplits fun z => ∀ᵐ w ∂signedInputLaw z c,
      let b := S44.branchInField w.1 c w.2
      CornerRegular (branchPath b) →
      ∀ j ch, b.exploration.offspring j = some ch →
        ∃ a, toBool a = ch.side ∧ IsJump (branchPath b) (ch.time, a) ∧
          ch.perimeter = |sideJump (branchPath b) a ch.time| ∧
          (ch.positive = true ↔ 0 < sideJump (branchPath b) a ch.time) := by
  intro c r hr
  filter_upwards [h1 c r hr, h2 c r hr] with u hchildren hlengths
  filter_upwards [hchildren, hlengths] with w hc hl
  dsimp only
  intro hreg j ch hch
  obtain ⟨⟨s, σ⟩, hs, -⟩ := hc.2 j (by simp [hch])
  obtain ⟨ht, hp⟩ := hl.2.2 s σ j ch hs hch
  exact ⟨S44.side7 s, child_is_jump hs hch (hl.2.1 s).1
    (hl.2.1 s).2.2 hreg ht hp⟩

end CriticalFK.P469

#print axioms CriticalFK.P469.child_is_jump
#print axioms CriticalFK.P469.children_are_jumps_of
