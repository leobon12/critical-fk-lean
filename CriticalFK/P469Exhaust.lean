import CriticalFK.P469RowLimit
import CriticalFK.P469Payload

/-! Exhaustion of length jumps by the nested disk addresses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

theorem trunkPath_left (v : CornerPath) (s : Side) (t : ℝ) :
    Tendsto (S42.trunkPath v s) (𝓝[<] t)
      (𝓝 (Function.leftLim (S42.trunkPath v s) t)) := by
  obtain ⟨l, hl⟩ := P457.onLine_left (P142.cadlag_side v s) (2 / Real.pi * t)
  have hc : Tendsto (fun u : ℝ => 2 / Real.pi * u) (𝓝[<] t) (𝓝[<] (2 / Real.pi * t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_lt_mul_of_pos_left hu clockFactor_pos
  exact tendsto_leftLim_of_tendsto ⟨l, hl.comp hc⟩

theorem corner_jump_is_discovery {N : S42.Nest} {v : CornerPath} {a : Side}
    {p0 : ℝ × (ℝ × ℝ)} (h0 : N [] = some p0)
    (hF : S42.Fills N) (hS : S42.Shrinks N) (hT : S42.Traces N (S42.trunkPath v a))
    (hlife : v.1 = ENNReal.ofReal (2 / Real.pi * p0.2.2))
    {t : ℝ≥0} (hj : IsJump v (t, a)) :
    ∃ σ p, σ ≠ [] ∧ N σ = some p ∧ 2 / Real.pi * S44.foundAt N σ = t := by
  let u : ℝ := t / (2 / Real.pi)
  have hu : 2 / Real.pi * u = t := mul_div_cancel₀ _ clockFactor_pos.ne'
  have htu : u ∈ Ioo 0 p0.2.2 := by
    refine ⟨div_pos (by exact_mod_cast hj.1) clockFactor_pos, ?_⟩
    have ht : (t : ℝ) < 2 / Real.pi * p0.2.2 := by
      simpa only [hlife, ENNReal.coe_lt_ofReal] using hj.2.1
    exact (div_lt_iff₀ clockFactor_pos).2 (by simpa only [mul_comm] using ht)
  have hn : S42.trunkPath v a u ≠ Function.leftLim (S42.trunkPath v a) u := by
    intro he
    have hzero := sub_eq_zero.mpr he
    rw [trunkPath_jump, hu, Real.toNNReal_coe] at hzero
    exact hj.2.2 hzero
  obtain ⟨σ, p, hσ, hp, hf⟩ := jump_is_discovery h0 hF hS hT
    (trunkPath_right v a) (trunkPath_left v a) htu hn
  exact ⟨σ, p, hσ, hp, by rw [hf]; exact hu⟩

theorem cell_some_of_goodNode {s : IGBlueprint.Side} {x : S44.Duo} {σ : List ℕ}
    (hσ : σ ≠ []) {p : ℝ × (ℝ × ℝ)} (hp : S44.nestLens s x σ = some p)
    (hG : ∀ v, S44.bead s x σ = some v → S44.GoodNode s σ.length v) :
    (S44.cell s x σ).isSome := by
  have hb : (S44.bead s x σ).isSome := by
    cases hb : S44.bead s x σ with
    | none => simp [S44.nestLens, hσ, hb] at hp
    | some v => rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hb
  have hne : σ.length ≠ 0 := by simpa using hσ
  have hex : ∃ k, (v.piece s s.opp (S44.nodeLine s σ.length v.duo.2) k).isSome :=
    ((hG v hv).one hne).exists
  simp only [S44.cell, hσ, ite_false, hv, Option.bind_some, dite_eq_left hex]
  exact Nat.find_spec hex

theorem matchedJumps_of_nest {d : S05.MarkedD} {b : CriticalBranch} {x : S44.Duo}
    (hC : (∀ s σ, (S44.cell s x σ).isSome → ∃! j, S44.IsChildOf d b s x σ j) ∧
      ∀ j, (b.exploration.offspring j).isSome →
        ∃! p : IGBlueprint.Side × List ℕ, S44.IsChildOf d b p.1 x p.2 j)
    (hN : ∀ s, S42.Fills (S44.nestLens s x) ∧ S42.Shrinks (S44.nestLens s x) ∧
      S42.Traces (S44.nestLens s x) (S42.trunkPath (branchPath b) (S44.side7 s)))
    (hG : ∀ s σ v, S44.bead s x σ = some v → S44.GoodNode s σ.length v)
    (hL : ∀ s σ j ch, S44.IsChildOf d b s x σ j → b.exploration.offspring j = some ch →
      (ch.time : ℝ) = 2 / Real.pi * S44.foundAt (S44.nestLens s x) σ ∧
      ch.perimeter = (S44.cellLens s (S44.nestLens s x) σ).1 +
        (S44.cellLens s (S44.nestLens s x) σ).2)
    (hlife : ∀ s, (branchPath b).1 = ENNReal.ofReal (2 / Real.pi * (S44.trunkLen s x).toReal))
    (hreg : CornerRegular (branchPath b)) : MatchedJumps b := by
  constructor
  · intro j ch hch
    obtain ⟨⟨s, σ⟩, hs, -⟩ := hC.2 j (by simp [hch])
    obtain ⟨ht, hp⟩ := hL s σ j ch hs hch
    exact ⟨S44.side7 s, child_is_jump hs hch (hN s).1 (hN s).2.2 hreg ht hp⟩
  · rintro ⟨t, a⟩ hj
    let s := S44.ofSide7 a
    have hs : S44.side7 s = a := by cases a <;> rfl
    have h0 : S44.nestLens s x [] = some
        (0, ((S41.len 2 s x.1).toReal, (S44.trunkLen s x).toReal)) := by
      simp only [S44.nestLens, ite_true]
    obtain ⟨σ, p, hσ, hp, ht⟩ := corner_jump_is_discovery h0 (hN s).1 (hN s).2.1
      (hN s).2.2 (hlife s) (hs ▸ hj)
    have hcell := cell_some_of_goodNode hσ hp (hG s σ)
    obtain ⟨j, hc, -⟩ := hC.1 s σ hcell
    have hc' := hc
    obtain ⟨v, ch, hv, hch, -, -⟩ := hc'
    have htime : ch.time = t := by
      apply NNReal.coe_injective
      exact (hL s σ j ch hc hch).1.trans ht
    have hside : ch.side = toBool a := by
      rw [child_side hc hch, ← S44.toBool_side7 s, hs]
    refine ⟨j, ⟨ch, hch, htime, hside⟩, ?_⟩
    rintro k ⟨ch', hk, hkt, hks⟩
    exact child_time_side_injective hC (fun s => (hN s).1) (fun s => (hN s).2.2)
      (fun s σ j ch hc hch => (hL s σ j ch hc hch).1)
      hk hch (hkt.trans htime.symm) (hks.trans hside.symm)

end CriticalFK.P469

#print axioms CriticalFK.P469.corner_jump_is_discovery
#print axioms CriticalFK.P469.matchedJumps_of_nest
