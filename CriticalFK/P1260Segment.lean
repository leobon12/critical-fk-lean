import CriticalFK.P1260Step
import CriticalFK.P1260Repair
import CriticalFK.P1254
import CriticalFK.P526Mesh

/-! P1260: along one trunk. Every filling cut off by the segment has its tip near the tip of a
state, every corner lies in a positive filling or near such a tip, and the trunk visits the tips
of all its states. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1260
open S03 I01 F14

section segment
variable {n : ℕ+} {M : ST1.Decorated n}

theorem retained_ordered {c : DiskCode} {T : EmbeddedDisk M} {q} (hq : embeddedSplit c T = some q) :
    retainedEmbedding c T = some (P1253.ordered c q).2 := by
  have hs := P506.embeddedSplit_certificate hq
  cases c with
  | point => exact hs.2.2.2.2.elim
  | bridge a b =>
    simp only [retainedEmbedding, hq, P1253.ordered, Option.bind_eq_bind, Option.bind_some]
    split_ifs <;> rfl
  | ring p s runs a b =>
    simp only [retainedEmbedding, hq, P1253.ordered, Option.bind_eq_bind, Option.bind_some]

theorem segment_stop (c : DiskCode) (T : EmbeddedDisk M) (hz : P1253.Good (c,T)) :
    (∀ q ∈ [((c,T) : EmbeddedCode M)], 0 < q.1.perimeter →
      ∃ U ∈ [T], Link M 3 U.tip q.2.tip) ∧
    ∀ z, Has T z → (∃ q ∈ [((c,T) : EmbeddedCode M)], 0 < q.1.perimeter ∧ Has q.2 z) ∨
      ∃ U ∈ [T], Link M 3 U.tip z := by
  refine ⟨?_, ?_⟩
  · intro q hq _
    obtain rfl := List.mem_singleton.1 hq
    exact ⟨T, by simp, .refl _ _⟩
  · intro z h
    rcases Nat.eq_zero_or_pos c.perimeter with h0 | h0
    · have h1 : T.filling.1 = 0 := (P503.represents_perimeter hz.rep).symm.trans h0
      rcases h with ⟨a, -⟩ | ⟨-, rfl⟩
      · exact absurd (P490.pos_of_dart a) (by omega)
      · exact .inr ⟨T, by simp, .refl _ _⟩
    · exact .inl ⟨(c,T), by simp, h0, h⟩

theorem segment_link (p fuel : ℕ) (c : DiskCode) (T : EmbeddedDisk M) (hz : P1253.Good (c,T)) :
    (∀ q ∈ balancedFillings p fuel c T, 0 < q.1.perimeter →
      ∃ U ∈ embeddedSegment p fuel c T, Link M 3 U.tip q.2.tip) ∧
    ∀ z, Has T z → (∃ q ∈ balancedFillings p fuel c T, 0 < q.1.perimeter ∧ Has q.2 z) ∨
      ∃ U ∈ embeddedSegment p fuel c T, Link M 3 U.tip z := by
  induction fuel generalizing c T with
  | zero => exact segment_stop c T hz
  | succ fuel ih =>
    by_cases h : InBand p c.perimeter ∧ c ≠ .point
    · obtain ⟨q, hq⟩ := P1253.split_exists (c, T) hz h.2
      obtain ⟨g1, g2⟩ := P1253.split_good c T hz hq
      obtain ⟨l1, l2, l3⟩ := split_link hz hq
      have hs : embeddedSegment p (fuel+1) c T =
          T :: embeddedSegment p fuel c.retained (P1253.ordered c q).2 := by
        rw [embeddedSegment, ite_eq_left h, retained_ordered hq]
      obtain ⟨i1, i2⟩ := ih _ _ g2
      have hdp : (P1253.ordered c q).1.filling.1 = c.detached.perimeter :=
        (P503.represents_perimeter g1.rep).symm
      rw [P1253.fillings_step p fuel c T h hq, hs]
      refine ⟨?_, ?_⟩
      · intro e he hp
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨T, by simp, l2 (hdp ▸ hp)⟩
        · obtain ⟨U, hU, h1⟩ := i1 e he hp
          exact ⟨U, List.mem_cons_of_mem _ hU, h1⟩
      · intro z hzz
        rcases l3 z hzz with h1 | ⟨h1, h2⟩ | h1
        · rcases i2 z h1 with ⟨e, he, h2⟩ | ⟨U, hU, h2⟩
          · exact .inl ⟨e, List.mem_cons_of_mem _ he, h2⟩
          · exact .inr ⟨U, List.mem_cons_of_mem _ hU, h2⟩
        · exact .inl ⟨_, List.mem_cons_self, hdp ▸ h1, h2⟩
        · exact .inr ⟨T, by simp, h1⟩
    · rw [balancedFillings, ite_eq_right h, embeddedSegment, ite_eq_right h]
      exact segment_stop c T hz

end segment

/-- The trunk visits the tip of each state of its segment, at a time of its lifetime. -/
theorem trunk_visits {n : ℕ} (s : ST1.Sample (ST4.size n))
    (z : EmbeddedCode (ST1.representative s.1)) (hg : P1253.Good z) (hp : 0 < z.1.perimeter)
    {U : EmbeddedDisk (ST1.representative s.1)}
    (hU : U ∈ embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2) :
    ∃ t ∈ Icc 0 (originalTrunk s z).lifetime,
      (originalTrunk s z).curve t = ST4.uniformization (ST1.representative s.1).1 s.2 U.tip := by
  let p := z.1.perimeter
  let states := embeddedSegment p (F14.segmentBudget p) z.1 z.2
  obtain ⟨hlen, hlong, hsteps⟩ := P1288.Gap8_of P1282.Gap2_of P1283.Gap3_of
    P1253.inheritance _ _ p (F14.segmentBudget p) z.1 z.2 hg.wf hg.rep hg.geo
  have hbudget : 0 < F14.segmentBudget p := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hnot : z.1 ≠ .point := by
    intro he
    rw [he] at hp
    exact absurd hp (Nat.lt_irrefl 0)
  have hband : F14.InBand p z.1.perimeter := by
    change F14.InBand z.1.perimeter z.1.perimeter
    constructor <;> omega
  have hlength : 1 < states.length := hlong hbudget hband hnot
  let place := ST4.uniformization (ST1.representative s.1).1 s.2
  let base := fun i : ℕ => place (states[i]?.getD z.2).tip
  let codes := fun i : ℕ =>
    let T := states[i]?.getD z.2
    let U := states[i+1]?.getD T
    originalAdvanceCode s ((F14.DiskCode.retained^[i]) z.1) T U
  have hpieces : ∀ i < states.length-1, (codes i).Valid s ∧
      polygonalPoint s (base i) (codes i) 0 = base i ∧
      polygonalPoint s (base i) (codes i) 1 = base (i+1) ∧
      range (fun t : unitInterval => polygonalPoint s (base i) (codes i) t) ⊆ univ := by
    intro i hi
    have hi' : i+1 < states.length := by omega
    obtain ⟨hw, hT, hU, hret, -⟩ := hsteps i hi'
    have h := P1254.drawing P503.DiskEncoding_of s _ _ _ hw hT hU hret
    refine ⟨h.1, h.2.1, h.2.2.1.trans ?_, subset_univ _⟩
    change place _ = place _
    congr 2
    exact P506.list_default_irrelevant states (i+1) hi' _ _
  have hchain := (P1287.Gap7_of n s (states.length-1) base codes univ (by omega) hpieces).1
  have heq : originalTrunkPoint s z = fun t =>
      P506.clampedChain (states.length-1) (fun i => polygonalPoint s (base i) (codes i))
        (F14.segmentBudget p * t) := funext (P1254.trunkPoint_eq_chain s z)
  have hcont : Continuous (originalTrunkPoint s z) := by
    rw [heq]
    exact hchain.comp (continuous_const.mul continuous_id)
  have hB : (0:ℝ) < F14.segmentBudget p := by exact_mod_cast hbudget
  have hcurve : ∀ t, (originalTrunk s z).curve t = originalTrunkPoint s z t := by
    intro t
    simp only [originalTrunk, dite_eq_left hcont, ContinuousMap.coe_mk]
  have hlife : (originalTrunk s z).lifetime =
      ((states.length-1 : ℕ) : ℝ) / F14.segmentBudget p := by
    have h1 : states.length - 1 = (S19.balancedSegment z.1).word.length := by
      have : states.length = (F14.runSegment p (F14.segmentBudget p) z.1).word.length + 1 := hlen
      rw [this]; rfl
    rw [h1]; rfl
  obtain ⟨i, hi, hiU⟩ := List.getElem_of_mem hU
  have hi : i < states.length := hi
  have hiU : (states[i]?.getD z.2) = U := by
    rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact hiU
  have hile : (i:ℝ) ≤ ((states.length-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ states.length-1)
  refine ⟨i / F14.segmentBudget p, ⟨by positivity, ?_⟩, ?_⟩
  · rw [hlife]; exact div_le_div_of_nonneg_right hile hB.le
  · rw [hcurve, heq]
    dsimp only
    rw [mul_div_cancel₀ _ hB.ne', ← hiU]
    change P1287.rawChain (states.length-1) (fun i => polygonalPoint s (base i) (codes i))
      (max 0 (min _ (i:ℝ))) = base i
    rw [min_eq_right hile, max_eq_right (Nat.cast_nonneg i)]
    have hs : ∀ j, j+1 < states.length-1 → polygonalPoint s (base j) (codes j) 1 =
        polygonalPoint s (base (j+1)) (codes (j+1)) 0 := fun j hj =>
      (hpieces j (by omega)).2.2.1.trans (hpieces (j+1) hj).2.1.symm
    rcases Nat.lt_or_ge i (states.length-1) with h | h
    · rw [P1287.rawChain_on hs h (u := i) ⟨le_rfl, by linarith⟩, sub_self]
      exact (hpieces i h).2.1
    · obtain ⟨j, hj⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      subst hj
      have hj : j < states.length-1 := by omega
      rw [P1287.rawChain_on hs hj (u := ((j+1 : ℕ) : ℝ)) (by push_cast; exact ⟨by linarith, le_rfl⟩)]
      push_cast
      rw [add_sub_cancel_left]
      exact (hpieces j hj).2.2.1

/-- The dart read at a point of the sphere lies at that point. -/
theorem read_at {n : ℕ} (s : ST1.Sample (ST4.size n))
    (y : ST1.FlagSphere (ST1.representative s.1).1.val) :
    At (ST1.representative s.1) (siteDart n (blueRepresentative s
      (ST4.uniformization (ST1.representative s.1).1 s.2 y))) y := by
  obtain ⟨t, ht, q, hq⟩ := P526.rep_spec s (ST4.uniformization (ST1.representative s.1).1 s.2 y)
  refine ⟨t.2, q, ?_⟩
  have h := (P526.place s).injective
    (hq.trans (P508.placement_apply (ST1.representative s.1).1 s.2 y).symm)
  change ST1.flagInclusion _ (P526.rep s _, t.2) q = y
  rw [← ht]; exact h

end CriticalFK.P1260
