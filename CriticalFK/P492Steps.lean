import CriticalFK.P492Subsequence
import CriticalFK.P492Geometry

/-! Distinct limit jumps eventually use distinct steps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

theorem level_stepTime (h : Level T ω L) {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : T.piece ω j = some c) :
    Tendsto (fun n => S08.stepTime (L.size n) (L.step j n)) atTop (𝓝 (c.time : ℝ)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h.2.2.2.2.2.1 j c hc ε hε] with n hn
  obtain ⟨a, -, s, b, -, -, -, -, ht, -⟩ := hn
  simpa [Real.dist_eq] using ht

theorem level_steps_ne (h : Level T ω L) {j k : ℕ} (hjk : j ≠ k)
    (hj : (T.piece ω j).isSome) (hk : (T.piece ω k).isSome) :
    ∀ᶠ n in atTop, L.step j n ≠ L.step k n := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hk
  by_cases ht : c.time = c'.time
  · have hs : c.side ≠ c'.side := by
      intro he
      obtain ⟨a, ha, hside, -⟩ := piece_data h.2.2.2.1 hc
      obtain ⟨a', ha', hside', -⟩ := piece_data h.2.2.2.1 hc'
      have haa : a = a' := toBool_injective (hside.trans (he.trans hside'.symm))
      rw [← ht, ← haa] at ha'
      exact hjk ((P142.isJumpEnumeration.2 (T.path ω)).2 j k _ ha ha')
    filter_upwards [h.2.2.2.2.2.1 j c hc 1 one_pos,
      h.2.2.2.2.2.1 k c' hc' 1 one_pos] with n hn hn'
    intro he
    obtain ⟨a, ha, s, b, hw, -, hsa, -⟩ := hn
    obtain ⟨a', ha', s', b', hw', -, hsa', -⟩ := hn'
    rw [he, hw'] at hw
    have hss : s' = s := Option.some.inj hw
    subst s'
    exact hs (ha.symm.trans (congrArg S07.toBool (hsa.symm.trans hsa') |>.trans ha'))
  · have ht' : (c.time : ℝ) - c'.time ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht)
    filter_upwards [((level_stepTime h hc).sub (level_stepTime h hc')).eventually_ne ht']
      with n hn he
    exact hn (by rw [he, sub_self])

theorem level_finite_inj (h : Level T ω L) (N : ℕ) :
    ∀ᶠ n in atTop, Set.InjOn (fun j => L.step j n)
      {j | j ≤ N ∧ (T.piece ω j).isSome} := by
  have hf : {j | j ≤ N ∧ (T.piece ω j).isSome}.Finite :=
    (finite_Iic N).subset fun j hj => hj.1
  have hall : ∀ᶠ n in atTop, ∀ j ∈ {j | j ≤ N ∧ (T.piece ω j).isSome},
      ∀ k ∈ {j | j ≤ N ∧ (T.piece ω j).isSome}, L.step j n = L.step k n → j = k := by
    refine hf.eventually_all.2 fun j hj => hf.eventually_all.2 fun k hk => ?_
    by_cases he : j = k
    · exact Eventually.of_forall fun _ _ => he
    · exact (level_steps_ne h he hj.2 hk.2).mono fun n hn he' => (hn he').elim
  exact hall.mono fun n hn j hj k hk he => hn j hj k hk he

#print axioms level_steps_ne
end CriticalFK.P492
