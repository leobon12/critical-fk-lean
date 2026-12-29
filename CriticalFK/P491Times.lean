import CriticalFK.P491RingProbe

/-! Capped exploration times and the labels of rings outside every fixed jump. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S03 S08 S09 S48 P187 F14

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {𝒱 : Ultrafilter ℕ}

def fin (T : TreeSpace Ω) (ω : Ω) : ℝ≥0 := (T.path ω).1.toNNReal

lemma fin_coe (hL : Level T ω L) : (fin T ω : ℝ≥0∞) = (T.path ω).1 :=
  ENNReal.coe_toNNReal hL.2.2.2.1.2.2.1.1.2.1.ne

lemma exists_sigma (s : ℕ → ℕ) :
    ∃ σ ≤ fin T ω, Tendsto (fun n => min (ut L n (s n)).toNNReal (fin T ω)) 𝒱 (𝓝 σ) :=
  exists_limit (.of_forall fun _ => min_le_right _ _)

lemma ut_nonneg (hL : Level T ω L) (n i : ℕ) : 0 ≤ ut L n i :=
  div_nonneg (Nat.cast_nonneg _) (P165.time_pos (size_one hL n)).le

lemma late_of_fin (hL : Level T ω L) {s : ℕ → ℕ}
    (h : Tendsto (fun n => min (ut L n (s n)).toNNReal (fin T ω)) 𝒱 (𝓝 (fin T ω))) :
    ∀ H : ℝ≥0, (H : ℝ≥0∞) < (T.path ω).1 → ∀ᶠ n in 𝒱, (H : ℝ) < ut L n (s n) := by
  intro H hH
  have h1 : H < fin T ω := by rw [← ENNReal.coe_lt_coe,fin_coe hL]; exact hH
  filter_upwards [h.eventually (lt_mem_nhds h1)] with n hn
  have hh := (lt_min_iff.mp hn).1
  rwa [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (ut_nonneg hL n _)] at hh

lemma time_of_lt (hL : Level T ω L) {s : ℕ → ℕ} {σ : ℝ≥0} (hσ : σ < fin T ω)
    (h : Tendsto (fun n => min (ut L n (s n)).toNNReal (fin T ω)) 𝒱 (𝓝 σ)) :
    Tendsto (fun n => ut L n (s n)) 𝒱 (𝓝 (σ : ℝ)) := by
  refine (NNReal.tendsto_coe.mpr h).congr' ?_
  filter_upwards [h.eventually (gt_mem_nhds hσ)] with n hn
  have hh : (ut L n (s n)).toNNReal < fin T ω :=
    (min_lt_iff.mp hn).resolve_right (lt_irrefl _)
  rw [min_eq_left hh.le,Real.coe_toNNReal _ (ut_nonneg hL n _)]

lemma probe_tail_label (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G)
    (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) (q : ∀ n, RingProbe L n)
    (hq : ∀ᶠ n in 𝒱, (q n).Valid hL (H n))
    (hj : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in 𝒱, L.step j n ≠ (q n).index)
    {σ : ℝ≥0} (hσ : σ ≤ fin T ω)
    (ht : Tendsto (fun n => min (ut L n (q n).index).toNNReal (fin T ω)) 𝒱 (𝓝 σ)) :
    Tendsto (fun n => G n (origin (H n).cap (q n).dart)) 𝒱
      (𝓝 (S07.completedTrunk (T.branch ω) σ)) := by
  rcases lt_or_eq_of_le hσ with hσ | rfl
  · have hσT : (σ : ℝ≥0∞) < (T.path ω).1 := by rw [← fin_coe hL]; exact_mod_cast hσ
    obtain ⟨B,hB,hB'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hσT
    have hB : σ < B := by exact_mod_cast hB
    obtain ⟨l,hf⟩ := exists_frame hL h𝒱 hB'
    obtain ⟨p,hp⟩ := hf.exists_at hB (time_of_lt hL hσ ht)
    obtain ⟨p',hp',he⟩ := step_class hL h𝒱 hf hp hj
    obtain ⟨a,v,hv⟩ := exists_loc hf hp' (hq.mono fun _ hn => occAt_valid hn.occ)
    have hv := posAt_of_loc hf hv
    have hlo : stateHeight (T.path ω) (cs a) σ p' ≤ v := by
      rw [he a]
      refine le_of_tendsto_of_tendsto (hf.at_limit hp a) hv.height ?_
      filter_upwards [hq,hv.valid] with n hn hn'
      change hs L n a (q n).index ≤ _
      rw [hs_eq hn.lens]
      have hh := hn.height
      rw [hn'.2] at hh
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)
    have hv' : v = stateHeight (T.path ω) (cs a) σ p' := le_antisymm hv.le hlo
    have hz := hv.levelMap_tendsto F (fun n => (H n).cap) G hG h𝒱
      (fun n => (q n).dart) (hq.mono fun _ hn => hn.occ)
    have htip : Bstate (T.branch ω) (cs a) σ p'
        (stateHeight (T.path ω) (cs a) σ p') =
        (T.branch ω).exploration.geometry.trunk σ := tip hf hL.2.2.2.1.2.2.1 hp' a
    rw [hv',htip] at hz
    rw [S07.completedTrunk_before (T.branch ω) _ hσT]
    exact hz
  · rw [S07.completedTrunk_after (T.branch ω) _ (fin_coe hL).ge]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨B,hB,hlate⟩ := hG.2.2.2.2.2.1 ε hε
    filter_upwards [hq,late_of_fin hL ht B hB,h𝒱 hlate] with n hn hn' hn''
    apply hn'' _ _ _ _ hn.occ
    have hh := (lt_div_iff₀ (P165.time_pos (size_one hL n))).mp hn'
    exact hh.le.trans (by exact_mod_cast Nat.le_succ (q n).index)

end CriticalFK.P491
