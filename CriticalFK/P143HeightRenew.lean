import CriticalFK.P143Height
import CriticalFK.P143Soft

/-! # P143, part 6. Small overshoots renew at the first passage -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {x : ℝ} {M : ℝ≥0}

lemma hitB_fp {w : SP} {ε : ℝ} (h : w ∈ HitB M x ε) :
    fp x M w < M ∧ ∃ c < ε, 0 ≤ c ∧ -x - c ≤ w.val (fp x M w) := by
  obtain ⟨s, hs, c, hc, h1, h2⟩ := h
  have hle : fp x M w ≤ s := hittingBtwn_le_of_mem zero_le hs.le h1
  have hlt := hle.trans_lt hs
  exact ⟨hlt, c, hc, by linarith [h2 _ hle, fp_value hlt], h2 _ hle⟩

lemma hit_fp {w : SP} {ε : ℝ} (hlt : fp x M w < M) (h : w ∈ Hit x ε) :
    ∃ c < ε, 0 ≤ c ∧ -x - c ≤ w.val (fp x M w) := by
  obtain ⟨s, c, hc, h1, h2⟩ := h
  have hle : fp x M w ≤ s := by
    by_contra hh
    push Not at hh
    linarith [fp_above hh]
  exact ⟨c, hc, by linarith [h2 _ hle, fp_value hlt], h2 _ hle⟩

/-- A small overshoot at the first passage is seen right after it. -/
lemma hit_of_fp {w : SP} {ε : ℝ} (hx : 0 ≤ ε) (hlt : fp x M w < M)
    (h : -x - ε < w.val (fp x M w)) : w ∈ Hit x ε := by
  set S := fp x M w with hS
  have hU : Ioi ((-x - ε + w.val S) / 2) ∈ 𝓝 (w.val S) := Ioi_mem_nhds (by linarith)
  obtain ⟨b, hSb, hbM, hb, _⟩ := exists_dense_near w hlt hU
  obtain ⟨s, hs, hw⟩ := (fp_lt_iff hbM w).1 hSb
  have hSs : S ≤ s := by
    by_contra hh
    push Not at hh
    linarith [fp_above hh]
  refine ⟨s, -x - (-x - ε + w.val S) / 2, by linarith, hw, fun r hr => ?_⟩
  rcases lt_or_ge r S with hrS | hrS
  · have h1 := fp_above hrS
    have h2 := fp_value hlt
    have h3 : (-x - ε + w.val S) / 2 ≤ -x := by linarith
    linarith
  · have := hb r ⟨hrS, hr.trans_lt hs⟩
    simp only [mem_Ioi] at this
    linarith

/-- Concatenation at the first passage. -/
lemma hit_concat {w : SP} {ε η y a : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h1 : ∃ c < ε, 0 ≤ c ∧ -x - c ≤ w.val (fp x M w)) (h2 : w.val (fp x M w) ≤ -x - a)
    (h : shift (fp x M w) w ∈ Hit y η) (z : ℝ) (hz : z ≤ x + a + y) (hz' : x ≤ z)
    (ε' : ℝ) (hε : x + ε + y + η ≤ z + ε') : w ∈ Hit z ε' := by
  obtain ⟨c, hc, hc0, h1⟩ := h1
  obtain ⟨s, d, hd, h3, h4⟩ := h
  simp only [shift_val] at h3 h4
  have hd0 : 0 < d := by linarith [h4 s le_rfl]
  refine ⟨fp x M w + s, x + c + y + d - z, by linarith, by linarith, fun r hr => ?_⟩
  rcases lt_or_ge r (fp x M w) with h | h
  · linarith [fp_above h]
  · obtain ⟨u, rfl⟩ := exists_add_of_le h
    linarith [h4 u (by simpa using hr)]

theorem hit_renews_M (hμ : IsC μ) {η : ℝ} (hη : 0 < η) (k r : ℕ) (hr : 2 ≤ r) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < k) :
    μ (Hit (r * η) η) * μ (HitB M (k * η) (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ) ≤
      μ ((Hit (k * η) (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ) ∩
        Hit ((k + r : ℕ) * η) (2 * η)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set X : ℝ := k * η with hX
  set A : Set SP := Hit X (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ with hAdef
  have hAm : MeasurableSet A := (measurable_Hit hμ _ _).inter
    (Finset.measurableSet_biInter _ fun j _ => (measurable_Hit hμ _ _).compl)
  have hAO : Obs μ X M A := (obs_hit hμ le_rfl _).inter
    (Obs.biInter hμ J fun j hj => (obs_hit hμ (by
      have : (j : ℝ) ≤ k := by exact_mod_cast (hJ j hj).le
      rw [hX]; gcongr) _).compl hμ)
  have hN := measurable_Hit hμ X η
  have hNO : Obs μ X M (Hit X η) := obs_hit hμ le_rfl _
  set F : Set SP := {w | fp X M w < M} with hF
  have hFm : MeasurableSet F := measurableSet_lt (measurable_fp hμ) measurable_const
  have hz : ((k + r : ℕ) : ℝ) * η = X + r * η := by rw [hX]; push_cast; ring
  have hr1 : ((r : ℝ) - 1) * η = r * η - η := by ring
  have hrη : 2 * η ≤ r * η := by gcongr
  -- the two parts
  have p1 := strong_markov hμ (hAm.inter hN) (hAO.inter hNO) (measurable_Hit hμ (r * η) η)
  have p2 := strong_markov hμ (hAm.inter hN.compl) (hAO.inter (hNO.compl hμ))
    (measurable_Hit hμ ((r - 1) * η) η)
  have hmono : μ (Hit (r * η) η) ≤ μ (Hit ((r - 1) * η) η) :=
    hit_anti hμ (by linarith) (by linarith) hη.le
  have sub1 : ((A ∩ Hit X η) ∩ F) ∩ {w | shift (fp X M w) w ∈ Hit (r * η) η} ⊆
      (A ∩ Hit ((k + r : ℕ) * η) (2 * η)) ∩ Hit X η := by
    rintro w ⟨⟨⟨hA, hn⟩, hlt⟩, hsh⟩
    refine ⟨⟨hA, ?_⟩, hn⟩
    rw [hz]
    exact hit_concat (a := 0) (ε := η) (η := η) le_rfl (by linarith) (hit_fp hlt hn)
      (by simpa using fp_value hlt) hsh _ (by linarith) (by linarith) _ (by linarith)
  have sub2 : ((A ∩ (Hit X η)ᶜ) ∩ F) ∩ {w | shift (fp X M w) w ∈ Hit ((r - 1) * η) η} ⊆
      (A ∩ Hit ((k + r : ℕ) * η) (2 * η)) \ Hit X η := by
    rintro w ⟨⟨⟨hA, hn⟩, hlt⟩, hsh⟩
    refine ⟨⟨hA, ?_⟩, hn⟩
    have hv : w.val (fp X M w) ≤ -X - η := by
      by_contra hh
      push Not at hh
      exact hn (hit_of_fp hη.le hlt hh)
    rw [hz]
    exact hit_concat (a := η) (ε := 2 * η) (η := η) hη.le (by linarith) (hit_fp hlt hA.1)
      hv hsh _ (by linarith) (by linarith) _ (by linarith)
  have hsubM : HitB M X (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ ⊆ A ∩ F := fun w hw =>
    ⟨⟨hitB_sub _ _ _ hw.1, hw.2⟩, (hitB_fp hw.1).1⟩
  have split1 : μ (A ∩ F) = μ ((A ∩ Hit X η) ∩ F) + μ ((A ∩ (Hit X η)ᶜ) ∩ F) := by
    rw [← measure_inter_add_diff (A ∩ F) hN]
    congr 2 <;> ext w <;> simp <;> tauto
  calc _ ≤ μ (Hit (r * η) η) * μ (A ∩ F) := mul_le_mul_right (measure_mono hsubM) _
    _ ≤ μ ((A ∩ Hit X η) ∩ F) * μ (Hit (r * η) η) +
        μ ((A ∩ (Hit X η)ᶜ) ∩ F) * μ (Hit ((r - 1) * η) η) := by
      rw [split1, mul_add, mul_comm, mul_comm (μ (Hit (r * η) η))]
      gcongr
    _ ≤ μ ((A ∩ Hit ((k + r : ℕ) * η) (2 * η)) ∩ Hit X η) +
        μ ((A ∩ Hit ((k + r : ℕ) * η) (2 * η)) \ Hit X η) := by
      rw [← p1, ← p2]
      exact add_le_add (measure_mono sub1) (measure_mono sub2)
    _ = _ := measure_inter_add_diff _ hN

/-- **Renewal of small overshoots.** -/
theorem hit_renews (hμ : IsC μ) {η : ℝ} (hη : 0 < η) (r₁ : ℕ) :
    Renews μ (fun k => Hit (k * η) (2 * η)) (fun r => μ (Hit (r * η) η)) 2 r₁ := by
  intro k r hr _ J hJ
  have e : Hit (k * η) (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ =
      ⋃ n : ℕ, (HitB n (k * η) (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ) := by
    rw [← iUnion_inter, ← hit_eq_iUnion]
  have hm : Monotone fun n : ℕ => HitB (n : ℝ≥0) (k * η) (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ :=
    fun a b hab => inter_subset_inter_left _ (hitB_mono (by exact_mod_cast hab) _ _)
  have h1 : μ (Hit (k * η) (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ) =
      ⨆ n : ℕ, μ (HitB n (k * η) (2 * η) ∩ ⋂ j ∈ J, (Hit (j * η) (2 * η))ᶜ) := by
    conv_lhs => rw [e]
    exact hm.measure_iUnion
  change μ (Hit (r * η) η) * _ ≤ _
  rw [h1, ENNReal.mul_iSup]
  exact iSup_le fun n => hit_renews_M hμ hη k r hr J hJ

end CriticalFK.P143
