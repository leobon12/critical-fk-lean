import CriticalFK.P155Swap

/-! P155, part 12: the swap for the remaining disk at a clock time `t`. The set `K` lies in the component of the target at the
raw time `completeAt t`; later cuts may divide `K`, but the clock is read only up to a slightly later time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.P100

variable {K : Set ℂ} {ds ds' : DiskState} {x y : ℂ} {g : Geometry} {n : ℕ}

/-- A compact part of the target component stays in it for a little longer. -/
theorem target_later {d : MarkedD} (hd : P112.Marks d) (hg : P103.Tame g) (hK : IsCompact K) {σ : ℝ≥0} (h : K ⊆ targetComponent d g σ) :
    ∃ u > σ, K ⊆ targetComponent d g u := by
  let sn : ℕ → ℝ≥0 := fun n => σ + 1 / ((n : ℝ≥0) + 1)
  have hs : Tendsto sn atTop (𝓝 σ) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto sn atTop (𝓝 (σ + 0)) := tendsto_const_nhds.add h1
    rwa [add_zero] at h2
  have h1 := (P104.fill hg hd.1 hd.2.1 hd.2.2 hs (P112.target_spec hd hg σ) fun n => P112.target_spec hd hg (sn n)).2
  have h2 : ∀ᶠ n in atTop, K ⊆ targetComponent d g (sn n) := by
    refine hK.induction_on (p := fun S => ∀ᶠ n in atTop, S ⊆ targetComponent d g (sn n)) (Eventually.of_forall fun _ => empty_subset _)
      (fun S T hST hT => hT.mono fun n hn => hST.trans hn) (fun S T hS hT => (hS.and hT).mono fun n hn => union_subset hn.1 hn.2) fun p hp => ?_
    obtain ⟨V, hV, hn⟩ := h1 p (h hp)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hn⟩
  obtain ⟨n, hn⟩ := h2.exists
  exact ⟨sn n, lt_add_of_pos_right _ (by positivity), hn⟩

/-- Cuts up to a time at which `K` is in the target component do not meet `K`. -/
theorem fits_early {d : MarkedD} {u : ℝ≥0} (h : K ⊆ targetComponent d g u) {q : ℂ} (hc : Cuts d g q) (hu : (birthTime d g q).toNNReal ≤ u) :
    Fits K d g q := by
  refine Or.inl (Set.disjoint_left.2 fun z hz hz' => ?_)
  have h1 := P103.target_antitone d g hu (h hz)
  rcases P103.target_cases d g (birthTime d g q).toNNReal with h2 | h2
  · exact hc.2.2.2 (P112.comp_eq hc.comp h2.1 hz' h1)
  · rw [h2] at h1; exact h1

theorem lt_duration {γ : ℝ} {d : MarkedD} {t : ℝ≥0} : (t : ℝ≥0∞) < duration γ d g ↔ ∃ s, (t : ℝ) < quantumClock γ d g s := by
  unfold duration
  rw [lt_iSup_iff]
  refine exists_congr fun s => ?_
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe, Real.lt_toNNReal_iff_coe_lt]

/-- **The remaining disk under the swap.** -/
theorem post_swap (hd : P112.Marks ((ds, x), y)) (hg : P103.Tame g) (hK : IsCompact K) (S : SwapS K ds ds') {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < duration 2 ((ds, x), y) g) (hKs : K ⊆ targetComponent ((ds, x), y) g (completeAt 2 ((ds, x), y) g t)) :
    (t : ℝ≥0∞) < duration 2 ((ds', x), y) g ∧ completeAt 2 ((ds', x), y) g t = completeAt 2 ((ds, x), y) g t ∧
      (∀ s ≤ completeAt 2 ((ds, x), y) g t, quantumClock 2 ((ds', x), y) g s = quantumClock 2 ((ds, x), y) g s) ∧
      ∀ n c, rawCut 2 ((ds, x), y) g n = some c → c.time ≤ completeAt 2 ((ds, x), y) g t →
        rawCut 2 ((ds', x), y) g n = some (re ds' c) := by
  obtain ⟨u, hu, hKu⟩ := target_later hd hg hK hKs
  set σ := completeAt 2 ((ds, x), y) g t with hσ
  have hq : ∀ s ≤ u, quantumClock 2 ((ds', x), y) g s = quantumClock 2 ((ds, x), y) g s := fun s hs =>
    clock_swap hK S fun n hn hns => fits_early hKu hn (hns.trans hs)
  obtain ⟨s₀, hs₀⟩ := lt_duration.1 ht
  obtain ⟨s₁, hs₁, hs₁u⟩ : ∃ s ∈ {s | (t : ℝ) < quantumClock 2 ((ds, x), y) g s}, s < u := exists_lt_of_csInf_lt ⟨s₀, hs₀⟩ hu
  have hs₁' : (t : ℝ) < quantumClock 2 ((ds', x), y) g s₁ := by rw [hq _ hs₁u.le]; exact hs₁
  refine ⟨lt_duration.2 ⟨s₁, hs₁'⟩, ?_, fun s hs => hq s (hs.trans hu.le), fun n c hr hn => ?_⟩
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_gt fun v hv => ?_
      obtain ⟨s, hs, hsv⟩ : ∃ s ∈ {s | (t : ℝ) < quantumClock 2 ((ds, x), y) g s}, s < min u v := exists_lt_of_csInf_lt ⟨s₀, hs₀⟩ (lt_min hu hv)
      refine lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) ?_) (hsv.trans_le (min_le_right _ _))
      show (t : ℝ) < _
      rw [hq _ (hsv.le.trans (min_le_left _ _))]; exact hs
    · refine le_csInf ⟨s₁, hs₁'⟩ fun s hs => ?_
      by_contra hlt
      rw [not_le] at hlt
      have h1 : (t : ℝ) < quantumClock 2 ((ds, x), y) g s := by rw [← hq _ (hlt.le.trans hu.le)]; exact hs
      have h2 : sInf {s : ℝ≥0 | (t : ℝ) < quantumClock 2 ((ds, x), y) g s} ≤ s := csInf_le (OrderBot.bddBelow _) h1
      exact absurd h2 (not_le.2 hlt)
  · have h := raw_swap (n := n) hK S fun hc => fits_early hKu hc (by
      obtain ⟨-, rfl⟩ := raw_time hr
      exact hn.trans hu.le)
    rw [h, hr]; rfl

end CriticalFK.P155
