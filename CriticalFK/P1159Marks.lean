import CriticalFK.P1159Sweep

/-! P1159: `MarksOwn`: if the marks converge to quiet marks, the sweep which owns a disk is fixed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
  {m : ℕ → MosaicMarks}

theorem Settles.not {q : ℕ → Prop} (h : Settles q) : Settles fun n => ¬ q n :=
  h.elim (fun h => Or.inr (h.mono fun _ h => not_not.2 h)) Or.inl

theorem Settles.and {q r : ℕ → Prop} (h : Settles q) (h' : Settles r) : Settles fun n => q n ∧ r n := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.and h')
    · exact Or.inr (h'.mono fun _ h k => h k.2)
  · exact Or.inr (h.mono fun _ h k => h k.1)

theorem Settles.congr {q r : ℕ → Prop} (h : Settles q) (e : ∀ᶠ n in atTop, (r n ↔ q n)) : Settles r :=
  h.imp (fun h => (h.and e).mono fun _ h => h.2.2 h.1) fun h => (h.and e).mono fun _ h k => h.1 (h.2.1 k)

/-- A cut is on a fixed side of the step at a jump. -/
theorem cut_side (g : P1374.Base (seqData P x t H) ()) {q : MosaicRequests} (hq : P1374.Positive q)
    {u : Seeds} {s : List ℕ} (hs : ∀ j, (m j).2 = s) (hu : Tendsto (fun j => (m j).1) atTop (𝓝 u)) (hQ : Quiet t u)
    {n a : S12.Address} {v : S12.PrimaryNode} (ha : t a = .inr v) (hf : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a)
    {y : MosaicTime} (hv : ∀ j, ValidTime (x j) (P j) q (m j) n y) {I : ℕ → ℕ} {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0)
    (hI : P1374.At (seqData P x t H) () a v I τ) : Settles fun j => requestStep (x j) (P j) q (m j) n y ≤ I j := by
  have fixed : (∀ j, requestStep (x j) (P j) q (m j) n y = requestStep (x j) (P j) q (u, s) n y) →
      (∀ j, ValidTime (x j) (P j) q (u, s) n y) → (∀ lo hi k, y ≠ .mark lo hi k) →
      Settles fun j => requestStep (x j) (P j) q (m j) n y ≤ I j := by
    intro h1 h2 h3
    obtain ⟨f, r, h4, h5⟩ := P1374.end_of (p := seqData P x t H) (ω := ()) g ha hf hq (m := (u, s)) (t := y)
      (.of_forall h2) (fun lo hi k h => absurd h (h3 lo hi k))
    refine Settles.congr (P1483.side_ev g ha h4 h0 hI) (h5.mono fun j h => ?_)
    rw [h1 j]
    exact iff_of_eq (congrArg (· ≤ I j) h)
  have des : ∀ j i, designatedStep (x j) (P j) q (m j) n i = designatedStep (x j) (P j) q (u, s) n i := by
    intro j i; simp only [designatedStep, hs j]
  cases y with
  | start => exact Or.inl (.of_forall fun j => Nat.zero_le _)
  | stop => exact absurd rfl (hv 0).2.1
  | beforeJump i =>
    refine fixed (fun j => by simp only [requestStep, des]) (fun j => ⟨trivial, by simp, fun i' h => ?_⟩) (by simp)
    rw [← des]; exact (hv j).2.2 i' h
  | afterJump i =>
    refine fixed (fun j => by simp only [requestStep, des]) (fun j => ⟨trivial, by simp, fun i' h => ?_⟩) (by simp)
    rw [← des]; exact (hv j).2.2 i' h
  | mark lo hi k =>
    obtain ⟨h1, h2, -, -⟩ := (hv 0).1
    set r := mosaicTime (u, []) (.mark lo hi k) with hr
    have hlim : Tendsto (fun j => mosaicTime (m j) (.mark lo hi k)) atTop (𝓝 r) := by
      have h3 := (tendsto_pi_nhds.1 hu (4, [], k))
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul h3)
    have hpos : ∀ j, 0 ≤ mosaicTime (m j) (.mark lo hi k) := fun j => h1.trans (hv j).1.2.2.1.le
    have hr0 : 0 ≤ r := ge_of_tendsto' hlim hpos
    have hne : r ≠ τ := by
      intro h
      apply h0
      have h3 := hQ a v ha lo hi k h1 h2
      rwa [← hr, h, Real.toNNReal_coe] at h3
    have hT := P1153.T_atTop (p := seqData P x t H) g.scale
    have hstep : Tendsto (fun j => ((requestStep (x j) (P j) q (m j) n (.mark lo hi k) : ℕ) : ℝ) / P1153.T (seqData P x t H) j)
        atTop (𝓝 r) := by
      have h4 : ∀ᶠ j in atTop, 0 < P1153.T (seqData P x t H) j := hT.eventually_gt_atTop 0
      have h5 : Tendsto (fun j => mosaicTime (m j) (.mark lo hi k) - 1 / P1153.T (seqData P x t H) j) atTop (𝓝 r) := by
        simpa using hlim.sub (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hT)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h5 hlim ?_ ?_
      · filter_upwards [h4] with j hj
        rw [le_div_iff₀ hj, sub_mul, one_div, inv_mul_cancel₀ hj.ne', mul_comm]
        exact (Nat.sub_one_lt_floor _).le
      · filter_upwards [h4] with j hj
        rw [div_le_iff₀ hj, mul_comm]
        exact Nat.floor_le (mul_nonneg hj.le (hpos j))
    have hA := P1374.at_tendsto g ha hI
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((P1374.lt_ev g tendsto_id hstep hA h).mono fun j h => h.le)
    · exact Or.inr ((P1374.lt_ev g tendsto_id hA hstep h).mono fun j h => not_le.2 h)

theorem MarksOwn_of : MarksOwn := by
  intro c hc l P x t H m hT hS g hF hR u s hs hu hQ i
  rcases owned_window g hF hR l i with h | ⟨n, y, z, a, v, I, τ, k, hr, ha, hf, -, h0, hI, -, h⟩
  · exact Or.inr h
  have hv := fun j => (valid_at hR hr j).2.2.2
  refine Settles.congr ?_ h
  have h1 := cut_side g (positive_of hR) hs hu hQ ha hf (y := y) (fun j => (hv j).1) h0 hI
  have h2 := cut_side g (positive_of hR) hs hu hQ ha hf (y := z) (fun j => (hv j).2.1) h0 hI
  exact h1.and (h2.not.congr (.of_forall fun j => not_le.symm))

end CriticalFK.P1159
#print axioms CriticalFK.P1159.MarksOwn_of
