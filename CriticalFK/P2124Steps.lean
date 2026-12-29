import CriticalFK.P2124Words
import CriticalFK.P1879Block

/-! P2124: large bridges of a route and the times of the limit path: the landing and the low of the side before it. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open S03 S08 S48 I01 P656 P1153 P1291 P1879

theorem caller_side {k : ℕ} {x : FiniteSample k} (d : FanCaller (ST1.representative x.1.1)) {P : ℝ} (hP : 1 < P) (s : F14.Side) (u : ℝ≥0) :
    sideV (callerPath x d P) s u = ((P661.callerSides x d ⌊(u : ℝ) * F05.peelingTime P⌋₊).get s : ℝ) / P := by
  rw [P661.callerPath_eq]
  cases s
  · exact path_zero hP _ _
  · exact path_one hP _ _

/-- One large bridge at one sample. -/
theorem step_near {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)} {P δ η : ℝ} (hP : 1 < P) (hδ : 0 < δ) (hη : 8 * δ ≤ η)
    {w : S12.SidePath} {K : ℝ≥0} {l : ℝ≥0 ≃o ℝ≥0} (l1 : ∀ t, |(l t : ℝ) - t| ≤ δ) (l2 : ∀ t ≤ K, dist (callerPath x d P (l t)) (w t) ≤ δ)
    (hK : ((callerTrace x d).length : ℝ) / F05.peelingTime P + δ ≤ K) {n : ℕ} {e} (he : (callerTrace x d)[n]? = some e) {s : F14.Side} {i : ℕ}
    (hs : e.step = .bridge s i) (hi : η * P ≤ i) :
    ∃ t ≤ K, η / 2 ≤ |G w t| ∧ sideV w s t < Function.leftLim (sideV w s) t ∧ |((e.after.frame.lengths.get s : ℕ) : ℝ) / P - sideV w s t| ≤ δ ∧
      (∀ m ≤ n, valley w s t - δ ≤ ((P661.callerSides x d m).get s : ℝ) / P) ∧ ∃ m ≤ n, ((P661.callerSides x d m).get s : ℝ) / P ≤ valley w s t + δ := by
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  have hn := (List.getElem?_eq_some_iff.1 he).1
  let q : ℕ → ℝ≥0 := fun m => ⟨(m : ℝ) / F05.peelingTime P, by positivity⟩
  have hq : ∀ m, (q m : ℝ) * F05.peelingTime P = m := fun m => div_mul_cancel₀ _ hT.ne'
  set τ := l.symm (q (n + 1)) with hτ
  have lτ : l τ = q (n + 1) := l.apply_symm_apply _
  have qm : StrictMono q := fun a b hab => by
    rw [← NNReal.coe_lt_coe]; exact div_lt_div_of_pos_right (by exact_mod_cast hab) hT
  have τ0 : 0 < τ := by
    rw [← l.lt_iff_lt, lτ, show l 0 = 0 from l.map_bot, ← NNReal.coe_lt_coe]
    exact div_pos (by positivity) hT
  have τK : τ ≤ K := by
    have h1 := (abs_le.1 (l1 τ)).1
    rw [lτ] at h1
    have h2 : (q (n + 1) : ℝ) ≤ (callerTrace x d).length / F05.peelingTime P := div_le_div_of_nonneg_right (by exact_mod_cast hn) hT.le
    rw [← NNReal.coe_le_coe]; linarith
  have hside : ∀ t ≤ K, ∀ s, |((P661.callerSides x d ⌊(l t : ℝ) * F05.peelingTime P⌋₊).get s : ℝ) / P - sideV w s t| ≤ δ := fun t ht s => by
    rw [← caller_side d hP]; exact (sideV_dist _ _ _ _ _).trans (l2 t ht)
  have cell : ∀ u, u < τ → ⌊(l u : ℝ) * F05.peelingTime P⌋₊ ≤ n := fun u hu => by
    have h1 : l u < q (n + 1) := by rw [← lτ]; exact l.strictMono hu
    have h2 : (l u : ℝ) * F05.peelingTime P < (n + 1 : ℕ) := by rw [← hq]; exact mul_lt_mul_of_pos_right (by exact_mod_cast h1) hT
    have := (Nat.floor_lt (by positivity)).2 h2
    omega
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, τ0⟩
  -- after and before the step
  have aft : ∀ s, |((P661.callerSides x d (n + 1)).get s : ℝ) / P - sideV w s τ| ≤ δ := fun s => by
    have := hside τ τK s
    rwa [lτ, hq, Nat.floor_natCast] at this
  have bef : ∀ s, |((P661.callerSides x d n).get s : ℝ) / P - Function.leftLim (sideV w s) τ| ≤ δ := fun s => by
    refine le_of_tendsto ((tendsto_const_nhds (x := ((P661.callerSides x d n).get s : ℝ) / P)).sub (sideV_left w s τ)).abs ?_
    have h3 : l.symm (q n) < τ := l.symm.strictMono (qm (Nat.lt_succ_self n))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3), self_mem_nhdsWithin] with u hu hlt
    have h4 : ⌊(l u : ℝ) * F05.peelingTime P⌋₊ = n := by
      refine le_antisymm (cell u hlt) ?_
      rw [Nat.le_floor_iff (by positivity), ← hq n]
      have : q n < l u := by rw [← l.symm.lt_iff_lt, l.symm_apply_apply]; exact hu
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this.le) hT.le
    have := hside u ((le_of_lt hlt).trans τK) s
    rwa [h4] at this
  have hst := sides_step x d he
  have eaft : P661.callerSides x d (n + 1) = e.after.frame.lengths := sides_succ d he
  rw [hs] at hst
  simp only [lengthStep] at hst
  split_ifs at hst with hle
  have hst := Option.some.inj hst
  have e1 : ((P661.callerSides x d (n + 1)).get s : ℝ) = (P661.callerSides x d n).get s - (i + 2) := by
    rw [← hst]
    have : ((P661.callerSides x d n).set s ((P661.callerSides x d n).get s - i - 2)).get s = (P661.callerSides x d n).get s - i - 2 := by
      cases s <;> rfl
    rw [this, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : (P661.callerSides x d (n + 1)).get s.other = (P661.callerSides x d n).get s.other := by
    rw [← hst]; cases s <;> rfl
  have hi' : η ≤ (i : ℝ) / P := (le_div_iff₀ hP0).2 hi
  have e3 : ((P661.callerSides x d (n + 1)).get s : ℝ) / P = ((P661.callerSides x d n).get s : ℝ) / P - (i / P + 2 / P) := by rw [e1]; ring
  have h2P : 0 < 2 / P := by positivity
  have a1 := abs_le.1 (aft s); have b1 := abs_le.1 (bef s)
  have a2 := abs_le.1 (aft s.other); have b2 := abs_le.1 (bef s.other)
  rw [e2] at a2
  have hG : G w τ = (sideV w s τ - Function.leftLim (sideV w s) τ) + (sideV w s.other τ - Function.leftLim (sideV w s.other) τ) := by
    unfold P1153.G
    have h1 : Function.leftLim (tot w) τ = Function.leftLim (sideV w s) τ + Function.leftLim (sideV w s.other) τ := by
      refine tendsto_nhds_unique (tot_left w τ) (((sideV_left w s τ).add (sideV_left w s.other τ)).congr fun u => ?_)
      cases s
      · rfl
      · exact add_comm _ _
    have h2 : tot w τ = sideV w s τ + sideV w s.other τ := by
      cases s
      · rfl
      · exact add_comm _ _
    rw [h1, h2]; ring
  refine ⟨τ, τK, ?_, by linarith, by rw [← eaft]; exact aft s, fun m hm => ?_, ?_⟩
  · rw [hG, le_abs]; right; linarith
  · have h3 : l.symm (q m) < τ := l.symm.strictMono (qm (Nat.lt_succ_of_le hm))
    have h4 := hside _ (h3.le.trans τK) s
    rw [l.apply_symm_apply, hq, Nat.floor_natCast] at h4
    have hb : BddBelow (sideV w s '' {u | u < τ}) := by
      refine ⟨-δ, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have h5 := (abs_le.1 (hside u ((le_of_lt hu).trans τK) s)).2
      have h6 : (0 : ℝ) ≤ ((P661.callerSides x d ⌊(l u : ℝ) * F05.peelingTime P⌋₊).get s : ℝ) / P := by positivity
      linarith
    have h5 : valley w s τ ≤ sideV w s (l.symm (q m)) := csInf_le hb ⟨_, h3, rfl⟩
    linarith [(abs_le.1 h4).1]
  · obtain ⟨m, m1, m2⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (n + 1)) ⟨0, by simp⟩ fun m => (P661.callerSides x d m).get s
    refine ⟨m, Nat.lt_succ_iff.1 (Finset.mem_range.1 m1), ?_⟩
    rw [← sub_le_iff_le_add]
    refine le_csInf (Set.Nonempty.image _ ⟨0, τ0⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h5 := (abs_le.1 (hside u ((le_of_lt hu).trans τK) s)).2
    have h6 : (P661.callerSides x d m).get s ≤ (P661.callerSides x d ⌊(l u : ℝ) * F05.peelingTime P⌋₊).get s := by
      rw [← m2]; exact Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le (cell u hu)))
    have h7 : ((P661.callerSides x d m).get s : ℝ) / P ≤ ((P661.callerSides x d ⌊(l u : ℝ) * F05.peelingTime P⌋₊).get s : ℝ) / P := by gcongr
    linarith

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- **Large bridges stand at finitely many times.** -/
theorem steps_near (H : Calm p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset ℝ≥0, (∀ t ∈ T, 0 < t ∧ (t : ℝ≥0∞) < life v) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d →
      ∀ n e, (callerTrace (p.finite j ω).2.1 d)[n]? = some e → ∀ (s : F14.Side) (i : ℕ), e.step = .bridge s i → η * p.scale j ≤ i →
        ∃ t ∈ T, sideV (path v) s t < Function.leftLim (sideV (path v) s) t ∧ |((e.after.frame.lengths.get s : ℕ) : ℝ) / p.scale j - sideV (path v) s t| ≤ ε ∧
          (∀ m ≤ n, valley (path v) s t - ε ≤ ((P661.callerSides (p.finite j ω).2.1 d m).get s : ℝ) / p.scale j) ∧
          ∃ m ≤ n, ((P661.callerSides (p.finite j ω).2.1 d m).get s : ℝ) / p.scale j ≤ valley (path v) s t + ε := by
  have hN := P1160.node_good H.typ.conv.good hv
  obtain ⟨-, h2, h3⟩ := node_parts H.good.scale hv (H.good.node A) (H.good.life A v hv)
  set Λ := (life v).toReal
  have hΛ : 0 ≤ Λ := ENNReal.toReal_nonneg
  refine ⟨(finite_big (path v) (Λ + 2).toNNReal (half_pos hη)).toFinset, fun t ht => ?_, fun ε hε => ?_⟩
  · obtain ⟨-, h4⟩ := (Set.Finite.mem_toFinset _).1 ht
    have h5 : G (path v) t ≠ 0 := fun h => by rw [h, abs_zero] at h4; linarith
    refine ⟨pos_iff_ne_zero.2 fun h => h5 (by rw [h, G_zero]), ?_⟩
    have h6 : (t : ℝ) < (life v).toReal := hN.last t h5
    rw [← ENNReal.ofReal_toReal (H.good.life A v hv), ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2).2 h6
  · set δ := min (min ε (η / 8)) 1 with hδ
    have hδ0 : 0 < δ := lt_min (lt_min hε (by positivity)) one_pos
    have d1 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have d2 : δ ≤ η / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have d3 : δ ≤ 1 := min_le_right _ _
    filter_upwards [h2.eventually_lt_const (lt_add_one Λ), h3 δ hδ0 (Λ + 2).toNNReal, H.good.scale.eventually_gt_atTop 1] with j k2 k3 hj d hd n e he s i hs hi
    rw [show requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 d by simp [requestTrace, hd]] at k2
    obtain ⟨l, l1, l2⟩ := k3 d hd
    have k2 : ((callerTrace (p.finite j ω).2.1 d).length : ℝ) / F05.peelingTime (p.scale j) < Λ + 1 := k2
    obtain ⟨t, t1, t2, t3, t4, t5, m, m1, m2⟩ := step_near (η := η) hj hδ0 (by linarith) l1 l2 (by rw [Real.coe_toNNReal _ (by linarith)]; linarith) he hs hi
    exact ⟨t, (Set.Finite.mem_toFinset _).2 ⟨t1, t2⟩, t3, t4.trans d1, fun m hm => le_trans (by linarith) (t5 m hm), m, m1, m2.trans (by linarith)⟩

end CriticalFK.P2124
