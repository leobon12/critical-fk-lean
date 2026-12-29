import CriticalFK.P1906Mass
import CriticalFK.P1906Smooth
import CriticalFK.P1906Window
import CriticalFK.P1734End
import CriticalFK.P1158Tree
import CriticalFK.P1160Good
import CriticalFK.P487Disk

/-! P1906: children of the blue root: their perimeters are read from the first side; of two of them one was cut off by a step of the route; in the free pair their perimeters are of the order of the scale. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S03 S48 P594 P1691
open P1637 (Core coreTree coreLaw)

/-- The perimeter of a child is read from the first side. -/
theorem child_read {P : ℝ} {x : PalmSample} (hx : palmWeight P x ≠ 0) (i : ℕ) :
    diskPerimeter [i+1] x = capSize [i] (sideInput false (view x)) := by
  obtain ⟨h1, h2, -⟩ := P659.weight_support hx
  have h3 := P659.readCode_perimeters P660.ring_law hx
  have hp : 0 < (codeDisk (P659.readCode x) false).1 := by
    change 0 < (P659.readCode x).1.1
    rw [h3]; exact h2
  have h4 := look_eq h1 false hp [i]
  unfold capSize view
  rw [← h4]
  change diskPerimeter [i+1] x = (((finiteCaller x [i+1]).map (lookOf x.2.1)).map (·.2.2)).getD 0
  unfold diskPerimeter
  cases finiteCaller x [i+1] <;> rfl

theorem weight_ae (P : ℝ) : ∀ᵐ x ∂pairLaw P, palmWeight P x ≠ 0 := by
  apply Measure.ae_smul_measure
  exact (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr (.of_forall fun x hx => hx)

/-- Of two children with positive perimeter one was cut off. -/
theorem one_cut {x : PalmSample} {i j : ℕ} (hij : i ≠ j) (hi : 0 < diskPerimeter [i+1] x) (hj : 0 < diskPerimeter [j+1] x) :
    P1158.Cut x [i+1] ∨ P1158.Cut x [j+1] := by
  by_contra hn
  obtain ⟨n1, n2⟩ := not_or.1 hn
  have some_of : ∀ {l : S12.Address}, 0 < diskPerimeter l x → ∃ d, finiteCaller x l = some d ∧ 0 < d.disk.filling.1 := fun {l} h => by
    unfold diskPerimeter at h
    cases hc : finiteCaller x l with
    | none => rw [hc] at h; exact absurd h (lt_irrefl 0)
    | some d => rw [hc] at h; exact ⟨d, rfl, h⟩
  obtain ⟨d, d1, d2⟩ := some_of hi
  obtain ⟨d', e1, e2⟩ := some_of hj
  obtain ⟨g, g1, g2⟩ := P1734.survivor d1 (by simp) (by simp) n1
  obtain ⟨g', g3, g4⟩ := P1734.survivor e1 (by simp) (by simp) n2
  obtain rfl : g = g' := Option.some.inj (g1.symm.trans g3)
  obtain rfl : d = d' := Option.some.inj (g2.symm.trans g4)
  have h := P1158.callers_apart d1 e1 (by simpa using fun h => hij h.symm) (by simp [Above])
  obtain ⟨a⟩ : Nonempty (DiskDart d.disk.filling.2) := ⟨(P487.bd_exists _ d2 0).choose⟩
  exact Set.disjoint_left.1 h ⟨a, rfl⟩ ⟨a, rfl⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The perimeter converges with the node. -/
theorem perimeter_limit {x : ℕ → PalmSample} {a : S12.Address} {v : S12.PrimaryNode}
    (h : Tendsto (fun j => treeAt j (x j) a) atTop (𝓝 (.inr v))) :
    Tendsto (fun j => (diskPerimeter a (x j) : ℝ) / unitScale j) atTop (𝓝 (v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1)) := by
  have hP := P534.unitScale_tendsto
  have hc0 : Continuous (Sum.elim (fun _ => v) id : Unit ⊕ S12.PrimaryNode → S12.PrimaryNode) := continuous_const.sumElim continuous_id
  have hlim : Tendsto (fun j => Sum.elim (fun _ => v) id (treeAt j (x j) a)) atTop (𝓝 v) := (hc0.tendsto _).comp h
  have hex : ∀ᶠ j in atTop, treeAt j (x j) a ∈ range Sum.inr := h.eventually (isOpen_range_inr.mem_nhds ⟨v, rfl⟩)
  have hc1 : Continuous (fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1) := by fun_prop
  have hat : ContinuousAt (fun t => v.2.2.2.2.2.2.1 t) 0 := by
    have hr : ContinuousWithinAt (fun t => v.2.2.2.2.2.2.1 t) (Ioi 0) 0 := v.2.2.2.2.2.2.1.cadlag.1 0
    have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
    rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
  have hpath := P661.tendsto_eval ((hc1.tendsto _).comp hlim) hat
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  have low := (h0.tendsto _).comp hpath
  have up := low.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hP)
  rw [add_zero] at up
  have key : ∀ᶠ j in atTop, _ := (hex.and (hP.eventually_gt_atTop 1)).mono fun j (hj : treeAt j (x j) a ∈ range Sum.inr ∧ 1 < unitScale j) => by
    obtain ⟨⟨w, hw⟩, h1⟩ := hj
    have hc : ∃ c, finiteCaller (x j) a = some c := by
      cases hc : finiteCaller (x j) a with
      | none => simp only [treeAt, finitePrimary, hc] at hw; cases hw
      | some c => exact ⟨c, rfl⟩
    obtain ⟨c, hc⟩ := hc
    have e : diskPerimeter a (x j) = c.disk.filling.1 := by unfold diskPerimeter; rw [hc]; rfl
    have := P874.node_length hc h1 (pairAreaUnit (unitScale j)) v
    rw [← e] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low up (key.mono fun j h => h.1) (key.mono fun j h => h.2)

/-- **Perimeters of children in the free pair** are of the order of the scale. -/
theorem free_children (hM : CriticalFK.S48.FanMesh) (t1 : CriticalFK.S48.TreeExists) (t3 : CriticalFK.S48.FanTheorem) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, pairLaw (unitScale n) {x | ¬ (Win n c (diskPerimeter [M+1] x) ∧ Win n c (diskPerimeter [M+2] x))} ≤ ENNReal.ofReal ε := by
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := t1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨m', hm0, hmm, hX⟩ := P1698.fine_measurable hM h h0
  obtain ⟨Y, i5, i6, law, x, q, β, E, H, a1, a2, a3, a4, a5, a6⟩ := P1698.placed_all h h0 hm0 hmm hX (B := fun _ _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun ε _ => .of_forall fun P => by simp) unitScale_pos P534.unitScale_tendsto
  let R : P661.Raw Z Y := ⟨law, unitScale, x, fun y => (β y, q y), fun y side => P660.shutOf (E y side), H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hl : law.map R.q = coreLaw Φ := a5
  have hΦ := h.2.2.2.1
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 := by
      rw [hl]; exact Measure.quasiMeasurePreserving_snd.ae (P1376.typical_ae h)
    exact ae_of_ae_map hq.aemeasurable h1
  -- bad events
  let c : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have c0 : ∀ k, 0 < c k := fun k => by positivity
  let bad : ℕ → ℕ → Set Y := fun k n => {y | ¬ (Win n (c k) (diskPerimeter [M+1] (x n y)) ∧ Win n (c k) (diskPerimeter [M+2] (x n y)))}
  have mb : ∀ k n, MeasurableSet (bad k n) := fun k n => by
    have m : ∀ i, Measurable fun y => diskPerimeter [i] (x n y) := fun i => (P1157.diskPerimeter_measurable [i]).comp (a2 n).1
    exact (((m _) (win_measurable n (c k))).inter ((m _) (win_measurable n (c k)))).compl
  have one : ∀ᵐ y ∂law, ∀ i, ∃ r > (0:ℝ), Tendsto (fun j => (diskPerimeter [i+1] (x j y) : ℝ) / unitScale j) atTop (𝓝 r) := by
    filter_upwards [a6, typ] with y ⟨b1, _, _, b2, b3, _⟩ h2 i
    have hc := P661.conv_of (R := R) h0 P534.unitScale_tendsto ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2.pair s).1
    exact ⟨_, (P1160.fan_good h2 b1 _ _ _ _).start, perimeter_limit (hc [i+1])⟩
  have win_ev : ∀ {p : ℕ → ℕ} {r : ℝ}, 0 < r → Tendsto (fun j => (p j : ℝ) / unitScale j) atTop (𝓝 r) → ∀ᶠ k : ℕ in atTop, ∀ n ≥ k, Win n (c k) (p n) := by
    intro p r hr ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (Icc_mem_nhds (half_lt_self hr) (by linarith : r < 2 * r)))
    have hct : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop N, hct.eventually (ge_mem_nhds (half_pos hr)), hct.eventually (ge_mem_nhds (show (0:ℝ) < (2 * r)⁻¹ by positivity))] with k k1 k2 k3 n hn
    obtain ⟨l1, l2⟩ := hN n (k1.trans hn)
    have hu := unitScale_pos n
    refine ⟨(mul_le_mul_of_nonneg_right k2 hu.le).trans ((le_div_iff₀ hu).1 l1), ((div_le_iff₀ hu).1 l2).trans (mul_le_mul_of_nonneg_right ?_ hu.le)⟩
    exact (le_inv_comm₀ (c0 k) (by positivity)).1 k3
  let F : ℕ → Set Y := fun k => ⋃ n ≥ k, bad k n
  have mF : ∀ k, MeasurableSet (F k) := fun k => .iUnion fun n => .iUnion fun _ => mb k n
  have lim : Tendsto (fun k => law (F k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ∫⁻ y, (F k).indicator 1 y ∂law) atTop (𝓝 (∫⁻ _, 0 ∂law)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun k => (measurable_const (a := (1 : ℝ≥0∞))).indicator (mF k)) (fun k => ae_of_all _ fun y => ?_) (by simp) ?_
      · exact indicator_le_self' (fun _ _ => zero_le) y
      · filter_upwards [one] with y hy
        obtain ⟨r, hr, t⟩ := hy M
        obtain ⟨r', hr', t'⟩ := hy (M+1)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [win_ev hr t, win_ev hr' t'] with k k1 k2
        rw [indicator_of_notMem]
        simp only [F, mem_iUnion, not_exists]
        exact fun n hn hb => hb ⟨k1 n hn, k2 n hn⟩
    simp only [lintegral_zero] at h1
    refine h1.congr fun k => ?_
    rw [lintegral_indicator_one (mF k)]
  obtain ⟨k, hk⟩ := (lim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨c k, c0 k, by simp only [c]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [← (a2 n).2]
  have ms : MeasurableSet {x | ¬ (Win n (c k) (diskPerimeter [M+1] x) ∧ Win n (c k) (diskPerimeter [M+2] x))} :=
    (((P1157.diskPerimeter_measurable [M+1]) (win_measurable n (c k))).inter ((P1157.diskPerimeter_measurable [M+2]) (win_measurable n (c k)))).compl
  rw [Measure.map_apply (a2 n).1 ms]
  exact (measure_mono (subset_iUnion₂ (s := fun n (_ : n ≥ k) => bad k n) n hn)).trans hk

end CriticalFK.P1906
