import CriticalFK.P1819Fit
import CriticalFK.P1374Follow

/-! P1819: the marks of a birth converge at a sample which is only `Fit`. The source of a fresh caller and the positions of
its list are labels of its node; the position of an entry in the rim which starts at the source is their difference mod 1. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1311

/-- Place in the rotated list, from the two places in the list. -/
theorem turn {N s i : ℕ} (hs : s < N) (hi : i < N) :
    (i : ℝ) = ((s + i) % N : ℕ) - s + if (s + i) % N < s then (N : ℝ) else 0 := by
  rcases lt_or_ge (s + i) N with h | h
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega)]; push_cast; ring
  · have e : (s + i) % N = s + i - N := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e, ite_eq_left (by omega), Nat.cast_sub h]; push_cast; ring

theorem spot_lt {N : ℕ} (hN : 0 < N) (u : ℝ) : spot N u < N := by
  unfold spot
  cases h : cyclicSlot N u with
  | none => simpa using hN
  | some i => simp

theorem slot_some {N : ℕ} (hN : 0 < N) (u : ℝ) : ∃ i : Fin N, cyclicSlot N u = some i ∧ i.val = spot N u := by
  unfold spot cyclicSlot
  rw [dite_eq_left hN]
  exact ⟨_, rfl, by simp⟩

/-- Labels of the node of a fresh caller. -/
theorem fresh_node {x : PalmSample} {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {e : Bool} (hN : 0 < D.filling.1)
    (hD : D.boundary.Nodup) (b : ℕ) (P u : ℝ) :
    (callerNode x.2.1 (freshCaller x.2.1 D e) b P u).2.2.2.1 = sourceSeed x.2.1.2 D.key ∧
    ∀ k, (callerNode x.2.1 (freshCaller x.2.1 D e) b P u).2.2.2.2.2.2.2.1 k =
      .inr ((((spot D.filling.1 (sourceSeed x.2.1.2 D.key) + spot D.filling.1 (targetSeed x.2.1.2 D.key k)) %
        D.filling.1 : ℕ) : ℝ) / D.filling.1) := by
  refine ⟨by simp [callerNode, freshCaller, hN], fun k => ?_⟩
  set s := spot D.filling.1 (sourceSeed x.2.1.2 D.key) with hs
  have hl : D.boundary.length = D.filling.1 := P656.boundary_length D
  have hl' : (D.boundary.rotate s).length = D.filling.1 := by rw [List.length_rotate, hl]
  obtain ⟨i, h1, h2⟩ := slot_some hN (targetSeed x.2.1.2 D.key k)
  have ht : (freshCaller x.2.1 D e).targetAt x.2.1 k = some (D.boundary[(s + i.val) % D.filling.1]'(by
      rw [hl]; exact Nat.mod_lt _ hN)) := by
    change ((cyclicSlot (D.boundary.rotate s).length (targetSeed x.2.1.2 D.key k)).bind
      fun i => (D.boundary.rotate s)[i.val]?) = _
    rw [hl', h1, Option.bind_some, List.getElem?_rotate (by rw [hl]; exact i.isLt)]
    simp only [hl, Nat.add_comm i.val s]
    exact List.getElem?_eq_getElem _
  simp only [callerNode, ht]
  rw [← h2]
  change Sum.inr ((D.boundary.idxOf _ : ℝ) / D.filling.1) = _
  rw [hD.idxOf_getElem]

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- The perimeter of a primary disk converges. -/
theorem rim_limit (g : Fit p ω m) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) :
    ∃ l : ℝ, Tendsto (fun j => ((((finiteCaller (p.finite j ω) a).map fun c => c.disk.filling.1).getD 0 : ℕ) : ℝ) /
      p.scale j) atTop (𝓝 l) := by
  obtain ⟨h1, h2⟩ := P873.node_limit hv (g.base.node a)
  have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
  have hat : ContinuousAt (fun t => path v t) 0 := by
    have hr : ContinuousWithinAt (fun t => path v t) (Ioi 0) 0 := (path v).cadlag.1 0
    have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
    rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
  have hpath := P661.tendsto_eval ((hc1.tendsto _).comp h1) hat
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  have h3 := (h0.tendsto _).comp hpath
  have h4 : Tendsto (fun j => 2 / p.scale j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g.base.scale
  have h5 := h3.add h4
  rw [add_zero] at h5
  refine ⟨_, tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h5 ?_ ?_⟩
  · filter_upwards [h2, g.base.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    rw [hc]
    exact (P873.node_length hc hP (pairAreaUnit (p.scale j)) v).1
  · filter_upwards [h2, g.base.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    rw [hc]
    exact (P873.node_length hc hP (pairAreaUnit (p.scale j)) v).2

/-- **The marks of a birth converge.** -/
theorem birth_limit (g : Fit p ω m) {b : S12.Address} (i : ℕ)
    (h : ∀ᶠ j in atTop, ∃ D e, mosaicCaller (p.finite j ω) b = some (freshCaller (p.finite j ω).2.1 D e)) :
    ∃ w, Tendsto (fun j => (birthMarkValue (p.finite j ω) (b, i) : ℝ) / p.scale j) atTop (𝓝 w) := by
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g.base b (h.mono fun j ⟨D, e, h⟩ => ⟨_, h⟩)
  obtain ⟨l, hl⟩ := rim_limit g hv
  obtain ⟨n1, n2⟩ := P873.node_limit hv (g.base.node a)
  set N : ℕ → ℕ := fun j => ((finiteCaller (p.finite j ω) a).map fun c => c.disk.filling.1).getD 0 with hNd
  let s : ℕ → ℝ := fun j => finitePrimarySource (p.finite j ω) a
  let t : ℕ → ℕ → ℝ := fun k j => finitePrimaryTarget (p.finite j ω) a k
  have key : ∀ᶠ j in atTop, 0 < N j ∧
      (Sum.elim (fun _ => v) id (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)).2.2.2.1 = s j ∧
      (∀ k, (Sum.elim (fun _ => v) id (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)).2.2.2.2.2.2.2.1 k =
        .inr ((((spot (N j) (s j) + spot (N j) (t k j)) % N j : ℕ) : ℝ) / N j)) ∧
      ∀ i, birthMarkValue (p.finite j ω) (b, i) =
        (spot (N j) (match i with | 0 => s j | k + 1 => t k j) : ℕ) := by
    filter_upwards [h, hf, g.full a] with j ⟨D, e, h1⟩ h2 ⟨c, h4, h5⟩
    have h3 : finiteCaller (p.finite j ω) a = some (freshCaller (p.finite j ω).2.1 D e) := h2 ▸ h1
    cases h3.symm.trans h4
    have hD := P656.boundary_nodup D (P505.finiteCaller_injective _ a h3)
    have eN : N j = D.filling.1 := by simp [N, h3, freshCaller]
    have es : s j = sourceSeed (p.finite j ω).2.1.2 D.key := by simp [s, h3, finitePrimarySource, freshCaller]
    have et : ∀ k, t k j = targetSeed (p.finite j ω).2.1.2 D.key k := fun k => by
      simp [t, h3, finitePrimaryTarget, freshCaller]
    obtain ⟨q1, q2⟩ := fresh_node (x := p.finite j ω) (e := e) h5 hD (Encodable.encode a) (p.scale j) (pairAreaUnit (p.scale j))
    simp only [finitePrimary, h3, Sum.elim_inr, id, eN, es, et]
    exact ⟨h5, q1, q2, fun i => by rw [fresh_value h1 hD i]; cases i <;> rfl⟩
  have c1 : Continuous fun v : S12.PrimaryNode => v.2.2.2.1 := by fun_prop
  have c2 : ∀ k, Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.2.1 k := fun k => by fun_prop
  have hs : Tendsto s atTop (𝓝 v.2.2.2.1) := ((c1.tendsto _).comp n1).congr' (key.mono fun j hj => hj.2.1)
  have hsr : ∀ᶠ j in atTop, s j ∈ Ico (0:ℝ) 1 := Eventually.of_forall fun j => g.seeds j _
  have hS := spot_limit g.base.scale hl hs hsr
  rcases i with - | k
  · refine ⟨_, hS.congr' ?_⟩
    filter_upwards [key] with j hj
    rw [hj.2.2.2 0, Int.cast_natCast]
  have hl0 : 0 ≤ l := by
    refine ge_of_tendsto hl ?_
    filter_upwards [g.base.scale.eventually_gt_atTop 0] with j hj
    positivity
  rcases hl0.eq_or_lt with rfl | hl1
  · refine ⟨0, squeeze_zero' ?_ ?_ hl⟩ <;>
      filter_upwards [key, g.base.scale.eventually_gt_atTop 0] with j hj hP <;> rw [hj.2.2.2 (k + 1), Int.cast_natCast]
    · positivity
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (spot_lt hj.1 _).le) hP.le
  have hN : Tendsto (fun j => (N j : ℝ)) atTop atTop := by
    refine (hl.pos_mul_atTop hl1 g.base.scale).congr' ?_
    filter_upwards [g.base.scale.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  have hk : Tendsto (fun j => (Sum.inr ((((spot (N j) (s j) + spot (N j) (t k j)) % N j : ℕ) : ℝ) / N j) : Unit ⊕ ℝ)) atTop
      (𝓝 (v.2.2.2.2.2.2.2.1 k)) := (((c2 k).tendsto _).comp n1).congr' (key.mono fun j hj => hj.2.2.1 k)
  obtain ⟨π, hπ⟩ : ∃ π, v.2.2.2.2.2.2.2.1 k = .inr π := by
    rcases h0 : v.2.2.2.2.2.2.2.1 k with ⟨⟩ | π
    · rw [h0] at hk
      obtain ⟨j, hj⟩ := (hk.eventually (isOpen_range_inl.mem_nhds ⟨(), rfl⟩)).exists
      obtain ⟨_, hj⟩ := hj
      cases hj
    · exact ⟨π, rfl⟩
  have hne : π ≠ v.2.2.2.1 := fun h0 => g.apart a v hv k (by rw [hπ, h0])
  rw [hπ] at hk
  have hk' : Tendsto (fun j => (((spot (N j) (s j) + spot (N j) (t k j)) % N j : ℕ) : ℝ) / N j) atTop (𝓝 π) :=
    (Topology.IsInducing.tendsto_nhds_iff Topology.IsEmbedding.inr.isInducing).2 hk
  have hS' : Tendsto (fun j => (spot (N j) (s j) : ℝ) / N j) atTop (𝓝 v.2.2.2.1) := by
    have h1 := spot_limit (l := 1) hN (tendsto_const_nhds.congr' (key.mono fun j hj =>
      (div_self (by exact_mod_cast hj.1.ne' : (N j : ℝ) ≠ 0)).symm)) hs hsr
    have h2 : 0 ≤ v.2.2.2.1 := ge_of_tendsto hs (hsr.mono fun j hj => hj.1)
    rwa [mul_one, max_eq_left h2] at h1
  have hd := hk'.sub hS'
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, ∀ᶠ j in atTop, (if (spot (N j) (s j) + spot (N j) (t k j)) % N j < spot (N j) (s j) then (1:ℝ) else 0) = δ := by
    rcases lt_or_gt_of_ne hne with h0 | h0
    · refine ⟨1, ?_⟩
      filter_upwards [hk'.eventually_lt hS' h0, key] with j h1 h2
      have h3 : (0:ℝ) < N j := by exact_mod_cast h2.1
      rw [ite_eq_left (by exact_mod_cast (div_lt_div_iff_of_pos_right h3).1 h1)]
    · refine ⟨0, ?_⟩
      filter_upwards [hS'.eventually_lt hk' h0, key] with j h1 h2
      have h3 : (0:ℝ) < N j := by exact_mod_cast h2.1
      rw [ite_eq_right (not_lt.2 (by exact_mod_cast ((div_lt_div_iff_of_pos_right h3).1 h1).le))]
  refine ⟨_, ((hd.add_const δ).mul hl).congr' ?_⟩
  filter_upwards [key, hδ] with j hj h1
  have h3 : (N j : ℝ) ≠ 0 := by exact_mod_cast hj.1.ne'
  rw [hj.2.2.2 (k + 1), Int.cast_natCast, ← h1]
  have h2 := turn (spot_lt hj.1 (s j)) (spot_lt hj.1 (t k j))
  change _ = (spot (N j) (t k j) : ℝ) / p.scale j
  rw [h2]
  change _ * ((N j : ℝ) / p.scale j) = _
  split_ifs <;> field_simp <;> ring

end CriticalFK.P1819
