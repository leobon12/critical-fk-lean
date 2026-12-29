import CriticalFK.P1311Node
import CriticalFK.P562StageTape
import CriticalFK.P655Slots
import CriticalFK.P958Main
import CriticalFK.P505Incidence

/-! P1311: the birth of an inherited pool is a fresh caller, and the positions of its marks converge in
the unit of perimeter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S08 I01 P1153

/-! ## Elementary limits -/

theorem floor_limit {y P : ℕ → ℝ} {l : ℝ} (hP : Tendsto P atTop atTop) (h : Tendsto (fun j => y j / P j) atTop (𝓝 l)) :
    Tendsto (fun j => (⌊y j⌋₊ : ℝ) / P j) atTop (𝓝 (max l 0)) := by
  have h1 : Tendsto (fun j => max (y j / P j) 0) atTop (𝓝 (max l 0)) := h.max tendsto_const_nhds
  have h2 : Tendsto (fun j => 1 / P j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h1 ?_ ?_
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    have := Nat.lt_floor_add_one (y j)
    rcases le_total (y j) 0 with h0 | h0
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h0 hj.le)]
      have : 0 ≤ (⌊y j⌋₊ : ℝ) / P j := by positivity
      have : 0 < 1 / P j := by positivity
      linarith
    · rw [max_eq_left (by positivity), ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hj.le
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rcases le_total (y j) 0 with h0 | h0
    · simp [Nat.floor_of_nonpos h0]
    · exact (div_le_div_of_nonneg_right (Nat.floor_le h0) hj.le).trans (le_max_left _ _)

theorem natsub_limit {a b : ℕ → ℕ} {P : ℕ → ℝ} {k l : ℝ} (hP : Tendsto P atTop atTop)
    (ha : Tendsto (fun j => (a j : ℝ) / P j) atTop (𝓝 k)) (hb : Tendsto (fun j => (b j : ℝ) / P j) atTop (𝓝 l)) :
    Tendsto (fun j => ((a j - b j : ℕ) : ℝ) / P j) atTop (𝓝 (max (k - l) 0)) := by
  refine ((ha.sub hb).max tendsto_const_nhds).congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with j hj
  rcases le_total (b j) (a j) with h | h
  · have h' : (b j : ℝ) ≤ a j := by exact_mod_cast h
    rw [Nat.cast_sub h, ← sub_div, max_eq_left (div_nonneg (by linarith) hj.le)]
  · have h' : (a j : ℝ) ≤ b j := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, ← sub_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hj.le)]
    simp

/-- Position of a mark on a rim. -/
def spot (N : ℕ) (u : ℝ) : ℕ := ((cyclicSlot N u).map Fin.val).getD 0

theorem spot_floor {N : ℕ} {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) : spot N u = ⌊u * N⌋₊ := by
  unfold spot
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cyclicSlot]
  · obtain ⟨i, h1, h2⟩ := P655.slot_val hN hu.1 hu.2
    simp [h1, h2]

theorem spot_limit {N : ℕ → ℕ} {u P : ℕ → ℝ} {l σ : ℝ} (hP : Tendsto P atTop atTop)
    (hN : Tendsto (fun j => (N j : ℝ) / P j) atTop (𝓝 l)) (hu : Tendsto u atTop (𝓝 σ))
    (h : ∀ᶠ j in atTop, u j ∈ Ico (0:ℝ) 1) :
    Tendsto (fun j => (spot (N j) (u j) : ℝ) / P j) atTop (𝓝 (max (σ * l) 0)) := by
  refine (floor_limit hP ((hu.mul hN).congr fun j => (mul_div_assoc _ _ _).symm)).congr' ?_
  filter_upwards [h] with j hj
  rw [spot_floor hj]

/-! ## The birth of a pool -/

theorem child_take (n : S12.Address) (s : ℕ) : (P873.child n s).length = n.length + 1 ∧
    (P873.child n s).take n.length = n := by
  unfold P873.child
  split_ifs with h
  · simp [h]
  · simp

theorem address_cases (n : S12.Address) : n = [] ∨ n = [0] ∨ ∃ l s, n = P873.child l s := by
  induction n using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton l s _ =>
    rcases eq_or_ne l [] with rfl | hl
    · rcases s with - | s
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨[], s, by simp [P873.child]⟩)
    · exact .inr (.inr ⟨l, s, by simp [P873.child, hl]⟩)

/-- A caller is a complete birth or continues the pool of its parent. -/
theorem fresh_or_parent {x : PalmSample} {n : S12.Address} {c} (h : mosaicCaller x n = some c) :
    (∃ D b, c = freshCaller x.2.1 D b) ∨
      ∃ i < n.length, ∃ d, mosaicCaller x (n.take i) = some d ∧ d.poolKey = c.poolKey := by
  rcases address_cases n with rfl | rfl | ⟨l, s, rfl⟩
  · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact .inl ⟨_, _, (Option.some.inj h).symm⟩
  · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact .inl ⟨_, _, (Option.some.inj h).symm⟩
  · rw [P873.mosaicCaller_child] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    have hc : ∃ e, c = detachedCaller x.2.1 d e := by
      simp only [descendMosaicCaller, Bind.bind] at h
      obtain ⟨⟨f, κ, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split_ifs at h
      obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨e, (Option.some.inj h).symm⟩
    obtain ⟨e, rfl⟩ := hc
    unfold detachedCaller
    split
    · exact .inl ⟨_, _, rfl⟩
    · dsimp only
      split_ifs with h0
      · exact .inl ⟨_, _, rfl⟩
      · obtain ⟨q1, q2⟩ := child_take l s
        exact .inr ⟨l.length, by omega, d, by rw [q2, hd], rfl⟩

/-- **The first ancestor with the same pool is a complete birth.** -/
theorem birth_fresh {x : PalmSample} {n : S12.Address} {c} (h : mosaicCaller x n = some c) :
    ∃ D b, mosaicCaller x (poolBirth x n) = some (freshCaller x.2.1 D b) := by
  unfold poolBirth
  simp only [h]
  set f : ℕ → Bool := fun j => decide (((mosaicCaller x (n.take j)).map (fun d => d.poolKey = c.poolKey)).getD (false = true))
  have hf : ∀ j, f j = true ↔ ∃ d, mosaicCaller x (n.take j) = some d ∧ d.poolKey = c.poolKey := by
    intro j
    simp only [f]
    cases mosaicCaller x (n.take j) <;> simp
  obtain ⟨j, hj⟩ : ∃ j, (List.range (n.length + 1)).find? f = some j := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨n.length, by simp, (hf _).mpr ⟨c, by simpa using h, rfl⟩⟩
  obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.mp hj
  change ∃ D b, mosaicCaller x (n.take (((List.range (n.length + 1)).find? f).getD n.length)) = _
  rw [hj, Option.getD_some]
  obtain ⟨d, hd, hk⟩ := (hf j).mp h1
  rcases fresh_or_parent hd with ⟨D, b, rfl⟩ | ⟨i, hi, d', hd', hk'⟩
  · exact ⟨D, b, hd⟩
  · have hij : i < j := hi.trans_le (by simp)
    rw [List.take_take, min_eq_left hij.le] at hd'
    have := h3 i hij
    rw [(hf i).mpr ⟨d', hd', hk'.trans hk⟩] at this
    simp at this

/-! ## The value of a mark -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The perimeter of a primary disk converges. -/
theorem rim_limit (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) :
    ∃ l : ℝ, Tendsto (fun j => ((((finiteCaller (p.finite j ω) a).map fun c => c.disk.filling.1).getD 0 : ℕ) : ℝ) /
      p.scale j) atTop (𝓝 l) := by
  obtain ⟨h1, h2⟩ := P873.node_limit hv (g.node a)
  have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
  have hat : ContinuousAt (fun t => path v t) 0 := by
    have hr : ContinuousWithinAt (fun t => path v t) (Ioi 0) 0 := (path v).cadlag.1 0
    have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
    rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
  have hpath := P661.tendsto_eval ((hc1.tendsto _).comp h1) hat
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  have h3 := (h0.tendsto _).comp hpath
  have h4 : Tendsto (fun j => 2 / p.scale j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g.scale
  have h5 := h3.add h4
  rw [add_zero] at h5
  refine ⟨_, tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h5 ?_ ?_⟩
  · filter_upwards [h2, g.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    rw [hc]
    exact (P873.node_length hc hP (pairAreaUnit (p.scale j)) v).1
  · filter_upwards [h2, g.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    rw [hc]
    exact (P873.node_length hc hP (pairAreaUnit (p.scale j)) v).2

/-- The seeds of the finite samples are numbers in `[0,1)`. -/
def SeedRange (p : PrimaryData Ω) (ω : Ω) : Prop := ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ico (0:ℝ) 1

theorem seed_range (hp : IsPrimaryExtraction p) : ∀ᵐ ω ∂p.law, SeedRange p ω := by
  refine ae_all_iff.mpr fun j => ?_
  obtain ⟨-, hm, hl⟩ := hp.2.1 j
  have h1 : ∀ᵐ u ∂seedsLaw, ∀ q : SeedKey, u q ∈ Ico (0:ℝ) 1 := ae_all_iff.mpr P958.coordinate_range
  have h2 := (P562.pairLaw_tape_ac (p.scale j)).ae_le h1
  have h3 := ae_of_ae_map P562.palmTape_measurable.aemeasurable h2
  rw [← hl] at h3
  exact ae_of_ae_map hm.aemeasurable h3

theorem list_value {l : List ℕ} (hl : l.Nodup) (u : ℝ) :
    ((((cyclicSlot l.length u).bind fun i => l[i.val]?).map fun t => l.idxOf t)).getD 0 = spot l.length u := by
  unfold spot
  cases cyclicSlot l.length u with
  | none => simp
  | some i => simp [hl.idxOf_getElem _ i.isLt]

theorem fresh_value {x : PalmSample} {b : S12.Address} {D e} (h : mosaicCaller x b = some (freshCaller x.2.1 D e))
    (hD : D.boundary.Nodup) (i : ℕ) : birthMarkValue x (b, i) =
      (spot D.filling.1 (match i with | 0 => sourceSeed x.2.1.2 D.key | j + 1 => targetSeed x.2.1.2 D.key j) : ℕ) := by
  unfold birthMarkValue
  simp only [h]
  rcases i with - | j
  · rfl
  · have h1 := list_value (l := D.boundary.rotate (spot D.filling.1 (sourceSeed x.2.1.2 D.key))) (List.nodup_rotate.mpr hD)
      (targetSeed x.2.1.2 D.key j)
    have h2 : (D.boundary.rotate (spot D.filling.1 (sourceSeed x.2.1.2 D.key))).length = D.filling.1 := by
      rw [List.length_rotate, P656.boundary_length]
    exact congrArg (Nat.cast : ℕ → ℤ) (h1.trans (by rw [h2]))

/-- **The marks of a birth converge.** -/
theorem birth_limit (g : Good p ω) (hu : SeedRange p ω) {b : S12.Address} (i : ℕ)
    (h : ∀ᶠ j in atTop, ∃ D e, mosaicCaller (p.finite j ω) b = some (freshCaller (p.finite j ω).2.1 D e)) :
    ∃ w, Tendsto (fun j => (birthMarkValue (p.finite j ω) (b, i) : ℝ) / p.scale j) atTop (𝓝 w) := by
  obtain ⟨a, v, hv, hf⟩ := follow g b (h.mono fun j ⟨D, e, h⟩ => ⟨_, h⟩)
  obtain ⟨l, hl⟩ := rim_limit g hv
  let u : ℕ → ℝ := fun j => match i with
    | 0 => finitePrimarySource (p.finite j ω) a
    | k + 1 => finitePrimaryTarget (p.finite j ω) a k
  obtain ⟨σ, hσ⟩ : ∃ σ, Tendsto u atTop (𝓝 σ) := by
    rcases i with - | k
    · exact ⟨_, g.src a⟩
    · exact ⟨_, g.tgt a k⟩
  have hr : ∀ᶠ j in atTop, u j ∈ Ico (0:ℝ) 1 := Eventually.of_forall fun j => by
    rcases i with - | k
    · exact hu j _
    · exact hu j _
  have key : ∀ᶠ j in atTop, birthMarkValue (p.finite j ω) (b, i) =
      (spot (((finiteCaller (p.finite j ω) a).map fun c => c.disk.filling.1).getD 0) (u j) : ℕ) := by
    filter_upwards [h, hf] with j ⟨D, e, h1⟩ h2
    have h3 : finiteCaller (p.finite j ω) a = some (freshCaller (p.finite j ω).2.1 D e) := h2 ▸ h1
    rw [fresh_value h1 (P656.boundary_nodup D (P505.finiteCaller_injective _ a h3)) i]
    rcases i with - | k <;> simp [u, h3, finitePrimarySource, finitePrimaryTarget, freshCaller]
  have hl' : Tendsto (fun j => ((((finiteCaller (p.finite j ω) a).map fun c => c.disk.filling.1).getD 0 : ℕ) : ℝ) /
      p.scale j) atTop (𝓝 l) := hl
  refine ⟨_, (spot_limit g.scale hl' hσ hr).congr' ?_⟩
  filter_upwards [key] with j hj
  rw [hj, Int.cast_natCast]

end CriticalFK.P1311
