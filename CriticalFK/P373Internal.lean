import CriticalFK.P46Internal
import CriticalFK.P02InternalLocal
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P373: the internal distance of an open set is a Borel function of the metric and both ends.
It is the infimum over finite chains of points of a countable dense set, with steps shorter
than the distance to the complement. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open P02

variable {O : Window}

/-- All points outside `U` have distance at least `ρ` from `p`. -/
def Room (D : Distance O) (U : Set O) (ρ : ℝ≥0∞) (p : O) : Prop := ∀ z ∈ Uᶜ, ρ ≤ D (p, z)

open scoped Classical in
/-- Infimum over chains with `n` inner points from the sequence `q`. -/
def chain (U : Set O) (q : ℕ → O) (ρ : ℝ≥0∞) : ℕ → Distance O → O → O → ℝ≥0∞
  | 0, D, x, y => if Room D U ρ x ∧ D (x, y) < ρ then D (x, y) else ∞
  | n + 1, D, x, y => ⨅ i, if Room D U ρ x ∧ D (x, q i) < ρ then
      D (x, q i) + chain U q ρ n D (q i) y else ∞

def mesh (m : ℕ) : ℝ≥0∞ := ((m : ℝ≥0∞) + 1)⁻¹

theorem mesh_pos (m : ℕ) : 0 < mesh m := ENNReal.inv_pos.2 (by finiteness)

theorem mesh_anti : Antitone mesh := fun m n h =>
  ENNReal.inv_le_inv.2 (add_le_add (by exact_mod_cast h) le_rfl)

theorem mesh_lt {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ m, mesh m < ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  exact ⟨n, (ENNReal.inv_le_inv.2 le_self_add).trans_lt hn⟩

def chains (U : Set O) (q : ℕ → O) (D : Distance O) (x y : O) : ℝ≥0∞ :=
  ⨅ (m : ℕ) (n : ℕ), chain U q (mesh m) n D x y

/-! ### Measurability -/

theorem measurableSet_room {T : Type*} [MeasurableSpace T] (U : Set O) (ρ : ℝ≥0∞)
    {D : T → Distance O} {p : T → O} (hD : Measurable fun z : T × O => D z.1 (p z.1, z.2)) :
    MeasurableSet {t | Room (D t) U ρ (p t)} := by
  obtain ⟨s, hs, hsc, hsd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (Uᶜ : Set O)).exists_countable_dense_subset
  have : {t | Room (D t) U ρ (p t)} = ⋂ z ∈ s, {t | ρ ≤ D t (p t, z)} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h z hz => h z (hs hz), fun h z hz => ?_⟩
    have hcl : IsClosed {z | ρ ≤ D t (p t, z)} :=
      isClosed_le continuous_const ((D t).continuous.comp (by fun_prop))
    exact (closure_minimal h hcl) (hsd hz)
  rw [this]
  exact MeasurableSet.biInter hsc fun z _ =>
    measurableSet_le measurable_const (hD.comp (measurable_id.prodMk measurable_const))

theorem measurable_eval {T : Type*} [MeasurableSpace T] {D : T → Distance O} (hD : Measurable D) :
    Measurable fun z : T × (O × O) => D z.1 z.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (p : O × O) (t : T) => D t p)
    (fun t => (D t).continuous) fun p => (continuous_eval_const p).measurable.comp hD
  exact h.comp measurable_swap

theorem measurable_chain (U : Set O) (q : ℕ → O) (ρ : ℝ≥0∞) (n : ℕ) :
    ∀ {T : Type} [MeasurableSpace T] {D : T → Distance O} {x y : T → O}, Measurable D →
      Measurable x → Measurable y → Measurable fun t => chain U q ρ n (D t) (x t) (y t) := by
  classical
  induction n with
  | zero =>
    intro T _ D x y hD hx hy
    have h1 := (measurable_eval hD).comp (measurable_id.prodMk (hx.prodMk hy))
    refine Measurable.ite (.inter (measurableSet_room U ρ (p := x) ?_)
      (measurableSet_lt h1 measurable_const)) h1 measurable_const
    exact (measurable_eval hD).comp
      (measurable_fst.prodMk ((hx.comp measurable_fst).prodMk measurable_snd))
  | succ n ih =>
    intro T _ D x y hD hx hy
    refine Measurable.iInf fun i => ?_
    have h1 := (measurable_eval hD).comp
      (measurable_id.prodMk (hx.prodMk (measurable_const (a := q i))))
    refine Measurable.ite (.inter (measurableSet_room U ρ (p := x) ?_)
      (measurableSet_lt h1 measurable_const)) (h1.add (ih hD measurable_const hy))
      measurable_const
    exact (measurable_eval hD).comp
      (measurable_fst.prodMk ((hx.comp measurable_fst).prodMk measurable_snd))

theorem measurable_chains (U : Set O) (q : ℕ → O) {T : Type} [MeasurableSpace T]
    {D : T → Distance O} {x y : T → O} (hD : Measurable D) (hx : Measurable x)
    (hy : Measurable y) : Measurable fun t => chains U q (D t) (x t) (y t) :=
  Measurable.iInf fun _ => Measurable.iInf fun n => measurable_chain U q _ n hD hx hy

/-! ### The formula -/

theorem step_le {D : Distance O} (hD : IsLocalLengthMetric D) {U : Set O} {ρ : ℝ≥0∞} {x y : O}
    (hx : Room D U ρ x) (hxy : D (x, y) < ρ) : internalDistance D U x y ≤ D (x, y) := by
  refine le_of_forall_gt fun c hc => ?_
  have h := hD.length x y
  have h1 : internalDistance D univ x y < min c ρ := h ▸ lt_min hc hxy
  simp only [internalDistance, iInf_lt_iff] at h1
  obtain ⟨p, h0, h1, -, hp⟩ := h1
  refine lt_of_le_of_lt ?_ (hp.trans_le (min_le_left _ _))
  refine iInf_le_of_le p (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le (fun t => ?_) le_rfl)))
  by_contra ht
  have h2 := distance_le_curveLength_from_start D hD p t
  rw [h0] at h2
  exact absurd ((hx _ ht).trans h2) (not_le.2 (hp.trans_le (min_le_right _ _)))

theorem le_chain {D : Distance O} (hD : IsLocalLengthMetric D) (U : Set O) (q : ℕ → O)
    (ρ : ℝ≥0∞) (n : ℕ) : ∀ x y, internalDistance D U x y ≤ chain U q ρ n D x y := by
  classical
  induction n with
  | zero =>
    intro x y
    unfold chain
    split_ifs with h
    · exact step_le hD h.1 h.2
    · exact le_top
  | succ n ih =>
    intro x y
    refine le_iInf fun i => ?_
    split_ifs with h
    · exact (P46.internalDistance_triangle D hD U x (q i) y).trans
        (add_le_add (step_le hD h.1 h.2) (ih _ _))
    · exact le_top

theorem room_shift {D : Distance O} (hD : IsLocalLengthMetric D) {U : Set O} {ρ : ℝ≥0∞}
    (hρ : ρ ≠ ∞) {p x : O} (hp : Room D U (ρ + ρ) p) (hx : D (x, p) ≤ ρ) : Room D U ρ x := by
  intro z hz
  have h1 := (hp z hz).trans (hD.metric.2.2.2 p x z)
  rw [hD.metric.2.2.1 p x] at h1
  exact (ENNReal.add_le_add_iff_left hρ).1 (h1.trans (add_le_add hx le_rfl))

/-- A chain with room is followed by the dense points with small loss. -/
theorem chain_le {D : Distance O} (hD : IsLocalLengthMetric D) {U : Set O} {q : ℕ → O}
    (hq : DenseRange q) {ρ σ : ℝ≥0∞} (hρ : ρ ≠ ∞) (hσ0 : 0 < σ) (hσ : σ + σ < ρ) (n : ℕ) :
    ∀ (p : ℕ → O), (∀ i, Room D U (ρ + ρ) (p i)) → (∀ i, D (p i, p (i + 1)) < σ) →
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ x, D (x, p 0) < σ →
        chain U q ρ n D x (p (n + 1)) ≤
          D (x, p 0) + ∑ i ∈ Finset.range (n + 1), D (p i, p (i + 1)) + ε := by
  classical
  have hσρ : σ ≤ ρ := le_self_add.trans hσ.le
  induction n with
  | zero =>
    intro p hp hs ε hε x hx
    have h1 : D (x, p 1) ≤ D (x, p 0) + D (p 0, p 1) := hD.metric.2.2.2 _ _ _
    have h2 : D (x, p 1) < ρ := (h1.trans_lt (ENNReal.add_lt_add hx (hs 0))).trans hσ
    unfold chain
    rw [ite_eq_left ⟨room_shift hD hρ (hp 0) (hx.le.trans hσρ), h2⟩]
    simpa using h1.trans le_self_add
  | succ n ih =>
    intro p hp hs ε hε x hx
    have h1 : D (x, p 1) ≤ D (x, p 0) + D (p 0, p 1) := hD.metric.2.2.2 _ _ _
    have h2 : D (x, p 0) + D (p 0, p 1) < ρ := (ENNReal.add_lt_add hx (hs 0)).trans hσ
    have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by finiteness)
    have hopen : IsOpen {z | D (x, z) < min ρ (D (x, p 0) + D (p 0, p 1) + ε / 3) ∧
        D (z, p 1) < min σ (ε / 3)} :=
      (isOpen_lt (D.continuous.comp (by fun_prop)) continuous_const).inter
        (isOpen_lt (D.continuous.comp (by fun_prop)) continuous_const)
    obtain ⟨i, hi, hi'⟩ := hq.exists_mem_open hopen ⟨p 1,
      lt_min (h1.trans_lt h2) (h1.trans_lt (ENNReal.lt_add_right h2.ne_top hε3.ne')),
      by rw [hD.metric.1]; exact lt_min hσ0 hε3⟩
    unfold chain
    refine iInf_le_of_le i ?_
    rw [ite_eq_left ⟨room_shift hD hρ (hp 0) (hx.le.trans hσρ), hi.trans_le (min_le_left _ _)⟩]
    have h3 := ih (fun i => p (i + 1)) (fun i => hp _) (fun i => hs _) (ε / 3) hε3 (q i)
      (hi'.trans_le (min_le_left _ _))
    have h4 := (hi.trans_le (min_le_right _ _)).le
    have h5 := (hi'.trans_le (min_le_right _ _)).le
    rw [Finset.sum_range_succ' _ (n + 1)]
    calc _ ≤ (D (x, p 0) + D (p 0, p 1) + ε / 3) + (ε / 3 +
          ∑ i ∈ Finset.range (n + 1), D (p (i + 1), p (i + 1 + 1)) + ε / 3) :=
          add_le_add h4 (h3.trans (by gcongr))
      _ = D (x, p 0) + (∑ i ∈ Finset.range (n + 1), D (p (i + 1), p (i + 1 + 1)) +
          D (p 0, p 1)) + (ε / 3 + ε / 3 + ε / 3) := by ring
      _ = _ := by rw [ENNReal.add_thirds]

/-- A curve in the open set has uniform room. -/
theorem uniform_room {D : Distance O} (hD : IsLocalLengthMetric D) {U : Set O} (hU : IsOpen U)
    (p : C(unitInterval, O)) (hp : ∀ t, p t ∈ U) : ∃ m, ∀ t, Room D U (mesh m + mesh m) (p t) := by
  have hloc : ∀ t : unitInterval, ∃ m, ∀ᶠ s in 𝓝 t, Room D U (mesh m + mesh m) (p s) := by
    intro t
    obtain ⟨ε, hε, hball⟩ := (hD.topology U).1 hU _ (hp t)
    obtain ⟨m, hm⟩ := mesh_lt (ENNReal.div_pos hε.ne' (show (3 : ℝ≥0∞) ≠ ∞ by finiteness))
    refine ⟨m, ?_⟩
    have hc : Continuous fun s => D (p t, p s) := D.continuous.comp (by fun_prop)
    have h0 : Tendsto (fun s => D (p t, p s)) (𝓝 t) (𝓝 0) := by
      have := hc.tendsto t; rwa [hD.metric.1] at this
    filter_upwards [h0.eventually_lt_const (mesh_pos m)] with s hs z hz
    have h1 : ε ≤ D (p t, z) := not_lt.1 fun h => hz (hball h)
    have h2 := h1.trans (hD.metric.2.2.2 _ (p s) _)
    by_contra h3
    have h4 : ε < ε / 3 + (ε / 3 + ε / 3) := by
      refine h2.trans_lt (ENNReal.add_lt_add (hs.trans hm) ((not_le.1 h3).trans_le ?_))
      exact add_le_add hm.le hm.le
    rw [← add_assoc, ENNReal.add_thirds] at h4
    exact lt_irrefl _ h4
  choose m hm using hloc
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover _ hm
  refine ⟨T.sup m, fun t z hz => ?_⟩
  have ht : t ∈ ⋃ s ∈ T, {r | Room D U (mesh (m s) + mesh (m s)) (p r)} := by
    have h : t ∈ (⊤ : Set unitInterval) := mem_univ t
    rw [← hT] at h; exact h
  simp only [mem_iUnion] at ht
  obtain ⟨s, hs, ht⟩ := ht
  have := mesh_anti (Finset.le_sup (f := m) hs)
  exact (add_le_add this this).trans (ht z hz)

/-- The internal distance is the countable infimum. -/
theorem internal_eq_chains {D : Distance O} (hD : IsLocalLengthMetric D) {U : Set O}
    (hU : IsOpen U) {q : ℕ → O} (hq : DenseRange q) (x y : O) :
    internalDistance D U x y = chains U q D x y := by
  refine le_antisymm (le_iInf fun m => le_iInf fun n => le_chain hD U q _ n x y) ?_
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_
  obtain ⟨m, hm⟩ := uniform_room hD hU p hp
  have hρ : mesh m ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
  have hσ0 : 0 < mesh m / 3 := ENNReal.div_pos (mesh_pos m).ne' (by finiteness)
  have hσ : mesh m / 3 + mesh m / 3 < mesh m := by
    conv_rhs => rw [← ENNReal.add_thirds (mesh m)]
    exact ENNReal.lt_add_right (by finiteness) hσ0.ne'
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s : unitInterval => {r | D (p s, p r) < mesh m / 3 / 2})
    (fun s => isOpen_lt (D.continuous.comp (by fun_prop)) continuous_const)
    (fun s _ => mem_iUnion.2 ⟨s, by
      change D (p s, p s) < _
      rw [hD.metric.1]; exact ENNReal.half_pos hσ0.ne'⟩)
  have hs : ∀ i, D (p (t i), p (t (i + 1))) < mesh m / 3 := by
    intro i
    obtain ⟨s, hs⟩ := ht i
    have a1 : D (p s, p (t i)) < _ := hs ⟨le_rfl, htm (Nat.le_succ i)⟩
    have a2 : D (p s, p (t (i + 1))) < _ := hs ⟨htm (Nat.le_succ i), le_rfl⟩
    rw [hD.metric.2.2.1] at a1
    have := (hD.metric.2.2.2 (p (t i)) (p s) (p (t (i + 1)))).trans_lt (ENNReal.add_lt_add a1 a2)
    rwa [ENNReal.add_halves] at this
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h := chain_le hD hq hρ hσ0 hσ n (fun i => p (t i)) (fun i => hm _) hs ε
    (by exact_mod_cast hε) (p (t 0)) (by rw [hD.metric.1]; exact hσ0)
  refine (iInf_le_of_le m (iInf_le_of_le n ?_)).trans (h.trans (add_le_add ?_ le_rfl))
  · rw [ht0, h0, hn (n + 1) (Nat.le_succ n), h1]
  · rw [hD.metric.1, zero_add]
    exact le_iSup_of_le (n + 1) (le_iSup_of_le t (le_iSup_of_le htm (le_iSup_of_le ht0
      (le_iSup_of_le (hn _ (Nat.le_succ n)) le_rfl))))

end CriticalFK.P373
