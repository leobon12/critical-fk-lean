import CriticalFK.P210Path

/-! P210 (Lemma 6.5): the cells in the half-plane of the root, and the crosscuts on the curves of
the nodes, which are dense off the cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {z : Cvs} {c : Curve} {p : Pocket}

theorem not_live {τ : Ty} (h : ¬ τ.live) : ∃ σ, τ = .cell σ := by
  cases τ with
  | root => exact absurd trivial h
  | side s => exact absurd trivial h
  | cell σ => exact ⟨σ, rfl⟩

theorem cell_lift {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : ¬ (ty n i).live) : ∀ {m : ℕ}, n ≤ m →
    ∃ j : Idx m, ok z m j ∧ ty m j = ty n i ∧ cht z m j = cht z n i := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨i, hi, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨j, h1, h2, h3⟩ := ih
    obtain ⟨h4, h5, h6⟩ := cell_child (z := z) (i := j) ⟨h1, by rw [h2]; exact hl⟩
    exact ⟨_, h4, h6.trans h2, h5.trans h3⟩

theorem mem_cls {w : ℂ} (hw : w ∈ cls z) : ∃ n i σ, ok z n i ∧ ty n i = .cell σ ∧ w ∈ pc z n i := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 hw
  obtain ⟨i, ⟨hi, hl⟩, h⟩ := mem_iUnion₂.1 hn
  obtain ⟨σ, hσ⟩ := not_live hl
  exact ⟨n, i, σ, hi, hσ, h⟩

/-- A cell is closed in the union of the cells. -/
theorem cell_closed (h : Nice z) {n : ℕ} {i : Idx n} {σ : Side} (hi : ok z n i) (ht : ty n i = .cell σ) :
    closure (cht z n i '' half) ∩ pt '' cls z ⊆ cht z n i '' half := by
  rintro _ ⟨hw, w, hwc, rfl⟩
  obtain ⟨m, j, τ, hj, htj, hwj⟩ := mem_cls hwc
  obtain ⟨i', hi', -, ei⟩ := cell_lift hi (by rw [ht]; exact id) (le_max_left n m)
  obtain ⟨j', hj', -, ej⟩ := cell_lift hj (by rw [htj]; exact id) (le_max_right n m)
  have h1 : pt w ∈ cht z _ j' '' half := by rw [ej, ← (h.cht hj).pt_reg]; exact ⟨w, hwj, rfl⟩
  have hO : IsOpen (cht z _ j' '' half) := by
    rw [← (h.cht hj').pt_reg]; exact OnePoint.isOpenMap_coe _ (h.cht hj').isOpen_reg
  rw [← ei] at hw ⊢
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hw _ hO h1
  have e : i' = j' := by
    by_contra hne
    rw [← (h.cht hj').pt_reg] at hv1
    rw [← (h.cht hi').pt_reg] at hv2
    obtain ⟨a, ha, rfl⟩ := hv1
    obtain ⟨b, hb, e⟩ := hv2
    rw [OnePoint.coe_injective e] at hb
    exact disjoint_left.1 (pc_disjoint (h.thin.1 _) hi' hj' hne) hb ha
  rw [e]; exact h1

/-- The closure of a cell touches the boundary. -/
theorem cell_rim (h : Nice z) {n : ℕ} {i : Idx n} {σ : Side} (hi : ok z n i) (ht : ty n i = .cell σ) :
    cht z n i (pt 0) ∈ closure (cht z n i '' half) ∧ cht z n i (pt 0) ∉ half := by
  refine ⟨?_, ?_⟩
  · rw [← (h.cht hi).image_cl]; exact mem_image_of_mem _ N17_2Chart.pt_zero_mem
  · have h1 := rim_all h n i hi
    rw [ht] at h1; exact h1

/-- The curve of a node, in the half-plane of the root. -/
def ncv (z : Cvs) (n : ℕ) (i : Idx n) (t : ℝ) : Sph := cht z n i ((z n i).run t)

section node
variable (h : Nice z) {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live)
include h hi hl

theorem run_cl (t : ℝ) : (z n i).run t ∈ closure half := by
  obtain ⟨u, hu, e⟩ := N9_8.run_mem_trace (z n i) t
  rw [← e]; exact (h.fit hl).1.2.2.2 ⟨u, hu, rfl⟩

theorem ncv_cont : Continuous (ncv z n i) :=
  (h.cht hi).cont.comp_continuous (N17_2Window.continuous_run _) (run_cl h hi hl)

theorem ncv_inj : InjOn (ncv z n i) (Icc 0 1) := fun _ ha _ hb e =>
  (h.fit hl).1.1 ha hb ((h.cht hi).inj (run_cl h hi hl _) (run_cl h hi hl _) e)

theorem ncv_cl (t : ℝ) : ncv z n i t ∈ closure half := (h.cht hi).maps_cl (run_cl h hi hl t)

theorem ncv_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ncv z n i t ∈ half ↔ (z n i).run t ∈ half :=
  ⟨fun h1 => by_contra fun h2 => curve_rim h hi hl ht h2 h1, fun h1 => (h.cht hi).maps h1⟩

theorem ncv_ends : ncv z n i 0 ∉ half ∧ ncv z n i 1 ∉ half := by
  have hc := (h.fit hl).1
  constructor
  · rw [ncv_half h hi hl ⟨le_rfl, zero_le_one⟩, show (z n i).run 0 = pt 0 from hc.2.1]; exact zero_off
  · rw [ncv_half h hi hl ⟨zero_le_one, le_rfl⟩, show (z n i).run 1 = pole from hc.2.2.1]; exact pole_off

theorem ncv_off {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ncv z n i t ∉ pt '' cls z := fun hk => by
  have h1 : ncv z n i t ∈ half := image_mono (cls_sub h.thin.1) hk
  exact disjoint_left.1 (curve_off h hi hl) ⟨_, ⟨(ncv_half h hi hl ht).1 h1, t, ht, rfl⟩, rfl⟩ hk

end node

/-- **The crosscuts on the curves of the nodes are dense off the cells.** -/
theorem dense_arcs (h : Nice z) {w : Sph} (hw : w ∈ half) (hwc : w ∉ pt '' cls z) {N : Set Sph} (hN : IsOpen N) (hwN : w ∈ N) :
    ∃ n i, ok z n i ∧ (ty n i).live ∧ ∃ a b, Exc half (ncv z n i) a b ∧ ∃ t ∈ Ioo a b, ncv z n i t ∈ N := by
  obtain ⟨w, hwH, rfl⟩ := hw
  have hO : IsOpen (pt ⁻¹' N ∩ H) := (hN.preimage OnePoint.continuous_coe).inter hWin.isOpen
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO w ⟨hwN, hwH⟩
  by_contra hcon
  have hmiss : ∀ n i, ok z n i → Disjoint (Metric.ball w r) (arc z n i) := by
    intro n i hi
    refine disjoint_left.2 ?_
    rintro _ hvb ⟨u, ⟨huH, hut⟩, rfl⟩
    split_ifs at hut with hl
    · obtain ⟨t, ht, e⟩ := hut
      have h1 := ((h.cht hi).at_pt huH).1
      have h2 : ncv z n i t = pt (localCoord (cht z n i) u) := by rw [h1]; exact congrArg _ e
      have h3 : ncv z n i t ∈ half := by rw [h2]; exact ⟨_, (hb hvb).2, rfl⟩
      obtain ⟨a, b, hab, htab⟩ := exists_exc half_open (ncv_cont h hi hl) (ncv_ends h hi hl).1 (ncv_ends h hi hl).2 ht h3
      exact hcon ⟨n, i, hi, hl, a, b, hab, t, htab, by rw [h2]; exact (hb hvb).1⟩
    · exact hut
  have hout : ∀ n, Metric.ball w r ⊆ out z n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      exact mem_iUnion₂.2 ⟨(), trivial, by show v ∈ reg id; exact ⟨v, (hb hv).2, rfl⟩⟩
    | succ n ih =>
      rw [out_succ (h.thin.1 (n + 1))]
      intro v hv
      refine ⟨ih hv, fun h1 => ?_⟩
      obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (hmiss n i hi) hv h2
  have hae := ae_cls h.thin
  obtain ⟨v, hvb, hvc⟩ : ∃ v ∈ Metric.ball w r, v ∈ cls z := by
    by_contra h1
    push Not at h1
    have h2 : volume (Metric.ball w r) = 0 := measure_mono_null (fun v hv => (fun h3 => h1 v hv (h3 (hb hv).2) : ¬ (v ∈ H → v ∈ cls z))) (ae_iff.1 hae)
    exact (Metric.measure_ball_pos volume w hr).ne' h2
  obtain ⟨n, hn⟩ := mem_iUnion.1 hvc
  have h3 : Metric.ball w r ⊆ ded z n :=
    (Metric.isConnected_ball hr).isPreconnected.subset_left_of_subset_union (isOpen_ded (h.thin.1 n)) (isOpen_alv (h.thin.1 n)) (ded_alv (h.thin.1 n))
      (by rw [← out_split]; exact hout n) ⟨v, hvb, hn⟩
  exact hwc ⟨w, mem_iUnion.2 ⟨n, h3 (Metric.mem_ball_self hr)⟩, rfl⟩

end CriticalFK.P210
