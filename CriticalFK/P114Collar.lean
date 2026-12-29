import CriticalFK.P114Rel
import CriticalFK.P114Arc
import CriticalFK.P112Basic

/-! P114: a conformal map `φ` of the disk into itself, continuous on the closed disk, whose image
contains a collar `O` of an arc. On the part of the circle over `O` it is injective, open and keeps
the orientation. Deterministic. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P114
open S04
open MoT.Anc

/-- `φ` is the chart of the later disk in the earlier one, `O` a collar in its image, `a`, `b` the
targets. -/
structure Rel (φ : ℂ → ℂ) (O : Set ℂ) (a b : ℂ) : Prop where
  conf : Conf φ dWin dWin
  cont : ContinuousOn φ (Metric.closedBall 0 1)
  opn : IsOpen O
  sub : O ∩ Metric.ball 0 1 ⊆ φ '' Metric.ball 0 1
  na : ‖a‖ = 1
  nb : ‖b‖ = 1
  tgt : φ b = a
  mem : a ∈ O

variable {φ : ℂ → ℂ} {O : Set ℂ} {a b : ℂ}

theorem Rel.maps (h : Rel φ O a b) : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := by
  have := h.conf.maps; rwa [ball_disk] at this

theorem Rel.cht (h : Rel φ O a b) : P112.Cht (φ '' Metric.ball 0 1) φ where
  cont := h.cont
  diff := by have := h.conf.diff; rwa [ball_disk] at this
  bij := (by have := h.conf.inj; rw [ball_disk] at this; exact this.bijOn_image)
  img := by
    rw [← closure_ball (0 : ℂ) one_ne_zero, image_closure_of_isCompact
      (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact isCompact_closedBall _ _)
      (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact h.cont)]

theorem Rel.le (h : Rel φ O a b) {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖φ x‖ ≤ 1 := by
  have h1 : φ x ∈ closure (φ '' Metric.ball 0 1) := h.cht.img ▸ mem_image_of_mem φ (mem_closedBall_zero_iff.2 hx)
  have h2 := closure_mono h.maps.image_subset h1
  rw [closure_ball (0 : ℂ) one_ne_zero] at h2
  exact mem_closedBall_zero_iff.1 h2

/-- Boundary points over the collar go to the circle. -/
theorem Rel.circ (h : Rel φ O a b) (x : ℂ) (hx : ‖x‖ = 1) (hO : φ x ∈ O) : ‖φ x‖ = 1 := by
  refine le_antisymm (h.le hx.le) (not_lt.1 fun h1 => ?_)
  exact h.cht.off hx (h.sub ⟨hO, mem_ball_zero_iff.2 h1⟩)

/-- The map with both circles turned. -/
def rot (φ : ℂ → ℂ) (u v z : ℂ) : ℂ := u⁻¹ * φ (v * z)

theorem conf_rot (h : Conf φ dWin dWin) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : Conf (rot φ u v) dWin dWin := by
  have hm : MapsTo (fun z => v * z) (points dWin) (points dWin) := fun z hz => by
    rw [P88.mem_disk] at hz ⊢; rwa [norm_mul, hv, one_mul]
  have hu0 := inv_ne_zero (t_ne hu)
  refine ⟨(h.diff.comp (by fun_prop) hm).const_mul _, fun x hx y hy hxy => ?_, fun z hz => ?_⟩
  · exact mul_left_cancel₀ (t_ne hv) (h.inj (hm hx) (hm hy) (mul_left_cancel₀ hu0 hxy))
  · have := h.maps (hm hz)
    rw [P88.mem_disk] at this ⊢
    unfold rot; rwa [norm_mul, norm_inv, hu, inv_one, one_mul]

theorem cont_rot (h : ContinuousOn φ (Metric.closedBall 0 1)) (u : ℂ) {v : ℂ} (hv : ‖v‖ = 1) :
    ContinuousOn (rot φ u v) (Metric.closedBall 0 1) := by
  refine (h.comp (f := fun z => v * z) (by fun_prop) fun z hz => ?_).const_smul u⁻¹
  rw [mem_closedBall_zero_iff] at hz ⊢; rwa [norm_mul, hv, one_mul]

/-- The boundary values in the coordinates seen from `u` and `v`. -/
def bdv (φ : ℂ → ℂ) (u v : ℂ) (x : ℝ) : ℝ := (lift (rot φ u v) x).re

theorem Rel.chart (h : Rel φ O a b) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    IsOpen {x : ℝ | φ (pp v x) ∈ O \ {u}} ∧
    EdgeChart (lift (rot φ u v)) hWin hWin {x : ℝ | φ (pp v x) ∈ O \ {u}} univ (bdv φ u v) := by
  have hu0 := t_ne hu
  let O' : Set ℂ := (fun z => u * z) ⁻¹' O
  have hO' : IsOpen O' := h.opn.preimage (by fun_prop)
  have e : {x : ℝ | φ (pp v x) ∈ O \ {u}} = edge (rot φ u v) O' := by
    ext x
    show (φ (v * S04.cayley x) ∈ O ∧ φ (v * S04.cayley x) ∉ ({u} : Set ℂ)) ↔
      (u * (u⁻¹ * φ (v * S04.cayley x)) ∈ O ∧ u⁻¹ * φ (v * S04.cayley x) ∉ ({1} : Set ℂ))
    rw [mul_inv_cancel_left₀ hu0, mem_singleton_iff, mem_singleton_iff, inv_mul_eq_one₀ hu0, eq_comm]
  have hI := edge_open (cont_rot h.cont u hv) hO'
  rw [e]
  refine ⟨hI, edge_chart (conf_rot h.conf hu hv) (cont_rot h.cont u hv) (O := O') (fun x hx hxO => ?_) hI Subset.rfl⟩
  have h1 : φ (v * x) ∈ O := by
    have : u * (u⁻¹ * φ (v * x)) ∈ O := hxO
    rwa [mul_inv_cancel_left₀ hu0] at this
  unfold rot
  rw [norm_mul, norm_inv, hu, inv_one, one_mul]
  exact h.circ _ (by rw [norm_mul, hv, hx, one_mul]) h1

theorem bdv_eq (h : Rel φ O a b) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {x : ℝ} (hx : φ (pp v x) ∈ O \ {u}) :
    pp u (bdv φ u v x) = φ (pp v x) := by
  have hu0 := t_ne hu
  have h1 : ‖u⁻¹ * φ (pp v x)‖ = 1 := by
    rw [norm_mul, norm_inv, hu, inv_one, one_mul]; exact h.circ _ (pp_norm hv x) hx.1
  have h2 : u⁻¹ * φ (pp v x) ≠ 1 := fun k => hx.2 (by
    rw [inv_mul_eq_one₀ hu0] at k; exact k.symm)
  show u * S04.cayley (((uncayley (u⁻¹ * φ (pp v x))).re : ℝ) : ℂ) = _
  rw [uncayley_circle h1 h2, P88.cayley_uncayley h2, mul_inv_cancel_left₀ hu0]

theorem exists_off (x y : ℂ) : ∃ v : ℂ, ‖v‖ = 1 ∧ v ≠ x ∧ v ≠ y := by
  by_contra hno
  push Not at hno
  have h1 : ∀ v : ℂ, ‖v‖ = 1 → v = x ∨ v = y := fun v hv => by
    by_cases k : v = x
    · exact Or.inl k
    · exact Or.inr (hno v hv k)
  have a1 := h1 1 (by simp)
  have a2 := h1 (-1) (by simp)
  have a3 := h1 Complex.I (by simp)
  have n1 : (1 : ℂ) ≠ -1 := by norm_num
  have n2 : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  have n3 : (-1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3
  all_goals first
    | exact n1 (a1.trans a2.symm)
    | exact n2 (a1.trans a3.symm)
    | exact n3 (a2.trans a3.symm)

/-- Over the collar the boundary values are injective. -/
theorem Rel.inj (h : Rel φ O a b) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hO : φ x ∈ O) (e : φ x = φ y) : x = y := by
  obtain ⟨v, hv, v1, v2⟩ := exists_off x y
  obtain ⟨u, hu, u1, -⟩ := exists_off (φ x) (φ x)
  obtain ⟨x', rfl⟩ := pp_surj hv hx v1.symm
  obtain ⟨y', rfl⟩ := pp_surj hv hy v2.symm
  have k1 : φ (pp v x') ∈ O \ {u} := ⟨hO, fun k => u1 k.symm⟩
  have k2 : φ (pp v y') ∈ O \ {u} := e ▸ k1
  have := S03A4.edge_inj (S34J1.flat isOpen_univ) (h.chart hu hv).2 k1 k2 (pp_inj hu (by
    show pp u (bdv φ u v x') = pp u (bdv φ u v y')
    rw [bdv_eq h hu hv k1, bdv_eq h hu hv k2, e]))
  rw [this]

/-- Every point of the closed disk near a boundary value over the collar comes from near by. -/
theorem Rel.near (h : Rel φ O a b) {x : ℂ} (hx : ‖x‖ = 1) (hO : φ x ∈ O) {N : Set ℂ} (hN : N ∈ 𝓝 x) :
    ∃ M ∈ 𝓝 (φ x), ∀ w, ‖w‖ ≤ 1 → φ w ∈ M → w ∈ N := by
  obtain ⟨N', hN', hNo, hxN⟩ := mem_nhds_iff.1 hN
  have hK : IsCompact (φ '' (Metric.closedBall 0 1 \ N')) :=
    ((isCompact_closedBall (0 : ℂ) 1).diff hNo).image_of_continuousOn (h.cont.mono sdiff_subset)
  refine ⟨(φ '' (Metric.closedBall 0 1 \ N'))ᶜ, hK.isClosed.isOpen_compl.mem_nhds ?_, fun w hw hwM => ?_⟩
  · rintro ⟨w, ⟨hw, hwN⟩, e⟩
    have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    rcases hw'.lt_or_eq with h1 | h1
    · have h2 := mem_ball_zero_iff.1 (h.maps (mem_ball_zero_iff.2 h1))
      rw [e, h.circ x hx hO] at h2; exact lt_irrefl _ h2
    · exact hwN (h.inj h1 hx (e ▸ hO) e ▸ hxN)
  · by_contra hwN
    exact hwM ⟨w, ⟨mem_closedBall_zero_iff.2 hw, fun k => hwN (hN' k)⟩, rfl⟩

/-- Every point of the circle in the collar is a boundary value. -/
theorem Rel.surj (h : Rel φ O a b) {p : ℂ} (hp : ‖p‖ = 1) (hO : p ∈ O) : ∃ x, ‖x‖ = 1 ∧ φ x = p := by
  have h1 : p ∈ closure (φ '' Metric.ball 0 1) := by
    refine closure_mono h.sub ?_
    have : p ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.2 hp.le
    exact h.opn.inter_closure ⟨hO, this⟩
  refine h.cht.lift h1 fun ⟨z, hz, e⟩ => ?_
  have := mem_ball_zero_iff.1 (h.maps hz)
  rw [e, hp] at this; exact lt_irrefl _ this

/-- **The approach from inside is the same.** -/
theorem Rel.access (h : Rel φ O a b) {x : ℂ} (hx : ‖x‖ = 1) (hO : φ x ∈ O) :
    Filter.map φ (𝓝[Metric.ball 0 1] x) = 𝓝[Metric.ball 0 1] (φ x) := by
  refine le_antisymm ?_ fun S hS => ?_
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (h.cont x (mem_closedBall_zero_iff.2 hx.le)).tendsto.mono_left
        (nhdsWithin_mono _ Metric.ball_subset_closedBall)
    · filter_upwards [self_mem_nhdsWithin] with w hw using h.maps hw
  · obtain ⟨N, hN, hNS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hS)
    obtain ⟨M, hM, hMN⟩ := h.near hx hO hN
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨M ∩ O, inter_mem hM (h.opn.mem_nhds hO), ?_⟩
    rintro w ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨z, hz, rfl⟩ := h.sub ⟨h2, h3⟩
    exact hNS ⟨hMN z (mem_ball_zero_iff.1 hz).le h1, hz⟩

/-! ### The inverse of the boundary values -/

open Classical in
/-- The coordinate in the later disk of the point `y` of the earlier one. -/
def inv (φ : ℂ → ℂ) (a b : ℂ) (y : ℝ) : ℝ := if h : ∃ x : ℝ, φ (pp b x) = pp a y then h.choose else 0

theorem Rel.inv_spec (h : Rel φ O a b) {y : ℝ} (hy : pp a y ∈ O) : φ (pp b (inv φ a b y)) = pp a y := by
  obtain ⟨x, hx, e⟩ := h.surj (pp_norm h.na y) hy
  have hne : x ≠ b := fun k => pp_ne h.na y (by rw [← e, k, h.tgt])
  obtain ⟨x', rfl⟩ := pp_surj h.nb hx hne
  have hex : ∃ x : ℝ, φ (pp b x) = pp a y := ⟨x', e⟩
  unfold inv
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem Rel.inv_unique (h : Rel φ O a b) {y : ℝ} (hy : pp a y ∈ O) {x : ℝ} (e : φ (pp b x) = pp a y) :
    inv φ a b y = x :=
  pp_inj h.nb (h.inj (pp_norm h.nb _) (pp_norm h.nb _) (by rw [h.inv_spec hy]; exact hy) (by rw [h.inv_spec hy, e]))

theorem Rel.inv_cont (h : Rel φ O a b) {J : Set ℝ} (hJ : ∀ y ∈ J, pp a y ∈ O) : ContinuousOn (inv φ a b) J := by
  intro y hy
  have h1 : Tendsto (fun y' => pp b (inv φ a b y')) (𝓝[J] y) (𝓝 (pp b (inv φ a b y))) := by
    rw [tendsto_iff_forall_eventually_mem]
    intro N hN
    obtain ⟨M, hM, hMN⟩ := h.near (pp_norm h.nb _) (by rw [h.inv_spec (hJ y hy)]; exact hJ y hy) hN
    rw [h.inv_spec (hJ y hy)] at hM
    filter_upwards [nhdsWithin_le_nhds ((pp_cont a).continuousAt hM), self_mem_nhdsWithin] with y' h2 h3
    exact hMN _ (pp_norm h.nb _).le (by rw [h.inv_spec (hJ y' h3)]; exact h2)
  have e : ∀ x : ℝ, (uncayley (b⁻¹ * pp b x)).re = x := fun x => by
    unfold pp
    rw [inv_mul_cancel_left₀ (t_ne h.nb), P88.uncayley_cayley (by simp), Complex.ofReal_re]
  have h2 : ContinuousAt (fun w => (uncayley (b⁻¹ * w)).re) (pp b (inv φ a b y)) := by
    refine Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := uncayley) (cont_uncayley ?_) (by fun_prop))
    intro k
    rw [inv_mul_eq_one₀ (t_ne h.nb)] at k
    exact pp_ne h.nb _ k.symm
  have h3 := h2.tendsto.comp h1
  simp only [e] at h3
  exact h3.congr fun y' => e _

/-- The inverse increases. -/
theorem Rel.inv_mono (h : Rel φ O a b) {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hJ : ∀ y ∈ J, pp a y ∈ O) :
    StrictMonoOn (inv φ a b) J := by
  have hm : ∀ y ∈ J, φ (pp b (inv φ a b y)) ∈ O \ {a} := fun y hy => by
    rw [h.inv_spec (hJ y hy)]; exact ⟨hJ y hy, pp_ne h.na y⟩
  refine mono_inverse (g := bdv φ a b) hJo hJc (h.inv_cont hJ) (fun y hy => ?_) fun y hy => ?_
  · have := S03A4.edge_strict (S34J1.flat isOpen_univ) (h.chart h.na h.nb).2 (hm y hy)
    exact ⟨_, this.2, this.1⟩
  · exact pp_inj h.na (by rw [bdv_eq h h.na h.nb (hm y hy), h.inv_spec (hJ y hy)])

/-- Towards the target the inverse leaves every compact set. -/
theorem Rel.inv_away (h : Rel φ O a b) (L U : ℝ) : ∃ M ∈ 𝓝 a, ∀ y, pp a y ∈ O → pp a y ∈ M → inv φ a b y ∉ Icc L U := by
  have hN : (pp b '' Icc L U)ᶜ ∈ 𝓝 b := by
    refine ((isCompact_Icc.image (pp_cont b)).isClosed.isOpen_compl).mem_nhds ?_
    rintro ⟨x, -, e⟩; exact pp_ne h.nb x e
  obtain ⟨M, hM, hMN⟩ := h.near h.nb (by rw [h.tgt]; exact h.mem) hN
  rw [h.tgt] at hM
  refine ⟨M, hM, fun y hy hyM hI => ?_⟩
  exact hMN (pp b (inv φ a b y)) (pp_norm h.nb _).le (by rw [h.inv_spec hy]; exact hyM) ⟨_, hI, rfl⟩

end CriticalFK.P114
