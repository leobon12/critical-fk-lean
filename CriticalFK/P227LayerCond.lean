import CriticalFK.P227ChartLayer
import CriticalFK.P223Random
import CriticalFK.P227LogTest

/-! P227: "a layer of the disk is a layer of the domain, read in the chart" as a measurable condition. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P223

/-- The closed set of the disk is contained in the one of the plane, on small balls. -/
def To (q : QuantumChart) (A B : Layer) : Prop := ∀ i j l m : ℕ, ball (rationalPoint i) (rad j) ⊆ IGBlueprint.D →
  (∀ k, rationalPoint k ∈ ball (rationalPoint i) (rad j) → q.embed (rationalPoint k) ∈ pt '' closedBall (rationalPoint l) (rad m)) →
  (A.trace ∩ ball (rationalPoint i) (rad j)).Nonempty → (closedBall (rationalPoint l) (rad m) ∩ B.trace).Nonempty

/-- And conversely. -/
def From (q : QuantumChart) (A B : Layer) : Prop := ∀ i j l m : ℕ, closedBall (rationalPoint i) (rad j) ⊆ IGBlueprint.D →
  (∀ k, rationalPoint k ∈ ball (rationalPoint l) (rad m) →
    inv' (q, pt (rationalPoint k)) ∈ closedBall (rationalPoint i) (rad j) ∧
      q.embed (inv' (q, pt (rationalPoint k))) = pt (rationalPoint k)) →
  (B.trace ∩ ball (rationalPoint l) (rad m)).Nonempty → (closedBall (rationalPoint i) (rad j) ∩ A.trace).Nonempty

def LayerIn (q : QuantumChart) (A B : Layer) : Prop :=
  ∀ z ∈ points (offPole q), (z ∈ A.trace ↔ q.coord z ∈ B.trace)

theorem rad_small {ε : ℝ} (h : 0 < ε) : ∃ j, rad j < ε :=
  exists_pow_lt_of_lt_one h (by norm_num)

/-- Small balls with a rational centre. -/
theorem small_ball {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    ∃ i j, z ∈ ball (rationalPoint i) (rad j) ∧ closedBall (rationalPoint i) (rad j) ⊆ O := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨j, hj⟩ := rad_small (half_pos hε)
  obtain ⟨i, hi⟩ := P201.rat_dense (z := z) (rad_pos j)
  refine ⟨i, j, by rw [mem_ball, dist_comm]; exact hi, fun y hy => h ?_⟩
  have h1 := mem_closedBall.1 hy
  have h2 := dist_triangle y (rationalPoint i) z
  exact mem_ball.2 (by linarith)

/-- Rational points of a ball are dense in it. -/
theorem ball_dense {c : ℂ} {r : ℝ} {C : Set ℂ} (hC : IsClosed C) (h : ∀ k, rationalPoint k ∈ ball c r → rationalPoint k ∈ C) :
    ball c r ⊆ C := fun z hz => by
  by_contra hn
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter hC.isOpen_compl) z ⟨hz, hn⟩
  obtain ⟨k, hk⟩ := P201.rat_dense (z := z) hε
  have := he hk
  exact this.2 (h k this.1)

theorem coord_val {q : QuantumChart} {z : ℂ} (hz : z ∈ points (offPole q)) : pt (q.coord z) = q.embed z := by
  rw [points_offPole, poles_closed] at hz
  exact Lib.N17_2Chart.pt_value hz.2

theorem inv_fits {q : QuantumChart} {D : Window} (h : Fits q D) {p : Sph} (hp : p ∈ q.embed '' cB) :
    inv' (q, p) ∈ cB ∧ q.embed (inv' (q, p)) = p := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [inv'_embed h.2 hz]; exact ⟨hz, rfl⟩

theorem to_from {q : QuantumChart} {A B : Layer} (hl : LayerIn q A B) : To q A B ∧ From q A B := by
  constructor
  · rintro i j l m hD hk ⟨z, hzA, hz⟩
    have h1 : z ∈ q.embed ⁻¹' (pt '' closedBall (rationalPoint l) (rad m)) :=
      ball_dense (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.preimage q.continuous_embed) hk hz
    obtain ⟨w, hw, e⟩ := h1
    have hzo : z ∈ points (offPole q) := by
      rw [points_offPole, poles_closed]
      exact ⟨hD hz, fun h0 => OnePoint.coe_ne_infty w (e.trans h0)⟩
    have e2 : q.coord z = w := OnePoint.coe_injective ((coord_val hzo).trans e.symm)
    exact ⟨w, hw, e2 ▸ (hl z hzo).1 hzA⟩
  · rintro i j l m hD hk ⟨w, hwB, hw⟩
    have h1 : w ∈ pt ⁻¹' (q.embed '' closedBall (rationalPoint i) (rad j)) := by
      refine ball_dense (((isCompact_closedBall _ _).image q.continuous_embed).isClosed.preimage OnePoint.continuous_coe) (fun k hk' => ?_) hw
      exact ⟨_, (hk k hk').1, (hk k hk').2⟩
    obtain ⟨z, hz, e⟩ := h1
    have hzo : z ∈ points (offPole q) := by
      rw [points_offPole, poles_closed]
      exact ⟨hD hz, fun h0 => OnePoint.coe_ne_infty w (e.symm.trans h0)⟩
    have e2 : q.coord z = w := OnePoint.coe_injective ((coord_val hzo).trans e)
    exact ⟨z, hz, (hl z hzo).2 (e2 ▸ hwB)⟩

theorem layerIn_of {q : QuantumChart} {D : Window} (h : Fits q D) {A B : Layer} (h1 : To q A B) (h2 : From q A B) : LayerIn q A B := by
  intro z hz
  have hzD : z ∈ IGBlueprint.D := by rw [points_offPole] at hz; exact hz.1
  have hv := coord_val hz
  constructor
  · intro hA
    by_contra hn
    obtain ⟨l, m, a1, a2⟩ := small_ball B.closed.isClosed.isOpen_compl hn
    have hO : IsOpen (IGBlueprint.D ∩ q.embed ⁻¹' (pt '' ball (rationalPoint l) (rad m))) :=
      Metric.isOpen_ball.inter ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).preimage q.continuous_embed)
    obtain ⟨i, j, b1, b2⟩ := small_ball hO (z := z) ⟨hzD, ⟨_, a1, hv⟩⟩
    obtain ⟨w, w1, w2⟩ := h1 i j l m (fun y hy => (b2 (ball_subset_closedBall hy)).1)
      (fun k hk => image_mono ball_subset_closedBall (b2 (ball_subset_closedBall hk)).2) ⟨z, hA, b1⟩
    exact a2 w1 w2
  · intro hB
    by_contra hn
    have hO : IsOpen (IGBlueprint.D ∩ (A.trace)ᶜ) := Metric.isOpen_ball.inter A.closed.isClosed.isOpen_compl
    obtain ⟨i, j, a1, a2⟩ := small_ball hO (z := z) ⟨hzD, hn⟩
    have hwD : q.coord z ∈ points D := (P231.coord_into h).maps hz
    have hc : ContinuousOn (fun w : ℂ => q.inverse (pt w)) (points D) :=
      h.inverse_cont.comp OnePoint.continuous_coe.continuousOn fun w hw => image_mono subset_closure (h.mem_iff.2 hw)
    have hO2 := hc.isOpen_inter_preimage D.isOpen (t := ball (rationalPoint i) (rad j)) isOpen_ball
    have hzc : z ∈ cB := subset_closure hzD
    obtain ⟨l, m, b1, b2⟩ := small_ball hO2 (z := q.coord z) ⟨hwD, by
      show q.inverse (pt (q.coord z)) ∈ ball (rationalPoint i) (rad j)
      rw [hv, q.inverse_embed h.2 hzc]; exact a1⟩
    obtain ⟨u, u1, u2⟩ := h2 i j l m (fun y hy => (a2 hy).1) (fun k hk => by
      have h3 := b2 (ball_subset_closedBall hk)
      obtain ⟨y, hy, e⟩ := image_mono subset_closure (h.mem_iff.2 h3.1)
      have h4 : q.inverse (pt (rationalPoint k)) ∈ ball (rationalPoint i) (rad j) := h3.2
      rw [← e, q.inverse_embed h.2 hy] at h4
      rw [← e, inv'_embed h.2 hy]
      exact ⟨ball_subset_closedBall h4, rfl⟩) ⟨_, hB, b1⟩
    exact (a2 u1).2 u2

variable {Ω : Type} [MeasurableSpace Ω]

theorem meas_to {q : Ω → QuantumChart} (hq : Measurable q) {A B : Ω → Layer} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {ω | To (q ω) (A ω) (B ω)} := by
  simp only [To, ofPred_forall]
  refine .iInter fun i => .iInter fun j => .iInter fun l => .iInter fun m => .iInter fun _ =>
    P212.meas_imp ?_ (P212.meas_imp (hA (P202.measurable_layer_hit isOpen_ball)) (hB (P202.measurable_layer_hit_closedBall _ _)))
  simp only [ofPred_forall]
  exact .iInter fun k => .iInter fun _ => (measurable_embed'.comp (hq.prodMk measurable_const))
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.measurableSet

theorem meas_from {q : Ω → QuantumChart} (hq : Measurable q) {A B : Ω → Layer} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {ω | From (q ω) (A ω) (B ω)} := by
  simp only [From, ofPred_forall]
  refine .iInter fun i => .iInter fun j => .iInter fun l => .iInter fun m => .iInter fun _ =>
    P212.meas_imp ?_ (P212.meas_imp (hB (P202.measurable_layer_hit isOpen_ball)) (hA (P202.measurable_layer_hit_closedBall _ _)))
  simp only [ofPred_forall]
  refine .iInter fun k => .iInter fun _ => ?_
  have hi : Measurable fun ω => inv' (q ω, pt (rationalPoint k)) := measurable_inv'.comp (hq.prodMk measurable_const)
  exact (hi isClosed_closedBall.measurableSet).inter
    (measurableSet_eq_fun (measurable_embed'.comp (hq.prodMk hi)) measurable_const)

end CriticalFK.P227
