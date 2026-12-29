import CriticalFK.P2027Keep
import CriticalFK.P2027Rim
import CriticalFK.P1990Read
import CriticalFK.P1899Plan

/-! P2027, part 3: **one pair of bases.** `Fine`: what holds for almost every exploration without its ends. `Twin k b`: caller b at the prototype is caller k of the shell. U = complement of the balls,
O = disk of radius 7/2, V = the prototype ring. `Inn k`: both rims live off the balls; then the two laws of the ends are the same. The others which see V are finitely many (`cross_finite`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990 P1998 P2085
open P598 (Inside)
open P1897 (bk af)
open P1602 (shellShift protoWindow shellWindow shellSphere MovedCaller)
open P1899 (Off BaseAlike ratio size)
open P557 (ringAt)

structure Fine (e : Keep) : Prop where
  real : e.2.2.1 = (inputFields .marks (build e (fun _ => (0,fun _ => 0),pole)).1).1
  tame : P2087.Tame e.2
  tidy : P1868.TidyBase e.2
  nice : P209.Nice e.2.1
  root : IsRoot (withBase e.2) true (rootOf e.2)
  central : ∃ R, S11.comparisonWalls e.2.1 e.2.2.2.1 = some R ∧ S10.WallParity false R ∧ R.loop.trace = (gaugeLoop .marks e.1.1.1).trace

/-- Caller b of d' is caller k of d seen through the similarity. -/
def Twin (z a : ℂ) (d d' : Base) (k b : ℕ) : Prop :=
  Met (withBase d) k ∧ Met (withBase d') b ∧ (K13.caller (withBase d') b).node.domain = bk z a (K13.caller (withBase d) k).node.domain ∧
    (K13.caller (withBase d) k).kind = (K13.caller (withBase d') b).kind

theorem size_ne (c : S15.GridCode) : size c ≠ 0 := Complex.ofReal_ne_zero.2 (P557.radius_pos c).ne'

theorem moved_domain {c : S15.GridCode} {C D : S11.UnroutedCaller} (h : MovedCaller c C D) : D.node.domain = bk (shellShift c) (size c) C.node.domain := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points D.node.domain ↔ af (shellShift c) (size c) w ∈ points C.node.domain
  rw [show points C.node.domain = _ from h.1]
  constructor
  · intro hw; exact ⟨w,hw,rfl⟩
  · rintro ⟨v,hv,e⟩
    have : v = w := mul_left_cancel₀ (size_ne c) (add_left_cancel e)
    exact this ▸ hv

theorem Fine.fits {e : Keep} (h : Fine e) {n : ℕ} (hn : Met (withBase e.2) n) : P223.Fits (quantum (withBase e.2) n) (K13.caller (withBase e.2) n).node.domain :=
  P231.fits_slot (h.tame.charts n hn)

theorem Fine.unique {e : Keep} (h : Fine e) {n m : ℕ} (hn : Met (withBase e.2) n) (hm : Met (withBase e.2) m)
    (hD : (K13.caller (withBase e.2) n).node.domain = (K13.caller (withBase e.2) m).node.domain) (hk : (K13.caller (withBase e.2) n).kind = (K13.caller (withBase e.2) m).kind) : n = m :=
  P1896.slot_unique (d := K13.depth) (b := (K13.alone (withBase e.2)).1) (s := 0) h.tame.fair h.tame.rooted hn.1 hm.1 hD hk

section Pair
variable {z a : ℂ} {e e' : Keep} {S : Finset ℂ} {ρ : ℝ}

theorem twin_right (h' : Fine e') {k b c : ℕ} (h1 : Twin z a e.2 e'.2 k b) (h2 : Twin z a e.2 e'.2 k c) : b = c :=
  h'.unique h1.2.1 h2.2.1 (h1.2.2.1.trans h2.2.2.1.symm) (h1.2.2.2.symm.trans h2.2.2.2)

theorem bk_injective (ha : a ≠ 0) {D E : Window} (h : bk z a D = bk z a E) : D = E := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  have e1 : af z a (a⁻¹ * (w - z)) = w := by unfold af; rw [mul_inv_cancel_left₀ ha]; ring
  have h1 : a⁻¹ * (w - z) ∈ points (bk z a D) ↔ a⁻¹ * (w - z) ∈ points (bk z a E) := by rw [h]
  rw [P1897.mem_bk, P1897.mem_bk, e1] at h1; exact h1

theorem twin_left (ha : a ≠ 0) (h : Fine e) {k l b : ℕ} (h1 : Twin z a e.2 e'.2 k b) (h2 : Twin z a e.2 e'.2 l b) : k = l :=
  h.unique h1.1 h2.1 (bk_injective ha (h1.2.2.1.symm.trans h2.2.2.1)) (h1.2.2.2.trans h2.2.2.2.symm)

/-- The lengths on two rims with one domain. -/
theorem rim_twin (ha : a ≠ 0) (h : Fine e) (h' : Fine e') {t : ℝ} (ht : 0 < t)
    (hF : MovedFields t z a (offBall S ρ) S ρ (fieldsAt (build e (fun _ => (0,fun _ => 0),pole)),fieldsAt (build e' (fun _ => (0,fun _ => 0),pole)))) {k b : ℕ}
    (m : Met (withBase e.2) k) (m' : Met (withBase e'.2) b) (hD : (K13.caller (withBase e'.2) b).node.domain = bk z a (K13.caller (withBase e.2) k).node.domain) :
    TwinRim t z a (offBall S ρ) S ρ (lengthOn e.2 k) (lengthOn e'.2 b) := by
  obtain ⟨-,f,hf,hL⟩ := hF
  have p : (quantum (withBase e.2) k).Pulls 2 e.2.2.1 (S05.unitField 2 (quantum (withBase e.2) k).disk) := (h.tame.charts k m).2.2
  have p' : (quantum (withBase e'.2) b).Pulls 2 e'.2.2.1 (S05.unitField 2 (quantum (withBase e'.2) b).disk) := (h'.tame.charts b m').2.2
  rw [h.real] at p
  rw [h'.real] at p'
  exact twin_rim ht ha (offBall_disjoint S ρ) (h.fits m) (hD ▸ h'.fits m') p p' hf hL (h.tame.disks k m) (h'.tame.disks b m')

/-- Both rims live off the balls. -/
def Inn (z a : ℂ) (S : Finset ℂ) (ρ : ℝ) (d d' : Base) (k : ℕ) : Prop :=
  lengthOn d k (onSphere (seen z a (offBall S ρ)))ᶜ = 0 ∧ ∀ b, Twin z a d d' k b → lengthOn d' b (onSphere (offBall S ρ))ᶜ = 0

def InnRoot (z a : ℂ) (S : Finset ℂ) (ρ : ℝ) (d d' : Base) : Prop :=
  lengthOn d (rootOf d) (onSphere (seen z a (offBall S ρ)))ᶜ = 0 ∧ lengthOn d' (rootOf d') (onSphere (offBall S ρ))ᶜ = 0

/-- A caller well off the balls. -/
theorem inn_internal (ha : a ≠ 0) (h : Fine e) (h' : Fine e') {O : Window} (hO : Inside O (offBall S ρ)) {k : ℕ} (m : Met (withBase e.2) k)
    (hi : S11.InternalCaller (P598.caller (withBase e.2) k) (points (seen z a O))) : Inn z a S ρ e.2 e'.2 k := by
  have i := inside_seen (z := z) ha hO
  have cl : ∀ {V : Window}, IsCompact (closure (points V)) → IsClosed (pt '' closure (points V)) := fun hV => (hV.image OnePoint.continuous_coe).isClosed
  have d : onSphere (K13.caller (withBase e.2) k).node.domain ⊆ onSphere (seen z a O) := image_mono (subset_closure.trans hi)
  refine ⟨lng_closure (h.fits m) (h.tame.disks k m) (cl i.1) (d.trans (image_mono subset_closure)) (meas_onSphere _) (image_mono i.2),fun b hb => ?_⟩
  refine lng_closure (h'.fits hb.2.1) (h'.tame.disks b hb.2.1) (cl hO.1) ?_ (meas_onSphere _) (image_mono hO.2)
  rw [hb.2.2.1]
  rintro _ ⟨w,hw,rfl⟩
  exact image_mono subset_closure ((aff_mem ha O (pt w)).1 (d ⟨af z a w,hw,rfl⟩))

/-- A caller whose rim misses the balls. -/
theorem inn_far (ha : a ≠ 0) (h : Fine e) (h' : Fine e') {k b : ℕ} (hb : Twin z a e.2 e'.2 k b)
    (hr : Disjoint (frontier ((quantum (withBase e'.2) b).embed '' IGBlueprint.D)) (P1899.balls S ρ)) : Inn z a S ρ e.2 e'.2 k := by
  have f' := h'.fits hb.2.1
  have k1 := both_off (S := S) (ρ := ρ) ha (h.fits hb.1) (hb.2.2.1 ▸ f') (h.tame.disks k hb.1) (h'.tame.disks b hb.2.1)
    fun v hv _ hm => disjoint_left.1 hr (rim_frontier f' hv) hm
  exact ⟨k1.1,fun c hc => twin_right h' hb hc ▸ k1.2⟩

/-- The central loop misses the balls. -/
theorem inn_root (ha : a ≠ 0) (h : Fine e) (h' : Fine e') (hD : (K13.caller (withBase e'.2) (rootOf e'.2)).node.domain = bk z a (K13.caller (withBase e.2) (rootOf e.2)).node.domain)
    (hr : Disjoint (gaugeLoop .marks e'.1.1.1).trace (P1899.balls S ρ)) : InnRoot z a S ρ e.2 e'.2 := by
  have f := h.fits h.root.1
  have f' := h'.fits h'.root.1
  obtain ⟨R,hR,pR,tR⟩ := h'.central
  have v : R.Valid := ((h'.nice.valid false).1 R ⟨_,(P223.comparison_parity h'.nice.valid hR pR).1⟩).1
  obtain ⟨s,ds,-⟩ := root_node h'.root hR
  refine both_off (S := S) (ρ := ρ) ha f (hD ▸ f') (h.tame.disks _ h.root.1) (h'.tame.disks _ h'.root.1) fun w hw hp hm => disjoint_left.1 hr ?_ hm
  rw [← tR]
  have f2 : P223.Fits (quantum (withBase e'.2) (rootOf e'.2)) (S10.sideWindow R s) := ds ▸ f'
  exact rim_wall v f2 hw hp

end Pair

/-! ### The windows -/

theorem ring_seen (c : S15.GridCode) : seen (shellShift c) (size c) protoWindow = shellWindow c := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  have hr := P557.radius_pos c
  have e : ‖w - (ringAt c).center‖ = (ringAt c).radius * ‖(size c)⁻¹ * (w - shellShift c) - 10‖ := by
    have : w - (ringAt c).center = size c * ((size c)⁻¹ * (w - shellShift c) - 10) := by
      rw [mul_sub, mul_inv_cancel_left₀ (size_ne c)]; simp only [shellShift, size]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  change (1/2 < ‖(size c)⁻¹ * (w - shellShift c) - 10‖ ∧ ‖(size c)⁻¹ * (w - shellShift c) - 10‖ < 3) ↔
    (1/2 * (ringAt c).radius < ‖w - (ringAt c).center‖ ∧ ‖w - (ringAt c).center‖ < 3 * (ringAt c).radius)
  rw [e]
  constructor
  · rintro ⟨h1,h2⟩; constructor <;> nlinarith
  · rintro ⟨h1,h2⟩; constructor <;> nlinarith

theorem closure_disk (R : ℝ) : closure (points (P1899.disk R)) ⊆ Metric.closedBall 10 R := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall

theorem ring_inside : Inside protoWindow (P1899.disk (7/2)) := by
  have h : closure (points protoWindow) ⊆ Metric.closedBall 10 3 := closure_minimal (fun w hw => by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt hw.2) Metric.isClosed_closedBall
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h,h.trans (Metric.closedBall_subset_ball (by norm_num))⟩

theorem disk_inside {S : Finset ℂ} {ρ : ℝ} (h : Off S ρ) : Inside (P1899.disk (7/2)) (offBall S ρ) := by
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_disk _),fun w hw hb => ?_⟩
  obtain ⟨s,hs,hb⟩ := mem_iUnion₂.1 hb
  exact disjoint_left.1 (h.2 s hs) hb (Metric.closedBall_subset_ball (by norm_num) (closure_disk _ hw))

end CriticalFK.P2027
