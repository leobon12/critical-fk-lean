import CriticalFK.P460Kids
import CriticalFK.P460Law
import CriticalFK.P201Sub

/-! P460: the way from a side of a node down to a final node which touches it. A final cell which touches the first line on
the left has the value `-2λ`, on the right `2λ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open MoT.S12G (shore_not_half)
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201

/-! ### The types which occur -/

theorem ht_neg : p0.ht (-lm4) = -lm4 := by
  have := lm4_pos
  show max (lm4 - 2 * lm4) (min (-lm4) (2 * lm4 - lm4)) = _
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem ht_pos : p0.ht lm4 = lm4 := by
  have := lm4_pos
  show max (lm4 - 2 * lm4) (min lm4 (2 * lm4 - lm4)) = _
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The type of the first pocket which has the line on its side `s`; then the stages of the way along this side. -/
def rt : Side → Ty
  | .right => ⟨.A1, 0⟩
  | .left => ⟨.B2, 0⟩
def st0 : Side → Ty
  | .right => ⟨.P, -lm4⟩
  | .left => ⟨.P, lm4⟩
def st1 : Side → Ty
  | .right => ⟨.B2, -lm4⟩
  | .left => ⟨.A1, lm4⟩
def st2 : Side → Ty
  | .right => ⟨.B1, -lm4⟩
  | .left => ⟨.A2, lm4⟩
def st3 : Side → Ty
  | .right => ⟨.A1, -lm4⟩
  | .left => ⟨.B2, lm4⟩
def fin (s : Side) : Ty := ⟨.P, s.opp.sign * (2 * lm4)⟩
def P0 : Ty := ⟨.P, 0⟩

theorem not_leaf {t : Ty} (h : t.k ≠ .P ∨ (t.x ≠ -(2 * lm4) ∧ t.x ≠ 2 * lm4)) : ¬ p0.Leaf t := fun hl => by
  rcases h with h | h
  · exact h hl.1
  · exact hl.2.elim h.1 h.2

theorem nl_rt (s : Side) : ¬ p0.Leaf (rt s) := not_leaf (Or.inl (by cases s <;> simp [rt]))
theorem nl0 (s : Side) : ¬ p0.Leaf (st0 s) := by
  have := lm4_pos
  refine not_leaf (Or.inr ?_)
  cases s <;> simp only [st0] <;> constructor <;> intro h <;> linarith
theorem nl1 (s : Side) : ¬ p0.Leaf (st1 s) := not_leaf (Or.inl (by cases s <;> simp [st1]))
theorem nl2 (s : Side) : ¬ p0.Leaf (st2 s) := not_leaf (Or.inl (by cases s <;> simp [st2]))
theorem nl3 (s : Side) : ¬ p0.Leaf (st3 s) := not_leaf (Or.inl (by cases s <;> simp [st3]))
theorem nlP : ¬ p0.Leaf P0 := root_not_leaf

theorem leaf_fin (s : Side) : p0.Leaf (fin s) := by
  refine ⟨rfl, ?_⟩
  cases s
  · right; show Side.sign .right * (2 * lm4) = 2 * lm4; simp [Side.sign]
  · left; show Side.sign .left * (2 * lm4) = -(2 * lm4); simp [Side.sign]

theorem nx_of {t : Ty} (h : ¬ p0.Leaf t) (s : Side) : p0.nx t s = p0.stp t s := ite_eq_right h

theorem nx_root (s : Side) : p0.nx P0 s.opp = rt s := by
  rw [nx_of nlP]; cases s <;> rfl
theorem nx_rt (s : Side) : p0.nx (rt s) s = st0 s := by
  rw [nx_of (nl_rt s)]
  cases s
  · show (⟨.P, p0.ht 0 + lm4⟩ : Ty) = ⟨.P, lm4⟩; rw [ht0, zero_add]
  · show (⟨.P, p0.ht 0 - lm4⟩ : Ty) = ⟨.P, -lm4⟩; rw [ht0, zero_sub]
theorem nx0 (s : Side) : p0.nx (st0 s) s = st1 s := by rw [nx_of (nl0 s)]; cases s <;> rfl
theorem nx0' (s : Side) : p0.nx (st0 s) s.opp = st3 s := by rw [nx_of (nl0 s)]; cases s <;> rfl
theorem nx1 (s : Side) : p0.nx (st1 s) s = st2 s := by rw [nx_of (nl1 s)]; cases s <;> rfl
theorem nx1' (s : Side) : p0.nx (st1 s) s.opp = P0 := by
  rw [nx_of (nl1 s)]
  cases s
  · show (⟨.P, p0.ht lm4 - lm4⟩ : Ty) = ⟨.P, 0⟩; rw [ht_pos, sub_self]
  · show (⟨.P, p0.ht (-lm4) + lm4⟩ : Ty) = ⟨.P, 0⟩; rw [ht_neg, neg_add_cancel]
theorem nx2 (s : Side) : p0.nx (st2 s) s = st1 s := by rw [nx_of (nl2 s)]; cases s <;> rfl
theorem nx2' (s : Side) : p0.nx (st2 s) s.opp = fin s := by
  rw [nx_of (nl2 s)]
  cases s
  · show (⟨.P, p0.ht lm4 + lm4⟩ : Ty) = ⟨.P, Side.sign .right * (2 * lm4)⟩
    rw [ht_pos]; simp only [Side.sign]; congr 1; ring
  · show (⟨.P, p0.ht (-lm4) - lm4⟩ : Ty) = ⟨.P, Side.sign .left * (2 * lm4)⟩
    rw [ht_neg]; simp only [Side.sign]; congr 1; ring
theorem nx3 (s : Side) : p0.nx (st3 s) s = fin s := by
  rw [nx_of (nl3 s)]
  cases s
  · show (⟨.P, p0.ht lm4 + lm4⟩ : Ty) = ⟨.P, Side.sign .right * (2 * lm4)⟩
    rw [ht_pos]; simp only [Side.sign]; congr 1; ring
  · show (⟨.P, p0.ht (-lm4) - lm4⟩ : Ty) = ⟨.P, Side.sign .left * (2 * lm4)⟩
    rw [ht_neg]; simp only [Side.sign]; congr 1; ring

/-! ### The geometry of all lines of the tree -/

/-- The side which the line of a type does not touch. -/
def Off (t : Ty) (s : Side) : Prop :=
  (s = .right ∧ (t.k = .A1 ∨ t.k = .A2)) ∨ (s = .left ∧ (t.k = .B1 ∨ t.k = .B2))

structure Geo (ω : Om) : Prop where
  sg : ∀ ν, ¬ p0.Leaf (ty0 p0 ν) → SG (TT.S ν) (ω ν)
  miss : ∀ ν s, ¬ p0.Leaf (ty0 p0 ν) → Off (ty0 p0 ν) s → Miss (TT.S ν) s (ω ν)
  full : ∀ ν s, ¬ p0.Leaf (ty0 p0 ν) → Off (ty0 p0 ν) s → Full (TT.S ν) s (ω ν)

theorem off_weight {t : Ty} (hv : p0.Vt t) (hl : ¬ p0.Leaf t) {s : Side} (ho : Off t s) :
    s.select (wl (p0.yl t) (p0.ht t.x) (Pm.sg t.k)) (wr (p0.yl t) (p0.ht t.x) (Pm.sg t.k)) = 0 ∧
      s.opp.select (wl (p0.yl t) (p0.ht t.x) (Pm.sg t.k)) (wr (p0.yl t) (p0.ht t.x) (Pm.sg t.k)) < 0 := by
  have h1 := Pm.near_ht (hv.nonleaf hl)
  have h2 := lm4_pos
  obtain ⟨k, x⟩ := t
  simp only [Pm.v1, Pm.v2] at h1
  have key : ∀ a : ℝ, a < lm4 → -1 + a / lm4 < 0 := fun a ha => by
    have := (div_lt_one h2).2 ha; linarith
  have e1 : ∀ a : ℝ, -1 + -1 * (a - lm4 - a) / lm4 = 0 := fun a => by
    rw [show -1 * (a - lm4 - a) = lm4 by ring, div_self h2.ne']; ring
  have e2 : ∀ a : ℝ, -1 + 1 * (a + lm4 - a) / lm4 = 0 := fun a => by
    rw [show 1 * (a + lm4 - a) = lm4 by ring, div_self h2.ne']; ring
  have k1 : -1 + (x - p0.ht x) / lm4 < 0 := key _ (by linarith [h1.2])
  have k2 : -1 + (p0.ht x - x) / lm4 < 0 := key _ (by linarith [h1.1])
  rcases ho with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> (simp only at h; subst h)
  · refine ⟨e1 (p0.ht x), ?_⟩
    show -1 - -1 * (x - p0.ht x) / lm4 < 0
    rw [show -1 - -1 * (x - p0.ht x) / lm4 = -1 + (x - p0.ht x) / lm4 by ring]; exact k1
  · refine ⟨e2 (p0.ht x), ?_⟩
    show -1 - 1 * (x - p0.ht x) / lm4 < 0
    rw [show -1 - 1 * (x - p0.ht x) / lm4 = -1 + (p0.ht x - x) / lm4 by ring]; exact k2
  · refine ⟨?_, ?_⟩
    · show -1 - 1 * (p0.ht x - lm4 - p0.ht x) / lm4 = 0
      rw [show -1 - 1 * (p0.ht x - lm4 - p0.ht x) / lm4 = -1 + -1 * (p0.ht x - lm4 - p0.ht x) / lm4 by ring]
      exact e1 _
    show -1 + 1 * (x - p0.ht x) / lm4 < 0
    rw [show -1 + 1 * (x - p0.ht x) / lm4 = -1 + (x - p0.ht x) / lm4 by ring]; exact k1
  · refine ⟨?_, ?_⟩
    · show -1 - -1 * (p0.ht x + lm4 - p0.ht x) / lm4 = 0
      rw [show -1 - -1 * (p0.ht x + lm4 - p0.ht x) / lm4 = -1 + 1 * (p0.ht x + lm4 - p0.ht x) / lm4 by ring]
      exact e2 _
    show -1 + -1 * (x - p0.ht x) / lm4 < 0
    rw [show -1 + -1 * (x - p0.ht x) / lm4 = -1 + (p0.ht x - x) / lm4 by ring]; exact k2

theorem node_S {ν : Nd} (h : ¬ p0.Leaf (ty0 p0 ν)) : TT.S ν =
    std (p0.yl (ty0 p0 ν)) (p0.ht (ty0 p0 ν).x) (Pm.sg (ty0 p0 ν).k) := ite_eq_right h

theorem ae_node (ν : Nd) {q : Curve → Prop} (h : ∀ᵐ c ∂(TT.S ν).law, q c) : ∀ᵐ ω ∂TT.P, q (ω ν) := by
  have hpr := fun ν => (tt_ok ν).prob
  exact (measurePreserving_eval_infinitePi (fun ν => (TT.S ν).law) ν).quasiMeasurePreserving.ae h

theorem ae_geo : ∀ᵐ ω ∂TT.P, Geo ω := by
  have h1 : ∀ᵐ ω ∂TT.P, ∀ ν, ¬ p0.Leaf (ty0 p0 ν) → SG (TT.S ν) (ω ν) := ae_all_iff.2 fun ν => by
    by_cases hl : p0.Leaf (ty0 p0 ν)
    · exact ae_of_all _ fun _ h => absurd hl h
    · refine (ae_node ν (q := SG (TT.S ν)) ?_).mono fun _ h _ => h
      rw [node_S hl]; exact ae_SG (Pm.fits (ty0_vt p0 ν) hl)
  have h2 : ∀ᵐ ω ∂TT.P, ∀ ν s, ¬ p0.Leaf (ty0 p0 ν) → Off (ty0 p0 ν) s →
      Miss (TT.S ν) s (ω ν) ∧ Full (TT.S ν) s (ω ν) := ae_all_iff.2 fun ν => by
    have key : ∀ s, ∀ᵐ ω ∂TT.P, ¬ p0.Leaf (ty0 p0 ν) → Off (ty0 p0 ν) s →
        Miss (TT.S ν) s (ω ν) ∧ Full (TT.S ν) s (ω ν) := fun s => by
      by_cases hl : p0.Leaf (ty0 p0 ν)
      · exact ae_of_all _ fun _ h => absurd hl h
      by_cases ho : Off (ty0 p0 ν) s
      · obtain ⟨w1, w2⟩ := off_weight (ty0_vt p0 ν) hl ho
        have hf := Pm.fits (ty0_vt p0 ν) hl
        refine (ae_node ν (q := fun c => Miss (TT.S ν) s c ∧ Full (TT.S ν) s c) ?_).mono fun _ h _ _ => h
        rw [node_S hl]; exact (ae_Miss hf s w1.ge w2).and (ae_Full hf s w1.ge)
      · exact ae_of_all _ fun _ _ h => absurd h ho
    filter_upwards [key .left, key .right] with ω a b s
    cases s
    exacts [a, b]
  filter_upwards [h1, h2] with ω a b
  exact ⟨a, fun ν s h h' => (b ν s h h').1, fun ν s h h' => (b ν s h h').2⟩

end CriticalFK.P460
