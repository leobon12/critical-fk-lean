import CriticalFK.P201RgnOps
import CriticalFK.P201SubEv
import CriticalFK.P201Line

/-! P201: a special tree with the constant boundary value `0`: its first two generations are chosen such
that a cell which touches the left ray lies below two lefthand steps. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open MoT.S12G (shore_not_half)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- A pocket meets the opposite ray only along its new side. -/
def Rv (S : Spl) (c : Curve) : Prop := ∀ i, c ∈ S.ok i → ∀ z ∈ S.kid i c '' closure half,
  z ∈ shore i.1.opp → z ∈ S.kid i c '' shore i.1.opp

theorem rv_std {x : ℝ × ℝ} {s σ : ℝ} (c : Curve) : Rv (std x s σ) c := fun i hi z hz hz' => by
  have e : (std x s σ).kid i c = (pk _ _ i.1 i.2 c).chart := kd_eq hi
  rw [e] at hz ⊢
  rw [cl_image hi.1.1] at hz
  have h1 := on_arc hi.1.1 hz (fun h => shore_not_half hz' h) (fun h => by
    have h2 := hi.1.1.2.2.2.2.2.1 h
    rw [hi.1.2.1] at h2
    exact ray_opp h2 hz')
  rw [hi.1.2.1] at h1; exact h1

/-- The types at the second generation. -/
def t2 : Side → Side → Ty
  | .left, .left => ⟨.P, 0⟩
  | .left, .right => ⟨.B2, lm4⟩
  | .right, .left => ⟨.P, -lm4⟩
  | .right, .right => ⟨.B2, 0⟩

/-- The types of the nodes. -/
def tty (P : Ps) : Nd → Ty
  | [] => ⟨.P, 0⟩
  | [_] => ⟨.P, 0⟩
  | [j, i] => t2 i.1 j.1
  | j :: k :: i :: κ => P.nx (tty P (k :: i :: κ)) j.1

/-- The first two generations. -/
def s1 : Side → Spl
  | .left => std (0, lm4) lm4 1
  | .right => std (-lm4, 0) 0 1

def TS (P : Ps) : Nd → Spl
  | [] => std (0, 0) 0 (-1)
  | [i] => s1 i.1
  | j :: i :: κ => P.St (tty P (j :: i :: κ))

/-- The special tree. -/
def TT (P : Ps) : Tr := ⟨TS P, (0, 0)⟩

theorem fits0 : Fits (0, 0) 0 (-1) := by
  have := lm4_pos
  exact ⟨Or.inr rfl, by simpa, by simpa⟩

theorem fitsL : Fits (0, lm4) lm4 1 := by
  have := lm4_pos
  refine ⟨Or.inl rfl, ?_, ?_⟩ <;> simp only <;> linarith

theorem fitsR : Fits (-lm4, 0) 0 1 := by
  have := lm4_pos
  refine ⟨Or.inl rfl, ?_, ?_⟩ <;> simp only <;> linarith

variable {q : Pm} (h1 : lm4 ≤ q.a) (h2 : 2 * lm4 ≤ q.b)
include h1 h2

theorem ht0 : q.ht 0 = 0 := by
  have := lm4_pos
  unfold Pm.ht
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem htl : q.ht lm4 = lm4 := by
  have := lm4_pos
  unfold Pm.ht
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem t2_vt (s t : Side) : (Ps.ofPm q).Vt (t2 s t) := by
  have := lm4_pos
  have h0 : (0 : ℝ) ∈ (Ps.ofPm q).X := show (0 : ℝ) ∈ Ioo _ _ from ⟨by linarith, by linarith⟩
  have hl : lm4 ∈ (Ps.ofPm q).X := show lm4 ∈ Ioo _ _ from ⟨by linarith, by linarith⟩
  rcases s <;> rcases t
  · exact Or.inl h0
  · exact Or.inl hl
  · rcases h1.eq_or_lt with e | e
    · refine Or.inr ⟨rfl, Or.inl ?_⟩
      show -lm4 = -q.a
      rw [e]
    · exact Or.inl (show -lm4 ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
  · exact Or.inl h0

theorem tty_vt : ∀ ν : Nd, 2 ≤ ν.length → (Ps.ofPm q).Vt (tty (Ps.ofPm q) ν)
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [j, i], _ => t2_vt h1 h2 _ _
  | _ :: k :: i :: κ, _ => (tty_vt (k :: i :: κ) (by simp)).nx _

theorem tt_vl : ∀ ν : Nd, 2 ≤ ν.length → (TT (Ps.ofPm q)).vl ν = (Ps.ofPm q).yl (tty (Ps.ofPm q) ν)
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [(t, _), (s, _)], _ => by
    have e0 : (Ps.ofPm q).ht 0 = 0 := ht0 h1 h2
    have el : (Ps.ofPm q).ht lm4 = lm4 := htl h1 h2
    show (s1 s).lr (t, _) = (Ps.ofPm q).yl (t2 s t)
    rcases s <;> rcases t <;> simp [s1, std, t2, Ps.yl, Ps.v2, e0, el]
  | j :: k :: i :: κ, _ => (Ps.St_lr (p := Ps.ofPm q) _ j)

theorem tt_ok : (TT (Ps.ofPm q)).Ok (max q.a q.b) := by
  have hl := lm4_pos
  have hB : 2 * lm4 ≤ max q.a q.b := h2.trans (le_max_right _ _)
  have a0 : |(0 : ℝ)| ≤ max q.a q.b := by rw [abs_zero]; linarith
  have a1 : |lm4| ≤ max q.a q.b := by rw [abs_of_pos hl]; linarith
  have a2 : |-lm4| ≤ max q.a q.b := by rw [abs_neg]; exact a1
  have a3 : |lm4 + lm4| ≤ max q.a q.b := by rw [abs_of_pos (by linarith)]; linarith
  intro ν
  match ν with
  | [] =>
    refine std_ok fits0 ⟨a0, a0⟩ ⟨?_, ?_⟩
    · convert a1 using 2; ring
    · convert a2 using 2; ring
  | [(.left, n)] =>
    show (std (0, lm4) lm4 1).Ok ((std (0, 0) 0 (-1)).lr (.left, n)) _
    have e : (std (0, 0) 0 (-1)).lr (.left, n) = (0, lm4) := by simp [std]
    rw [e]
    refine std_ok fitsL ⟨a0, a1⟩ ⟨?_, ?_⟩
    · convert a0 using 2; ring
    · convert a3 using 2; ring
  | [(.right, n)] =>
    show (std (-lm4, 0) 0 1).Ok ((std (0, 0) 0 (-1)).lr (.right, n)) _
    have e : (std (0, 0) 0 (-1)).lr (.right, n) = (-lm4, 0) := by simp [std]
    rw [e]
    refine std_ok fitsR ⟨a2, a0⟩ ⟨?_, ?_⟩
    · convert a2 using 2; ring
    · convert a1 using 2; ring
  | j :: i :: κ =>
    rw [tt_vl h1 h2 _ (by simp)]
    exact Ps.St_ok (tty_vt h1 h2 _ (by simp))

theorem tt_typed : Typed (TT (Ps.ofPm q)) (Ps.ofPm q) (tty (Ps.ofPm q)) 2 where
  S ν hν := by
    match ν, hν with
    | [], h => exact absurd h (by simp)
    | [_], h => exact absurd h (by simp)
    | _ :: _ :: _, _ => rfl
  vt := tty_vt h1 h2
  nx ν hν i := by
    match ν, hν with
    | [], h => exact absurd h (by simp)
    | [_], h => exact absurd h (by simp)
    | _ :: _ :: _, _ => rfl
  vl := tt_vl h1 h2

theorem tt_ni (ν : Nd) : ∀ᵐ c ∂((TT (Ps.ofPm q)).S ν).law, NI H (((TT (Ps.ofPm q)).S ν).reg c) := by
  match ν with
  | [] => exact Ps.std_ni fits0
  | [(.left, n)] => exact Ps.std_ni fitsL
  | [(.right, n)] => exact Ps.std_ni fitsR
  | j :: i :: κ => exact Ps.St_ni (tty_vt h1 h2 _ (by simp))

end CriticalFK.P201
