import CriticalFK.P201Mean

/-! P201: the phase system with a small parameter `δ` for the layer `(2λ, 2λ)`; below a node with the
constant value `0` no cell touches the boundary; below a node with the constant value `-δ` the cell of a
point touches the boundary with probability at most `δ / 2λ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- The boundary of the half-plane in the sphere. -/
def bdy : Set Sph := shore .left ∪ shore .right

theorem bdy_closed : IsClosed bdy := (shore_closed _).union (shore_closed _)
theorem bdy_ne : bdy.Nonempty := (shore_ne .left).mono subset_union_left

theorem bdy_of {z : Sph} (hz : z ∈ closure half) (h : z ∉ half) : z ∈ bdy := half_cases hz h .left

theorem bdy_off {z : Sph} (hz : z ∈ bdy) : z ∉ half := by
  rcases hz with h | h <;> exact MoT.S12G.shore_not_half h

theorem Ev_bdy {D : Set ℂ} {m : ℂ → ℝ} {w : ℂ} {v : ℝ} :
    Ev D m w v bdy ↔ Ev D m w v (shore .left) ∨ Ev D m w v (shore .right) := by
  unfold Ev bdy
  rw [inter_union_distrib_left, union_nonempty]; tauto

/-- The heights of the lines. -/
def hd (δ x : ℝ) : ℝ := if x = 0 then lm4 - δ else if x = -δ then -lm4 else lm4

section
variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < lm4)
include h0 h1

omit h0 h1 in
theorem hd0 : hd δ 0 = lm4 - δ := ite_eq_left rfl
omit h1 in
theorem hd1 : hd δ (-δ) = -lm4 := by
  unfold hd; rw [ite_eq_right (by intro h; linarith), ite_eq_left rfl]
theorem hd2 : hd δ (2 * lm4 - δ) = lm4 := by
  have := lm4_pos
  unfold hd; rw [ite_eq_right (by intro h; linarith), ite_eq_right (by intro h; linarith)]

theorem hd_near : ∀ x ∈ ({0, -δ, 2 * lm4 - δ} : Set ℝ), hd δ x - lm4 < x ∧ x < hd δ x + lm4 := by
  have := lm4_pos
  rintro x (rfl | rfl | rfl)
  · rw [hd0]; constructor <;> linarith
  · rw [hd1 h0]; constructor <;> linarith
  · rw [hd2 h0 h1]; constructor <;> linarith

end

/-- The phase system. -/
def Xd (δ : ℝ) (h0 : 0 < δ) (h1 : δ < lm4) : Ps where
  a := 2 * lm4
  b := 2 * lm4
  X := {0, -δ, 2 * lm4 - δ}
  ht := hd δ
  d := δ
  ha := by linarith [lm4_pos]
  hb := by linarith [lm4_pos]
  hd := h0
  hX x hx := by
    have := lm4_pos
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
  near := hd_near h0 h1
  n1 x hx := by
    rcases hx with rfl | rfl | rfl
    · rw [hd0]; left; right; left; ring
    · rw [hd1 h0]; right; left; ring
    · rw [hd2 h0 h1]; left; left; ring
  n2 x hx := by
    rcases hx with rfl | rfl | rfl
    · rw [hd0]; left; right; right; show _ = _; ring
    · rw [hd1 h0]; left; left; ring
    · rw [hd2 h0 h1]; right; right; ring
  jump x hx y hy h := by
    have := lm4_pos
    have hn := hd_near h0 h1 x hx
    have hne : y ≠ x := by rcases h with h | h <;> intro e <;> linarith
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (rw [le_abs]; left; linarith)
      | (rw [le_abs]; right; linarith)

/-- Below a node with the value `0` no cell touches the boundary of the node. -/
theorem Ev_zero {T : Tr} {B : ℝ} {p : Ps} {τ : Nd → Ty} (hT : Typed T p τ 0) (h : T.Ok B)
    (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) (ha : p.a = 2 * lm4) (hb : p.b = 2 * lm4)
    {κ : Nd} (hκ : τ κ = ⟨.P, 0⟩) {w : ℂ} (hw : w ∈ H) {v : ℝ} (hv : v = 2 * lm4 ∨ v = -(2 * lm4)) :
    (sub T κ).P {ω | Ev ((sub T κ).rg (cut (Typed.Nf p τ 0) κ) ω)
      ((sub T κ).vf (cut (Typed.Nf p τ 0) κ) ω) w v bdy} = 0 := by
  have hs := (sub_ok h κ).prob
  have hR : Rgn (sub T κ).P (p.a + 0) (p.b - 0) _ _ :=
    (hT.sub (Nat.zero_le κ.length)).rgn' (sub_ok h κ)
      (show T.vl κ = (0, 0) by rw [hT.vl κ (Nat.zero_le _), hκ]; rfl) fun ν => hN (ν ++ κ)
  rw [ha, hb] at hR
  simp only [add_zero, sub_zero] at hR
  rw [cut_nf (Nat.zero_le _)]
  have h1 := avoid22 hR hw .left hv
  have h2 := avoid22 hR hw .right hv
  refine measure_mono_null (fun ω hω => ?_) (measure_union_null h1 h2)
  exact Ev_bdy.1 hω

/-- Almost surely: a cell below a node with the value `0` does not touch the boundary of this node. -/
theorem ae_zero {T : Tr} {B : ℝ} {p : Ps} {τ : Nd → Ty} (hT : Typed T p τ 0) (h : T.Ok B)
    (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) (ha : p.a = 2 * lm4) (hb : p.b = 2 * lm4)
    (z : ℂ) : ∀ᵐ ω ∂T.P, ∀ κ, τ κ = ⟨.P, 0⟩ → ∀ l, T.bd (Typed.Nf p τ 0) ω (l ++ κ) →
      z ∈ V (T.ch (l ++ κ) ω) → Disjoint (T.ch (l ++ κ) ω '' closure half) (T.ch κ ω '' bdy) := by
  refine ae_all_iff.2 fun κ => ?_
  by_cases hκ : τ κ = ⟨.P, 0⟩
  swap
  · exact ae_of_all _ fun ω h' => absurd h' hκ
  have key : ∀ v, (v = 2 * lm4 ∨ v = -(2 * lm4)) → ∀ᵐ ω ∂T.P, ¬ ((T.on z κ ω ∧ ω ∈ (univ : Set Om)) ∧
      Ev ((sub T κ).rg (cut (Typed.Nf p τ 0) κ) (sb κ ω)) ((sub T κ).vf (cut (Typed.Nf p τ 0) κ) (sb κ ω))
        (iv (T.ch κ ω) z) v bdy) := fun v hv => by
    have h3 := sub_le h (cut (Typed.Nf p τ 0) κ) κ z v bdy_closed bdy_ne MeasurableSet.univ
      (fun _ => Iff.rfl) (q := 0) fun ω hω _ => (Ev_zero hT h hN ha hb hκ (iv_mem hω.2).1 hv).le
    rw [zero_mul] at h3
    exact measure_eq_zero_iff_ae_notMem.1 (le_antisymm h3 zero_le)
  filter_upwards [key _ (Or.inl rfl), key _ (Or.inr rfl)] with ω h1 h2 _ l hb' hz
  refine disjoint_left.2 fun p' hp hp' => ?_
  obtain ⟨y, hy, rfl⟩ := hp'
  have hyc : y ∈ closure half := by
    rcases hy with hy | hy <;> exact Lib.N5_3Fin.shore_subset hy
  have hval : (T.vl (l ++ κ)).1 = 2 * lm4 ∨ (T.vl (l ++ κ)).1 = -(2 * lm4) := by
    have hl := Typed.mem_nf.1 hb'.1.2
    rw [hT.vl_leaf hl]
    rcases hl.2 with e | e
    · right; rw [← ha]; exact e
    · left; rw [← hb]; exact e
  have h4 := fun (v : ℝ) (hv : (T.vl (l ++ κ)).1 = v) => Ev_down h hb' hz hv
    (K := T.ch κ ω '' bdy) (K' := bdy) ⟨_, hp, mem_image_of_mem _ hy⟩ fun x hx hx' => by
      obtain ⟨x', hx1, e⟩ := hx'
      have : x' ∈ closure half := by
        rcases hx1 with h | h <;> exact Lib.N5_3Fin.shore_subset h
      rwa [← (h.gd κ ω).inj this hx e]
  rcases hval with e | e
  · obtain ⟨h5, h6⟩ := h4 _ e
    exact h1 ⟨⟨h5, mem_univ _⟩, h6⟩
  · obtain ⟨h5, h6⟩ := h4 _ e
    exact h2 ⟨⟨h5, mem_univ _⟩, h6⟩

end CriticalFK.P201
