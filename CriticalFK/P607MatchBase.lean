import CriticalFK.P607LineScale
import CriticalFK.P467Nest

/-! Deterministic matching of an occupied raw pocket with a canonical piece. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 P468 P467 P25 MoT.S13C0 MoT.S16RB

theorem bead_ok {x : Duo} (ht : TreeOK x) {s : Side} {σ : List ℕ} {v : Node}
    (hv : bead s x σ = some v) : NodeOK s σ.length v.duo := by
  apply ht s σ (nd v)
  rw [← bead_mb ht s σ, hv]
  rfl

theorem matching_step {s t : Side} {σ : List ℕ} {x : Duo} {v : Node}
    (ht : TreeOK x) (hv : bead s x σ = some v)
    {c : Curve} {p : Piece} (hp : IsPiece half (walls (sideOf t) fun _ => c) p)
    {f : SphereMap} {a : ℝ} (ha : 0 < a)
    (he : ∀ z ∈ H, v.chart (pt z) = f (pt (a*z)))
    (hline : nodeLine s σ.length v.duo.2 = c.map (mul (a : ℂ)⁻¹)) :
    ∃ k w, ∃ b : ℝ, v.piece t s.opp (nodeLine s σ.length v.duo.2) k = some w ∧
      0 < b ∧ ∀ z ∈ H, w.chart (pt z) = (f ∘ p.F) (pt (b*z)) := by
  have hg := bead_ok ht hv
  have hc := good_Gc hg.gc
  obtain ⟨d,hd,hn,_⟩ := row_spec hg.gc (hg.side t)
  have hd' : ∃ d : CutData, d.Of 2 half (walls (sideOf t))
      (S41.Cut.raw (v.duo.1,c.map (mul (a : ℂ)⁻¹))) ∧ Numbered s.opp d := by
    rw [← hline]
    exact ⟨d,hd v.duo.2,hn⟩
  rw [hline] at hc ⊢
  exact canonical_step hp ha he hc hd'

theorem cell_of_piece {s : Side} {σ : List ℕ} {x : Duo} {v w : Node} {k : ℕ}
    (ht : TreeOK x) (hn : σ ≠ []) (hv : bead s x σ = some v)
    (hw : v.piece s s.opp (nodeLine s σ.length v.duo.2) k = some w) :
    cell s x σ = some w := by
  have hg := bead_ok ht hv
  have hk : (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome := by rw [hw]; rfl
  have hn' : σ.length ≠ 0 := fun e => hn (List.length_eq_zero_iff.1 e)
  have hk0 : k = 0 := (hg.one hn' k).1 ((hg.isSome s k).1 hk)
  have h0 : (v.piece s s.opp (nodeLine s σ.length v.duo.2) 0).isSome := hk0 ▸ hk
  have hE : ∃ k, (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome := ⟨0,h0⟩
  rw [cell, ite_eq_right hn, hv, Option.bind_some, dif_pos hE, (Nat.find_eq_zero hE).2 h0]
  exact hk0 ▸ hw

theorem cutState_root {ν : Nd} (h : cutState ν = .root) : ν = [] := by
  cases ν with
  | nil => rfl
  | cons i ν =>
    cases he : cutState ν <;> simp [cutState,he,PrefixState.next] at h
    split_ifs at h <;> cases h

theorem scaled_region {v : Node} {f : SphereMap} {a : ℝ} (ha : 0 < a)
    (he : ∀ z ∈ H, v.chart (pt z) = f (pt (a*z))) :
    v.region = localCoord f '' H := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(a : ℂ)*w,(conf_mul_half ha).maps hw, (congrArg value (he w hw)).symm⟩
  · rintro ⟨w,hw,rfl⟩
    have hi : (a⁻¹ : ℝ) * w ∈ H := (conf_mul_half (inv_pos.2 ha)).maps hw
    refine ⟨(a⁻¹ : ℝ)*w,hi,?_⟩
    have hh := congrArg value (he _ hi)
    change value (v.chart (pt ((a⁻¹ : ℝ)*w))) = value (f (pt w))
    simpa only [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ha.ne')] using hh

end CriticalFK.P607
#print axioms CriticalFK.P607.matching_step
