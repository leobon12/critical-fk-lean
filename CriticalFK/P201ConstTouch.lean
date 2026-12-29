import CriticalFK.P201Delta

/-! P201: below a node with the constant value `-δ` the cell of a point touches the boundary of the node
with probability at most `δ / 2λ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

variable {T : Tr} {B : ℝ}

/-- A final cell and a node which is not final, with a common point. -/
theorem leaf_ext {p : Ps} {τ : Nd → Ty} (hT : Typed T p τ 0) (h : T.Ok B) {ν κ : Nd} {ω : Om} {z : ℂ}
    (hν : T.bd (Typed.Nf p τ 0) ω ν) (hz : z ∈ V (T.ch ν ω)) (hκ : T.on z κ ω) (hl : ¬ p.Leaf (τ κ)) :
    ∃ l, ν = l ++ κ := by
  rcases le_total κ.length ν.length with e | e
  · exact tail_of h hκ ⟨hν.2, hz⟩ e
  · obtain ⟨l, rfl⟩ := tail_of h ⟨hν.2, hz⟩ hκ e
    have h1 := Typed.mem_nf.1 hν.1.2
    exact absurd (by rw [hT.leaf_app h1 l]; exact h1) hl

/-- A point of the boundary in the closure of a cell below a node comes from the boundary of the node. -/
theorem bdy_pull (h : T.Ok B) {κ l : Nd} {ω : Om} {q : Sph} (hq : q ∈ T.ch (l ++ κ) ω '' closure half)
    (hb : q ∈ bdy) : q ∈ T.ch κ ω '' bdy := by
  obtain ⟨x, hx, rfl⟩ := hq
  rw [congrFun (sub_ch T κ ω l) x] at hb ⊢
  have h1 := maps_cl ((sub_ok h κ).gd l (sb κ ω)) hx
  exact mem_image_of_mem _ (bdy_of h1 fun h2 => bdy_off hb ((h.gd κ ω).maps h2))

section
variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < lm4)

theorem nl0 : ¬ (Xd δ h0 h1).Leaf ⟨.P, 0⟩ := fun h => by
  have := lm4_pos
  rcases h.2 with e | e
  · have : (0 : ℝ) = -(2 * lm4) := e; linarith
  · have : (0 : ℝ) = 2 * lm4 := e; linarith

theorem nl1 (k : Kd) : ¬ (Xd δ h0 h1).Leaf ⟨k, -δ⟩ := fun h => by
  have := lm4_pos
  rcases h.2 with e | e
  · have : -δ = -(2 * lm4) := e; linarith
  · have : -δ = 2 * lm4 := e; linarith

theorem v1d : (Xd δ h0 h1).v1 (-δ) = -(2 * lm4) := by
  show hd δ (-δ) - lm4 = _; rw [hd1 h0]; ring
theorem v2d : (Xd δ h0 h1).v2 (-δ) = 0 := by
  show hd δ (-δ) + lm4 = _; rw [hd1 h0]; ring

/-- The nodes before the value `0`. -/
def N0 (τ : Nd → Ty) : Set Nd := {κ | τ κ ≠ ⟨.P, 0⟩}

theorem tl_N0 {τ : Nd → Ty} (hT : Typed T (Xd δ h0 h1) τ 0) (hr : τ [] = ⟨.P, -δ⟩) : ∀ {ν : Nd},
    Tr.tl (N0 τ) ν → τ ν = ⟨.P, 0⟩ ∨ (∃ k, τ ν = ⟨k, -δ⟩) ∨ τ ν = ⟨.P, -(2 * lm4)⟩
  | [], _ => Or.inr (Or.inl ⟨_, hr⟩)
  | i :: ν, hν => by
    have hx := hT.nx ν (Nat.zero_le _) i
    rcases tl_N0 hT hr hν.1 with e | ⟨k, e⟩ | e
    · exact absurd e hν.2
    · have e2 : (Xd δ h0 h1).nx (τ ν) i.1 = (Xd δ h0 h1).stp (τ ν) i.1 := by
        rw [e]; exact ite_eq_right (nl1 h0 h1 k)
      rw [e2, e] at hx
      rw [hx]
      generalize i.1 = s
      have v1 := v1d h0 h1
      have v2 := v2d h0 h1
      rcases k <;> rcases s <;> simp only [Ps.stp, v1, v2] <;>
        first
        | exact Or.inl trivial
        | exact Or.inr (Or.inr trivial)
        | exact Or.inl rfl
        | exact Or.inr (Or.inr rfl)
        | exact Or.inr (Or.inl ⟨_, rfl⟩)
    · have e2 : (Xd δ h0 h1).nx (τ ν) i.1 = τ ν := by
        rw [e]; exact ite_eq_left ⟨rfl, Or.inl rfl⟩
      rw [hx, e2]; exact Or.inr (Or.inr e)

/-- **The touching probability below the constant value `-δ`.** -/
theorem touch_const {τ : Nd → Ty} (hT : Typed T (Xd δ h0 h1) τ 0) (h : T.Ok B)
    (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) (hr : τ [] = ⟨.P, -δ⟩) {z : ℂ} (hz : z ∈ H)
    (v : ℝ) : T.P {ω | Ev (T.rg (Typed.Nf (Xd δ h0 h1) τ 0) ω) (T.vf (Typed.Nf (Xd δ h0 h1) τ 0) ω) z v bdy} ≤
      ENNReal.ofReal (δ / (2 * lm4)) := by
  have hP := h.prob
  have hl := lm4_pos
  set p := Xd δ h0 h1 with hp
  have hpa : p.a = 2 * lm4 := rfl
  have hpb : p.b = 2 * lm4 := rfl
  set N := Typed.Nf p τ 0 with hNN
  set U := {ω | Ev (T.rg N ω) (T.vf N ω) z (2 * lm4) univ} with hU
  let W : Nd → Set Om := fun κ => {ω | T.bd (N0 τ) ω κ ∧ z ∈ V (T.ch κ ω)}
  have hW : ∀ κ, (Tr.tl (N0 τ) κ ∧ κ ∉ N0 τ) → W κ = {ω | T.on z κ ω ∧ ω ∈ (univ : Set Om)} := fun κ hκ => by
    ext ω; exact ⟨fun h => ⟨⟨h.1.2, h.2⟩, mem_univ _⟩, fun h => ⟨⟨hκ, h.1.1⟩, h.1.2⟩⟩
  have hW' : ∀ κ, ¬ (Tr.tl (N0 τ) κ ∧ κ ∉ N0 τ) → W κ = ∅ := fun κ hκ =>
    eq_empty_of_forall_notMem fun ω h => hκ h.1.1
  have hWm : ∀ κ, MeasurableSet (W κ) := fun κ => by
    by_cases hκ : Tr.tl (N0 τ) κ ∧ κ ∉ N0 τ
    · rw [hW κ hκ]; exact (h.mon z κ).inter MeasurableSet.univ
    · rw [hW' κ hκ]; exact MeasurableSet.empty
  have hWd : Pairwise fun κ κ' => Disjoint (W κ) (W κ') := fun κ κ' hne =>
    disjoint_left.2 fun ω h1 h2 => hne (h.bd_eq h1.1 h2.1 h1.2 h2.2)
  -- below the value `0` the upper value has the probability `1/2`
  have hhalf : ∀ κ, T.P (U ∩ W κ) ≤ ENNReal.ofReal (1 / 2) * T.P (W κ) := fun κ => by
    by_cases hκ : Tr.tl (N0 τ) κ ∧ κ ∉ N0 τ
    swap
    · rw [hW' κ hκ]; simp
    have hκ0 : τ κ = ⟨.P, 0⟩ := not_not.1 hκ.2
    rw [hW κ hκ]
    have hsp := (sub_ok h κ).prob
    refine le_trans (measure_mono ?_) (sub_le h (cut N κ) κ z (2 * lm4) isClosed_univ univ_nonempty
      MeasurableSet.univ (fun _ => Iff.rfl) (q := ENNReal.ofReal (1 / 2)) fun ω hω _ => ?_)
    · rintro ω ⟨h2, h3, -⟩
      obtain ⟨ν, hν, hzν, hv, hK⟩ := (Ev_iff h).1 h2
      obtain ⟨l, rfl⟩ := leaf_ext hT h hν hzν h3 (by rw [hκ0]; exact nl0 h0 h1)
      have := Ev_down h hν hzν hv hK (K' := univ) fun _ _ _ => mem_univ _
      exact ⟨⟨this.1, mem_univ _⟩, this.2⟩
    · have h5 := (hT.sub (Nat.zero_le κ.length)).prob_up (sub_ok h κ) (y := 0)
        (show T.vl κ = (0, 0) by rw [hT.vl κ (Nat.zero_le _), hκ0]; rfl) (iv_mem hω.2).1
      rw [hNN, cut_nf (Nat.zero_le _), ← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (le_of_eq (h5.trans ?_))
      rw [hpa, hpb, div_eq_iff (by linarith)]; ring
  -- the upper value is reached only through the value `0`
  have hsubU : U ⊆ ⋃ κ, U ∩ W κ := fun ω hω => by
    obtain ⟨ν, hν, hzν, hv, -⟩ := (Ev_iff h).1 hω
    rcases P25.Typed.first h (A := N0 τ) (⟨hν.2, hzν⟩ : T.on z ν ω) with h2 | ⟨κ, h2, h3⟩
    · have hlf := Typed.mem_nf.1 hν.1.2
      rw [hT.vl_leaf hlf] at hv
      rcases tl_N0 h0 h1 hT hr h2 with e | ⟨k, e⟩ | e <;> rw [e] at hv <;> simp only at hv <;> linarith
    · exact mem_iUnion.2 ⟨κ, hω, h2, h3⟩
  have hsum : T.P U ≤ ENNReal.ofReal (1 / 2) * T.P (⋃ κ, W κ) := by
    refine (measure_mono hsubU).trans ((measure_iUnion_le _).trans ?_)
    rw [measure_iUnion hWd hWm, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hhalf
  have hUp : T.P.real U = (-δ + 2 * lm4) / (2 * lm4 + 2 * lm4) := by
    have h5 := hT.prob_up h (y := -δ)
      (show T.vl [] = (-δ, -δ) by rw [hT.vl [] (Nat.zero_le _), hr]; rfl) hz
    exact h5
  have hWr : 1 - δ / (2 * lm4) ≤ T.P.real (⋃ κ, W κ) := by
    have h5 := ENNReal.toReal_mono (by finiteness) hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h5
    change T.P.real U ≤ 1 / 2 * T.P.real (⋃ κ, W κ) at h5
    rw [hUp] at h5
    have : (-δ + 2 * lm4) / (2 * lm4 + 2 * lm4) = 1 / 2 * (1 - δ / (2 * lm4)) := by field_simp; ring
    rw [this] at h5; linarith
  -- a touching cell does not lie below the value `0`
  have hae : ∀ᵐ ω ∂T.P, ω ∈ {ω | Ev (T.rg N ω) (T.vf N ω) z v bdy} → ω ∈ (⋃ κ, W κ)ᶜ := by
    filter_upwards [ae_zero hT h hN hpa hpb z] with ω h2 h3 h4
    obtain ⟨κ, hκ⟩ := mem_iUnion.1 h4
    obtain ⟨ν, hν, hzν, hv, q, hq, hqb⟩ := (Ev_iff h).1 h3
    have hκ0 : τ κ = ⟨.P, 0⟩ := not_not.1 hκ.1.1.2
    obtain ⟨l, rfl⟩ := leaf_ext hT h hν hzν ⟨hκ.1.2, hκ.2⟩ (by rw [hκ0]; exact nl0 h0 h1)
    exact disjoint_left.1 (h2 κ hκ0 l hν hzν) hq (bdy_pull h hq hqb)
  refine (measure_mono_ae hae).trans ?_
  rw [← ofReal_measureReal, probReal_compl_eq_one_sub (MeasurableSet.iUnion hWm)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end
end CriticalFK.P201
