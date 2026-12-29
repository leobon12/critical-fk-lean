import CriticalFK.P201Area
import CriticalFK.P201Small
import CriticalFK.P201Far

/-! P201: events below the nodes of an antichain; large final cells below the nodes with a constant value. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed
open CriticalFK.P25.Tr (rs)

variable {T : Tr} {τ : Nd → Ty} {B : ℝ}

/-- The area of a node. -/
def ar (T : Tr) (ν : Nd) (ω : Om) : ℝ≥0∞ := if ω ∈ T.ex ν then mu0 (V (T.ch ν ω)) else 0

theorem meas_ar (h : T.Ok B) (ν : Nd) : Measurable (ar T ν) := by
  have hf := mu0_fin
  have e : ar T ν = fun ω => mu0 (T.rg ({ν}ᶜ : Set Nd) ω) := by
    funext ω
    have htl : ∀ κ : Nd, κ.length ≤ ν.length → Tr.tl ({ν}ᶜ : Set Nd) κ := by
      intro κ
      induction κ with
      | nil => exact fun _ => trivial
      | cons i κ ih =>
        intro hl
        simp only [List.length_cons] at hl
        exact ⟨ih (by omega), fun e => by rw [show κ = ν from e] at hl; omega⟩
    have hbd : ∀ κ, T.bd ({ν}ᶜ : Set Nd) ω κ ↔ κ = ν ∧ ω ∈ T.ex ν := fun κ => by
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩
        have : κ = ν := by simpa using h1
        subst this; exact ⟨rfl, h2⟩
      · rintro ⟨rfl, h2⟩
        exact ⟨⟨htl _ le_rfl, by simp⟩, h2⟩
    unfold ar
    split_ifs with hω
    · congr 1
      ext z
      simp only [Tr.rg, mem_iUnion, hbd]
      exact ⟨fun hz => ⟨ν, ⟨rfl, hω⟩, hz⟩, by rintro ⟨κ, ⟨rfl, -⟩, hz⟩; exact hz⟩
    · have : T.rg ({ν}ᶜ : Set Nd) ω = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        simp only [Tr.rg, mem_iUnion, hbd] at hz
        obtain ⟨κ, ⟨-, h2⟩, -⟩ := hz
        exact hω h2
      rw [this, measure_empty]
  rw [e]
  exact measurable_measure_prodMk_left (ν := mu0) (h.meas_rg _)

/-- **An event below a node**, with a probability bounded by the area of the node. -/
theorem node_int (h : T.Ok B) (ν : Nd) {M : Set (Om × Om)} (hM : MeasurableSet M) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hb : ∀ ω ∈ T.ex ν, (sub T ν).P {ω' | (ω, ω') ∈ M} ≤ c * mu0 (V (T.ch ν ω))) :
    T.P {ω | ω ∈ T.ex ν ∧ (rs ν.length ω, sb ν ω) ∈ M} ≤ c * ∫⁻ ω, ar T ν ω ∂T.P := by
  have hE : MeasurableSet ({q : Om × Om | q.1 ∈ T.ex ν} ∩ M) := (measurable_fst (h.mex ν)).inter hM
  have e : {ω | ω ∈ T.ex ν ∧ (rs ν.length ω, sb ν ω) ∈ M} =
      {ω | (rs ν.length ω, sb ν ω) ∈ {q : Om × Om | q.1 ∈ T.ex ν} ∩ M} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, rs_ex T ω ν _ le_rfl]
  rw [e, sub_int h ν hE, ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun ω => ?_
  unfold ar
  by_cases hω : ω ∈ T.ex ν
  · have hr : rs ν.length ω ∈ T.ex ν := (rs_ex T ω ν _ le_rfl).2 hω
    rw [ite_eq_left hω]
    refine (measure_mono fun ω' hω' => hω'.2).trans ((hb _ hr).trans ?_)
    rw [rs_ch T ω ν _ le_rfl]
  · have hr : rs ν.length ω ∉ T.ex ν := fun h1 => hω ((rs_ex T ω ν _ le_rfl).1 h1)
    have : {ω' | (rs ν.length ω, ω') ∈ {q : Om × Om | q.1 ∈ T.ex ν} ∩ M} = ∅ :=
      eq_empty_of_forall_notMem fun ω' hω' => hr hω'.1
    rw [this, measure_empty]; exact zero_le

/-- **Events below the nodes of an antichain.** -/
theorem anti_int {p : Ps} (hT : Typed T p τ 0) (h : T.Ok B) {K : Set Nd} {n : ℕ} (hK : ∀ ν ∈ K, ¬ p.Leaf (τ ν) ∧ n ≤ ν.length)
    (hA : ∀ ν ∈ K, ∀ l : Nd, l ≠ [] → l ++ ν ∉ K) {E : Nd → Set Om} {c : ℝ≥0∞}
    (hE : ∀ ν ∈ K, T.P (E ν) ≤ c * ∫⁻ ω, ar T ν ω ∂T.P) :
    T.P {ω | ∃ ν ∈ K, ω ∈ E ν} ≤ c * ∫⁻ ω, mu0 (Un T p τ n ω) ∂T.P := by
  have e : {ω | ∃ ν ∈ K, ω ∈ E ν} = ⋃ ν : K, E ν := by ext ω; simp
  rw [e]
  calc _ ≤ ∑' ν : K, T.P (E ν) := measure_iUnion_le _
    _ ≤ ∑' ν : K, c * ∫⁻ ω, ar T ν ω ∂T.P := ENNReal.tsum_le_tsum fun ν => hE ν.1 ν.2
    _ = c * ∫⁻ ω, ∑' ν : K, ar T ν ω ∂T.P := by
      rw [ENNReal.tsum_mul_left, lintegral_tsum fun ν => (meas_ar h _).aemeasurable]
    _ ≤ _ := by
      refine mul_le_mul' le_rfl (lintegral_mono fun ω => ?_)
      refine le_trans (le_of_eq ?_) (anti_sum hT h hK hA ω)
      rw [tsum_subtype K fun ν => ar T ν ω]
      refine tsum_congr fun ν => ?_
      by_cases h1 : ν ∈ K <;> by_cases h2 : ω ∈ T.ex ν <;> simp [ar, h1, h2]

/-- A final cell with a large image below the node. -/
def Big (T : Tr) (p : Ps) (τ : Nd → Ty) (r : ℝ) (ω : Om) (ν : Nd) : Prop :=
  ∃ l : Nd, T.bd (Typed.Nf p τ 0) ω (l ++ ν) ∧ ∃ z ∈ V (T.ch (l ++ ν) ω), ∃ z' ∈ V (T.ch (l ++ ν) ω), r ≤ ‖F0 z - F0 z'‖

variable {α C : ℝ}

/-- **Large cells below a node with a constant value.** -/
theorem big_le (hE : Est α C) (hT : Typed T Xs τ 0) (h : T.Ok B)
    (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) {ν : Nd} (hk : (τ ν).k = .P) (hl : ¬ Xs.Leaf (τ ν))
    {ρ : ℝ} (hρ : 0 < ρ) :
    T.P {ω | ω ∈ T.ex ν ∧ Big T Xs τ ρ ω ν} ≤ ENNReal.ofReal (9 * Kc α C / (ρ / 2) ^ 2) * ∫⁻ ω, ar T ν ω ∂T.P := by
  have hs' := sub_ok h ν
  have hT' := hT.sub (Nat.zero_le ν.length)
  set y := (τ ν).x with hy
  have hyX : y ∈ Xs.X := (hT.vt ν (Nat.zero_le _)).nonleaf hl
  have hx0 : (sub T ν).x0 = (y, y) := by
    show T.vl ν = _
    rw [hT.vl ν (Nat.zero_le _)]
    have key : ∀ t : Ty, t.k = .P → Xs.yl t = (t.x, t.x) := fun ⟨k, x⟩ h => by
      obtain rfl : k = .P := h
      rfl
    exact key _ hk
  have hR := hT'.rgn' hs' hx0 fun κ => hN _
  have hP' := hs'.prob
  set D : Om → Set ℂ := (sub T ν).rg (Typed.Nf Xs (fun κ => τ (κ ++ ν)) 0) with hD
  obtain ⟨s, hs, -⟩ := exists_dq I_mem_H
  have hFm : ∀ z ∈ H, Measurable fun ω => Fn (T.ch ν ω) z := fun z hz => by
    have : (fun ω => Fn (T.ch ν ω) z) = fun ω => cayley (T.ch ν ω (IGBlueprint.pt z)) := by
      funext ω; exact Fn_eq (h.gd ν ω) hz
    rw [this]; exact MoT.S26TR7.measurable_cayley.comp (h.mch ν z hz)
  set M : Set (Om × Om) := ⋃ (i : ℕ) (j : ℕ), (Prod.snd ⁻¹' {ω' | s j ∈ connectedComponentIn (D ω') (s i)} ∩
    Prod.fst ⁻¹' {ω | ρ / 2 < ‖Fn (T.ch ν ω) (s i) - Fn (T.ch ν ω) (s j)‖}) with hMd
  have hM : MeasurableSet M := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (measurable_snd (meas_same hR (hs.mem i) (hs.mem j))).inter (measurable_fst
      (measurableSet_lt measurable_const ((hFm _ (hs.mem i)).sub (hFm _ (hs.mem j))).norm))
  refine le_trans (measure_mono ?_) (node_int h ν hM ENNReal.ofReal_ne_top fun ω _ => ?_)
  · rintro ω ⟨hex, l, hbd, z, hz, z', hz', hr⟩
    refine ⟨hex, ?_⟩
    have hG := h.gd ν ω
    have h1 := V_sub h ⟨hbd.2, hz⟩
    have h2 := V_sub h ⟨hbd.2, hz'⟩
    have hbd' := cut_bd hbd
    rw [cut_nf (Nat.zero_le _)] at hbd'
    have e1 : ∀ {z : ℂ}, z ∈ V (T.ch (l ++ ν) ω) → Fn (T.ch ν ω) (iv (T.ch ν ω) z) = F0 z := fun {z} hz => by
      unfold Fn; rw [(iv_mem (on_sub h ⟨hbd.2, hz⟩ : T.on z ν ω).2).2]
    have hW := (hs'.gd l (sb ν ω)).V_open
    have hWH := (hs'.gd l (sb ν ω)).V_sub
    have hc : ContinuousOn (Fn (T.ch ν ω)) H := (Fn_diff hG).continuousOn
    -- two points of the dense sequence
    have near : ∀ {z : ℂ}, z ∈ V (T.ch (l ++ ν) ω) → ∃ i, s i ∈ V ((sub T ν).ch l (sb ν ω)) ∧
        ‖Fn (T.ch ν ω) (s i) - F0 z‖ < ρ / 4 := fun {z} hz => by
      have hw := V_sub h ⟨hbd.2, hz⟩
      have hO : IsOpen (H ∩ {w | ‖Fn (T.ch ν ω) w - F0 z‖ < ρ / 4}) :=
        ((hc.sub continuousOn_const).norm).isOpen_inter_preimage QuantumZipper.isOpen_H isOpen_Iio
      obtain ⟨i, hi⟩ := hs.dense (V ((sub T ν).ch l (sb ν ω)) ∩ (H ∩ {w | ‖Fn (T.ch ν ω) w - F0 z‖ < ρ / 4}))
        (hW.inter hO) (inter_subset_left.trans hWH)
        ⟨_, hw, hWH hw, by show ‖_ - _‖ < _; rw [e1 hz, sub_self, norm_zero]; linarith⟩
      exact ⟨i, hi.1, hi.2.2⟩
    obtain ⟨i, i1, i2⟩ := near hz
    obtain ⟨j, j1, j2⟩ := near hz'
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ?_, ?_⟩⟩
    · show s j ∈ connectedComponentIn (D (sb ν ω)) (s i)
      rw [cc_rg hs' hbd' i1]; exact j1
    · show ρ / 2 < ‖Fn (T.ch ν (rs ν.length ω)) (s i) - Fn (T.ch ν (rs ν.length ω)) (s j)‖
      rw [rs_ch T ω ν _ le_rfl]
      have e : F0 z - F0 z' = -(Fn (T.ch ν ω) (s i) - F0 z) + (Fn (T.ch ν ω) (s i) - Fn (T.ch ν ω) (s j)) +
        (Fn (T.ch ν ω) (s j) - F0 z') := by ring
      rw [e] at hr
      have n1 := norm_add_le (-(Fn (T.ch ν ω) (s i) - F0 z) + (Fn (T.ch ν ω) (s i) - Fn (T.ch ν ω) (s j)))
        (Fn (T.ch ν ω) (s j) - F0 z')
      have n2 := norm_add_le (-(Fn (T.ch ν ω) (s i) - F0 z)) (Fn (T.ch ν ω) (s i) - Fn (T.ch ν ω) (s j))
      rw [norm_neg] at n2
      linarith
  · have hG := h.gd ν ω
    rw [← Fn_area hG]
    refine le_trans (measure_mono fun ω' hω' => ?_)
      (prob_lg hE hyX hR (Fn_diff hG) (Fn_inj hG) (by positivity : 0 < ρ / 2))
    obtain ⟨i, hω'⟩ := mem_iUnion.1 hω'
    obtain ⟨j, h1, h2⟩ := mem_iUnion.1 hω'
    exact ⟨s i, connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩, s j, h1, le_of_lt h2⟩

end CriticalFK.P201
