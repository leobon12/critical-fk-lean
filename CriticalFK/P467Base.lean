import CriticalFK.P467Step

/-! P467, part 20: the first level (the trunk, C1), all levels, and the tree of `S44DefsNest` as the tree of `P467Tree`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

theorem node_zero (s : Side) (ψ : HField) : nodeLine s 0 ψ = S44.line ψ := by simp [nodeLine]
theorem mb_one (s : Side) (k : ℕ) (x : Duo) : mb s [k] x = row s s.opp (x, S44.line x.2) k := by
  rw [← node_zero s]; simp [mb]

theorem act_one {j : Ix} (h : Act 1 j) : ∃ s k, j = (s, true, [k]) := by
  obtain ⟨s, b, σ⟩ := j
  cases b
  · simp only [Act, Bool.false_eq_true, ite_false] at h
    exact absurd (List.length_eq_zero_iff.1 (by omega)) h.1
  · simp only [Act, ite_true] at h
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 h
    exact ⟨s, k, rfl⟩

/-- The data of the level 1 from the lengths of the pieces of the trunk. -/
def p0 (l : Side → Lns) : Ix → LP := fun j =>
  if j.2.1 then (if j.2.2 = [] then some (0, ((totL .left (l .left)).toReal, (totL .right (l .right)).toReal)) else if j.2.2.length = 1 then l j.1 (j.2.2.headD 0) else none) else none

theorem measurable_p0 : Measurable p0 := measurable_pi_iff.2 fun j => by
  unfold p0
  by_cases h : j.2.1 = true
  · simp only [h, ite_true]
    by_cases h1 : j.2.2 = []
    · simp only [h1, ite_true]
      exact measurable_some.comp (measurable_const.prodMk ((((measurable_totL .left).comp (measurable_pi_apply _)).ennreal_toReal).prodMk
        ((measurable_totL .right).comp (measurable_pi_apply _)).ennreal_toReal))
    · simp only [h1, ite_false]
      by_cases h2 : j.2.2.length = 1
      · simp only [h2, ite_true]; exact (measurable_pi_apply _).comp (measurable_pi_apply _)
      · simp only [h2, ite_false]; exact measurable_const
  · simp only [h]; exact measurable_const

theorem p0_eq (c1 : CriticalFK.S41.C1) : ∀ᵐ x ∂duoLaw, DD 1 x = p0 (l1 S44.line Side.opp x) := by
  filter_upwards [root_ok c1 .left, root_ok c1 .right] with x h1 h2
  have e1 := h1.tot.1 .left
  have e2 := h2.tot.1 .right
  rw [node_zero] at e1 e2
  funext j
  obtain ⟨s, b, σ⟩ := j
  cases b
  · have : ¬ Vis 1 (s, false, σ) := fun h => by
      simp only [Vis, Bool.false_eq_true, ite_false] at h
      exact absurd (List.length_eq_zero_iff.1 (by omega)) h.1
    unfold DD p0; rw [ite_eq_right this]; simp
  · match σ with
    | [] =>
      have : Vis 1 (s, true, []) := by simp [Vis]
      unfold DD p0; rw [ite_eq_left this]
      have e3 : totL .left (l1 S44.line Side.opp x .left) = len 2 .left x.1 := e1
      have e4 : totL .right (l1 S44.line Side.opp x .right) = len 2 .right x.1 := e2
      simp only [ite_true]
      rw [e3, e4]; rfl
    | [k] =>
      have : Vis 1 (s, true, [k]) := by simp [Vis]
      unfold DD p0; rw [ite_eq_left this]
      show (mv0 (s, true, [k]) x).map _ = _
      have : mv0 (s, true, [k]) x = row s s.opp (x, S44.line x.2) k := mb_one s k x
      rw [this]
      simp only [ite_true, List.length_singleton, List.headD_cons]
      rfl
    | a :: b :: σ =>
      have : ¬ Vis 1 (s, true, a :: b :: σ) := by simp [Vis]
      unfold DD p0; rw [ite_eq_right this]; simp

theorem root_ci (c1 : CriticalFK.S41.C1) : CI duoLaw (DD 1) (fun j : {j // Act 1 j} => RR j.1) fun j => ks j.1 := by
  have h := (root_cut c1).ci
  let φ : {j // Act 1 j} → Side × ℕ := fun j => (j.1.1, j.1.2.2.headD 0)
  have hφ : Function.Injective φ := fun i j e => by
    obtain ⟨s, k, hi⟩ := act_one i.2
    obtain ⟨s', k', hj⟩ := act_one j.2
    have e1 : (i.1.1, i.1.2.2.headD 0) = (j.1.1, j.1.2.2.headD 0) := e
    rw [hi, hj] at e1
    refine Subtype.ext ?_
    rw [hi, hj]
    simpa using e1
  have h1 := h.sub hφ measurable_p0 (κ' := fun j => ks j.1) fun j => Eventually.of_forall fun x => by
    obtain ⟨⟨s, b, σ⟩, hj⟩ := j
    obtain ⟨s', k, e⟩ := act_one hj
    cases e
    simp [φ, ks, p0, Wt, St]
  refine h1.congr (p0_eq c1) fun j => Eventually.of_forall fun x => ?_
  obtain ⟨⟨s, b, σ⟩, hj⟩ := j
  obtain ⟨s', k, e⟩ := act_one hj
  cases e
  show (mb s [k] x).map Prod.snd = _
  rw [mb_one]; rfl

theorem root_av (c1 : CriticalFK.S41.C1) (j : Ix) (hj : Act 1 j) (N : Set (ℝ × ℝ)) (hN : MeasurableSet N) (h0 : rho (Wt j) N = 0) :
    ∀ᵐ x ∂duoLaw, ∀ y, RR j x = some y → sideLens 2 y.1 ∉ N := by
  obtain ⟨s, k, rfl⟩ := act_one hj
  filter_upwards [root_sides c1 s.opp hN h0, root_ok c1 s] with x h1 h2 y hy
  have e : (mb s [k] x).map Prod.snd = some y := hy
  rw [mb_one] at e
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
  have a := (h1 s).2.2 k
  have g := h2.gc
  rw [node_zero] at g
  have d := row_can g (h1 s).1 k
  rw [hv] at d
  rw [← d] at a
  exact a

theorem root_lev (c1 : CriticalFK.S41.C1) : Lev duoLaw 1 := ⟨root_ci c1, root_av c1⟩

/-! ## A finite measure -/

instance : IsProbabilityMeasure (gffLaw hWin fun _ => 0) := by rw [← const_law]; infer_instance

theorem exists_w : ∃ w : ℝ × ℝ → ℝ≥0∞, Measurable w ∧ (∀ p, w p ≠ 0 ∧ w p ≠ ⊤) ∧ ∫⁻ x, w (sideLens 2 x.1) ∂duoLaw < ⊤ := by
  have h2 : W23 2 := Or.inl rfl
  have := sigma_rho h2
  obtain ⟨g, h1, hm, h3⟩ := exists_pos_lintegral_lt_of_sigmaFinite (rho 2) one_ne_zero
  have mg : Measurable fun p => (g p : ℝ≥0∞) := hm.coe_nnreal_ennreal
  refine ⟨fun p => g p, mg, fun p => ⟨(ENNReal.coe_pos.2 (h1 p)).ne', ENNReal.coe_ne_top⟩, ?_⟩
  have m1 : Measurable fun x : Duo => (g (sideLens 2 x.1) : ℝ≥0∞) := mg.comp (measurable_sl.comp measurable_fst)
  have e : ∫⁻ x, (g (sideLens 2 x.1) : ℝ≥0∞) ∂duoLaw = ∫⁻ p, (g p : ℝ≥0∞) ∂rho 2 := by
    unfold duoLaw
    rw [lintegral_prod _ m1.aemeasurable, ← map_sl h2, lintegral_map mg measurable_sl]
    simp
  rw [e]; exact h3.trans ENNReal.one_lt_top

/-- The weight as a function of the data. -/
def wl (w : ℝ × ℝ → ℝ≥0∞) (l : Ix → LP) : ℝ≥0∞ := (l (.left, true, [])).elim 0 fun q => w q.2
theorem measurable_wl {w : ℝ × ℝ → ℝ≥0∞} (hw : Measurable w) : Measurable (wl w) :=
  meas_elim (o := fun l : Ix → LP => l (.left, true, [])) (c := fun _ => 0) (f := fun q => w q.1.2) (measurable_pi_apply _) measurable_const (hw.comp measurable_fst.snd)
theorem wl_DD (w : ℝ × ℝ → ℝ≥0∞) (n : ℕ) (x : Duo) : wl w (DD n x) = w (sideLens 2 x.1) := by
  have : Vis n (.left, true, []) := by simp [Vis]
  unfold wl DD; rw [ite_eq_left this]; rfl

/-- **All levels.** -/
theorem levs (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) {n : ℕ} (hn : n ≠ 0) : Lev duoLaw n := by
  obtain ⟨w, mw, hw, hf⟩ := exists_w
  let f : Duo → ℝ≥0∞ := fun x => w (sideLens 2 x.1)
  have mf : Measurable f := mw.comp (measurable_sl.comp measurable_fst)
  let μ := duoLaw.withDensity f
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity hf.ne
  have key : ∀ m, 1 ≤ m → Lev μ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h := root_lev c1
      constructor
      · have h1 := CI.weight (measurable_wl mw) (measurable_DD 1) (fun j : {j // Act _ j} => measurable_RR j.1) (fun j => measurable_ks j.1) h.ci
        simpa only [wl_DD] using h1
      · exact fun j hj N hN h0 => (withDensity_absolutelyContinuous _ _).ae_le (h.av j hj N hN h0)
    | succ m hm ih => exact ih.step c2 (by omega)
  have h := key n (Nat.one_le_iff_ne_zero.2 hn)
  constructor
  · have h1 := CI.weight (w := fun l => (wl w l)⁻¹) (measurable_wl mw).inv (measurable_DD n) (fun j : {j // Act _ j} => measurable_RR j.1) (fun j => measurable_ks j.1) h.ci
    simp only [wl_DD] at h1
    have e : μ.withDensity (fun x => (w (sideLens 2 x.1))⁻¹) = duoLaw :=
      withDensity_inv_same mf (Eventually.of_forall fun x => (hw _).1) (Eventually.of_forall fun x => (hw _).2)
    rwa [e] at h1
  · exact fun j hj N hN h0 => (withDensity_absolutelyContinuous' mf.aemeasurable (Eventually.of_forall fun x => (hw _).1)).ae_le (h.av j hj N hN h0)

/-! ## The two trees -/

/-- All beads are good. -/
theorem tree_ok (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) : ∀ᵐ x ∂duoLaw, ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2 := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ?_
  by_cases h : σ.length = 0
  · obtain rfl := List.length_eq_zero_iff.1 h
    filter_upwards [root_ok c1 s] with x hx v hv
    have : v = (0, x) := (Option.some_injective _ hv).symm
    subst this; exact hx
  · have hj : Act σ.length (s, true, σ) := by simp [Act]
    have hp : ∀ᵐ y ∂LB (s, true, σ), NodeOK s σ.length y := node_ok c2 s h
    filter_upwards [(levs c1 c2 h).transfer hj hp] with x hx v hv
    refine hx v.2 ?_
    show (mb s σ x).map Prod.snd = _
    rw [hv]; rfl

variable {x : Duo}

def nd (v : Node) : ℝ × Duo := (v.label, v.duo)

theorem bead_mb (h : ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2) (s : Side) : ∀ σ, (bead s x σ).map nd = mb s σ x
  | [] => rfl
  | k :: σ => by
    have ih := bead_mb h s σ
    show ((bead s x σ).bind _).map nd = (mb s σ x).bind _
    cases hb : bead s x σ with
    | none => rw [hb] at ih; rw [← ih]; rfl
    | some v =>
      rw [hb] at ih
      have hv : NodeOK s σ.length v.duo := h s σ (nd v) ih.symm
      rw [← ih]
      exact hv.piece _ k

theorem cell_mc (h : ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) : (cell s x σ).map nd = mc s σ x := by
  have ih := bead_mb h s σ
  unfold cell mc
  rw [ite_eq_right hσ]
  cases hb : bead s x σ with
  | none => rw [hb] at ih; rw [← ih]; rfl
  | some v =>
    rw [hb] at ih
    have hv : NodeOK s σ.length v.duo := h s σ (nd v) ih.symm
    rw [← ih]
    have hn : σ.length ≠ 0 := fun e => hσ (List.length_eq_zero_iff.1 e)
    have h0 : (v.piece s s.opp (nodeLine s σ.length v.duo.2) 0).isSome := (hv.isSome s 0).2 ((hv.one hn 0).2 rfl)
    have H : ∃ k, (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome := ⟨0, h0⟩
    show (if H : ∃ k, (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome then v.piece s s.opp (nodeLine s σ.length v.duo.2) (Nat.find H) else none).map nd = _
    rw [dite_eq_left H, (Nat.find_eq_zero H).2 h0]
    exact hv.piece s 0

end CriticalFK.P467
