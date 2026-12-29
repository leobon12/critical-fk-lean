import CriticalFK.P114Run
import CriticalFK.P114Labels

/-! P114: **an untouched prefix is inherited.** Deterministic, for one run and any two times: the
field of the first state is good (`Fine`), the boundary measure of the second is not zero. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Cht Marks)
open P104 (Fine LM)
open P88 (conf_cayley)

variable {γ : ℝ} {d : MarkedD} {g : Geometry}

/-- The half-plane field of a state. -/
def kf (γ : ℝ) (c : Component S05.D) : HField := chg γ hWin Complex.log c.disk.1.1

theorem conf_tch (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) (s : ℝ≥0) :
    Conf (tch d g s) dWin dWin := by
  have h := tch_cht hd hg h0 s
  refine ⟨?_, ?_, ?_⟩ <;> rw [ball_disk]
  · exact h.diff
  · exact h.bij.injOn
  · exact fun z hz => comp_sub_ball hd hg s (h.bij.mapsTo hz)

theorem kf_state (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) (s : ℝ≥0) :
    kf γ (stateAt γ d g s) = chg γ hWin (tch d g s ∘ S04.cayley) (unitField γ d.1.1) := by
  have h1 : Conf S04.compactify quantumStrip dWin := conf_cayley.comp S06O2.conf_exp
  show chg γ hWin Complex.log (chg γ quantumStrip (tch d g s ∘ S04.compactify) (unitField γ d.1.1)) = _
  rw [chg_comp γ ((conf_tch hd hg h0 s).comp h1) S06P9.conf_log]
  refine S03S2.chg_congr' γ (fun z hz => ?_) _
  have hz0 : z ≠ 0 := fun k => by
    have : 0 < z.im := hz
    rw [k] at this; exact lt_irrefl _ this
  show tch d g s (S04.cayley (Complex.exp (Complex.log z))) = tch d g s (S04.cayley z)
  rw [Complex.exp_log hz0]

/-- The fields of two states. -/
theorem kf_rel (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) {s u : ℝ≥0} (hsu : s ≤ u) :
    kf γ (stateAt γ d g u) = chg γ hWin (lift (rel d g s u)) (kf γ (stateAt γ d g s)) := by
  obtain ⟨-, r2, r3, r4⟩ := rel_spec hd hg h0 hsu
  rw [kf_state hd hg h0, kf_state hd hg h0, chg_comp γ ((conf_tch hd hg h0 s).comp conf_cayley) (conf_lift r4)]
  refine S03S2.chg_congr' γ (fun z hz => ?_) _
  have h1 : ‖S04.cayley z‖ < 1 := P88.cayley_lt hz
  have h2 := mem_ball_zero_iff.1 (r2 _ (mem_ball_zero_iff.2 h1))
  show tch d g u (S04.cayley z) = tch d g s (S04.cayley (S04.uncayley (rel d g s u (S04.cayley z))))
  rw [P88.cayley_uncayley (P88.ne_one_of h2), r3 _ h1.le]

theorem boundary_eq (γ : ℝ) (d : MarkedD) (g : Geometry) (s : ℝ≥0) :
    (stateAt γ d g s).boundary = (S04.finiteVersion (LM γ (kf γ (stateAt γ d g s))) : Measure ℂ) := by
  show ((S04.diskState γ _).2.2 : Measure ℂ) = _
  rw [P91.lengthState_eq]; rfl

/-- The mass of the boundary. -/
def mass (c : Component S05.D) : ℝ := (c.boundary univ).toReal

instance finite_boundary (s : ℝ≥0) : IsFiniteMeasure (stateAt γ d g s).boundary := by
  rw [boundary_eq]; infer_instance

theorem prime_eq (s : ℝ≥0) (i : Bool) (q : ℝ) : (stateAt γ d g s).prime i q =
    lab (stateAt γ d g s).boundary (tgt d g s) (mass (stateAt γ d g s)) i q := rfl

/-- The boundary measure of a good state. -/
theorem fine_boundary (hγ : S04.Subcritical γ) {s : ℝ≥0} (H : Fine γ (kf γ (stateAt γ d g s))) :
    (stateAt γ d g s).boundary = LM γ (kf γ (stateAt γ d g s)) ∧ 0 < mass (stateAt γ d g s) ∧
      S04.CircleLength (stateAt γ d g s).boundary (mass (stateAt γ d g s)) := by
  have h1 := P104.LM_circle hγ H
  have := P91.CircleLength.finite h1.2
  have e : (stateAt γ d g s).boundary = LM γ (kf γ (stateAt γ d g s)) := by
    rw [boundary_eq, P91.finiteVersion_coe]
  unfold mass
  rw [e]; exact ⟨rfl, h1⟩

/-- A state with a boundary measure which is not zero. -/
theorem pos_boundary {s : ℝ≥0} (H : 0 < mass (stateAt γ d g s)) :
    (stateAt γ d g s).boundary = LM γ (kf γ (stateAt γ d g s)) ∧ S04.halfLength γ (kf γ (stateAt γ d g s)) ≠ 0 := by
  have hfin : IsFiniteMeasure (LM γ (kf γ (stateAt γ d g s))) := by
    by_contra k
    have : (stateAt γ d g s).boundary = 0 := by
      have k1 : S04.finiteVersion (LM γ (kf γ (stateAt γ d g s))) = 0 := dif_neg k
      rw [boundary_eq, k1]; rfl
    unfold mass at H; rw [this] at H; simp at H
  have e : (stateAt γ d g s).boundary = LM γ (kf γ (stateAt γ d g s)) := by
    rw [boundary_eq, P91.finiteVersion_coe]
  refine ⟨e, fun k => ?_⟩
  unfold mass at H; rw [e] at H; unfold P104.LM at H; rw [k] at H; simp at H

theorem LM_off (γ : ℝ) (k : HField) : LM γ k S04.boundaryCircleᶜ = 0 := by
  unfold P104.LM
  rw [Measure.map_apply P91.measurable_bd P91.measurableSet_circle.compl]
  convert measure_empty (μ := S04.halfLength γ k)
  exact eq_empty_of_forall_notMem fun x hx => hx (P91.bd_mem x)

theorem access_comp {A B φ : ℂ → ℂ} {O : Set ℂ} {a b x : ℂ} (h : Rel φ O a b) (hx : ‖x‖ = 1) (hO : φ x ∈ O)
    (hAB : ∀ x, ‖x‖ ≤ 1 → B x = A (φ x)) : primeAccess B x = primeAccess A (φ x) := by
  unfold primeAccess
  show Filter.map B (𝓝[Metric.ball 0 1] x) = Filter.map A (𝓝[Metric.ball 0 1] (φ x))
  rw [← h.access hx hO, Filter.map_map]
  refine Filter.map_congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using hAB z (mem_ball_zero_iff.1 hz).le

/-- **An untouched prefix has the same labels, accesses and measure later.** -/
theorem untouched (hγ : S04.Subcritical γ) (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) {s u : ℝ≥0}
    (hsu : s ≤ u) (HA : Fine γ (kf γ (stateAt γ d g s))) (HB : 0 < mass (stateAt γ d g u)) {h : ℝ} (hh : 0 < h)
    (hL : h < mass (stateAt γ d g s)) (i : Bool)
    (hdis : Disjoint ((stateAt γ d g s).prime i '' Icc 0 h) (closure (IGBlueprint.D ∩
      (stateAt γ d g s).chart ⁻¹' (parentTrace d g '' Ioc s u)))) :
    h < mass (stateAt γ d g u) ∧
    (∀ q ∈ Icc 0 h, rel d g s u ((stateAt γ d g u).prime i q) = (stateAt γ d g s).prime i q ∧
      (stateAt γ d g u).point i q = (stateAt γ d g s).point i q ∧
      primeAccess (stateAt γ d g u).chart ((stateAt γ d g u).prime i q) =
        primeAccess (stateAt γ d g s).chart ((stateAt γ d g s).prime i q)) ∧
    prefixMeasure (stateAt γ d g s) i h = prefixMeasure (stateAt γ d g u) i h := by
  set a := stateAt γ d g s with ha
  set b := stateAt γ d g u with hb
  obtain ⟨eA, mA, cA⟩ := fine_boundary hγ HA
  obtain ⟨eB, nB⟩ := pos_boundary HB
  have hta := (tgt_spec hd hg h0 s).1
  have htb := (tgt_spec hd hg h0 u).1
  have pa : ∀ q, a.prime i q = lab a.boundary (tgt d g s) (mass a) i q := prime_eq s i
  have pb : ∀ q, b.prime i q = lab b.boundary (tgt d g u) (mass b) i q := prime_eq u i
  have hcont : Continuous (a.prime i) := by
    have h1 := P91.label_cont mA cA hta
    refine h1.comp (g := S04.boundaryLabel a.boundary (tgt d g s)) (f := fun q : ℝ => (if i then q else -q) / mass a) ?_
    cases i <;> simp <;> fun_prop
  have na : ∀ q, ‖a.prime i q‖ = 1 := fun q => P91.label_mem _ hta _
  have nb : ∀ q, ‖b.prime i q‖ = 1 := fun q => P91.label_mem _ htb _
  obtain ⟨O, hCO, hR⟩ := run_rel hd hg h0 hsu (isCompact_Icc.image hcont)
    (isPreconnected_Icc.image _ hcont.continuousOn) (by rintro _ ⟨q, -, rfl⟩; exact na q)
    ⟨0, ⟨le_rfl, hh.le⟩, by rw [pa, lab_zero]⟩ hdis
  obtain ⟨-, -, r3, -⟩ := rel_spec hd hg h0 hsu
  have htr : Transports (rel d g s u) O a.boundary b.boundary := fun S hS h1 => by
    rw [eA, eB]
    exact transport hγ HA hR.conf hR.cont (kf_rel hd hg h0 hsu) nB hR.opn hR.circ hS h1
  obtain ⟨l1, l2⟩ := labels hR mA cA (by rw [eB]; exact LM_off _ _)
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm htr hh hL i fun q hq => by
      rw [← pa]; exact hCO (mem_image_of_mem _ hq)
  have key : ∀ q ∈ Icc 0 h, rel d g s u (b.prime i q) = a.prime i q := fun q hq => by rw [pa, pb]; exact l2 q hq
  refine ⟨l1, fun q hq => ⟨key q hq, ?_, ?_⟩, ?_⟩
  · show tch d g u (b.prime i q) = tch d g s (a.prime i q)
    rw [r3 _ (nb q).le, key q hq]
  · have := access_comp (A := tch d g s) (B := tch d g u) hR (nb q)
      (by rw [key q hq]; exact hCO (mem_image_of_mem _ hq)) r3
    rw [key q hq] at this
    exact this
  · refine prefix_map hR htr (tch_cht hd hg h0 s).cont r3 (isCompact_Icc.image hcont).isClosed hCO
      (by rintro _ ⟨q, -, rfl⟩; exact na q) (by rintro _ ⟨q, -, rfl⟩; exact nb q) ?_
    rw [image_image]; exact image_congr fun q hq => key q hq

end CriticalFK.P114
