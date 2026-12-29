import CriticalFK.P157Root
import CriticalFK.S08DefsCuts

/-! P485: an upper bound for the lengths of paths in a cell by lengths in its disk, and the diameter of a cell
(p. 66). Deterministic, except for the change of the proxy under scaling. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P485
open S04 S06 P129 P157

variable {D D' D'' : ℂ → ℂ → ℝ≥0∞} {f g : ℂ → ℂ} {k m : ℝ}

/-- Lengths in the image of `f` are bounded by weighted lengths, with the factor `k`. -/
def Rul (D D' : ℂ → ℂ → ℝ≥0∞) (f : ℂ → ℂ) (k : ℝ) : Prop :=
  ∀ q : InteriorPath (points dWin), length D (f ∘ q.1) 0 1 ≤
    weightedLength D' (fun z => ENNReal.ofReal (k * ‖deriv f z‖ ^ chargeWeight 2)) q.1

/-- Part of a path. -/
def part {U : Set ℂ} (p : InteriorPath U) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) : InteriorPath U :=
  ⟨⟨piece p.1 a b, by unfold piece; exact p.1.continuous.comp (by fun_prop)⟩, fun r hr => p.2 _ (by
    have := mul_nonneg hr.1 (sub_nonneg.2 hab)
    have := mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.2 hab)
    constructor <;> linarith)⟩

/-- `P157.weighted_comp` for an inequality. -/
theorem weighted_comp_le {U : Set ℂ} {φ : ℂ → ℂ} {w u : ℂ → ℝ≥0∞}
    (hl : ∀ q : InteriorPath U, length D (φ ∘ q.1) 0 1 ≤ weightedLength D' u q.1) (p : InteriorPath U) :
    weightedLength D w (φ ∘ p.1) ≤ weightedLength D' (fun z => w (φ z) * u z) p.1 := by
  rw [weightedLength_eq_wl, weightedLength_eq_wl]
  refine wl_le fun n t ht h0 hn => ?_
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_wl_le n t ht h0.ge hn.le)
  have hi := Finset.mem_range.1 hi
  have m0 : 0 ≤ t i := h0 ▸ ht (Nat.zero_le i)
  have m1 : t (i + 1) ≤ 1 := hn ▸ ht hi
  have hab := ht (Nat.le_succ i)
  have e : length D (φ ∘ p.1) (t i) (t (i + 1)) ≤ wl D' u (piece p.1 (t i) (t (i + 1))) 0 1 := by
    rw [← length_piece D (φ ∘ p.1) hab, ← weightedLength_eq_wl]
    exact hl (part p m0 hab m1)
  unfold term
  refine (mul_le_mul_right (e.trans (wl_piece_le hab)) _).trans (mul_wl_le fun v hv => ?_)
  gcongr
  exact iInf₂_le (f := fun v (_ : v ∈ Icc (t i) (t (i + 1))) => w ((φ ∘ p.1) v)) v hv

theorem Rul.comp (hf : Rul D D' f k) (hg : Rul D' D'' g m) (hk : 0 ≤ k) (cf : Conf f dWin dWin) (cg : Conf g dWin dWin) :
    Rul D D'' (f ∘ g) (k * m) := by
  intro q
  have hcU : ContinuousOn g (points dWin) := cg.diff.continuousOn
  have h1 := hf (clamp g hcU cg.maps q)
  have e1 : length D (f ∘ (clamp g hcU cg.maps q).1) 0 1 = length D ((f ∘ g) ∘ q.1) 0 1 :=
    P129.length_congr fun u hu => congrArg f (clamp_eq g hcU cg.maps q hu)
  rw [e1] at h1
  refine h1.trans ?_
  have e2 : weightedLength D' (fun z => ENNReal.ofReal (k * ‖deriv f z‖ ^ chargeWeight 2)) (clamp g hcU cg.maps q).1 =
      weightedLength D' (fun z => ENNReal.ofReal (k * ‖deriv f z‖ ^ chargeWeight 2)) (g ∘ q.1) := by
    rw [weightedLength_eq_wl, weightedLength_eq_wl]
    exact wl_congr fun u hu => clamp_eq g hcU cg.maps q hu
  rw [e2]
  refine (weighted_comp_le hg q).trans (le_of_eq (P131.weightedLength_congr _ q fun z hz => ?_))
  have d1 : DifferentiableAt ℂ g z := (cg.diff z hz).differentiableAt (dWin.isOpen.mem_nhds hz)
  have d2 : DifferentiableAt ℂ f (g z) := (cf.diff _ (cg.maps hz)).differentiableAt (dWin.isOpen.mem_nhds (cg.maps hz))
  rw [deriv_comp z d2 d1, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg hk (Real.rpow_nonneg (norm_nonneg _) _))]
  congr 1; ring

theorem rul_id : Rul D D id 1 := by
  intro q
  have e : ∀ z ∈ points dWin, ENNReal.ofReal (1 * ‖deriv id z‖ ^ chargeWeight 2) = 1 := fun z _ => by simp
  rw [P131.weightedLength_congr (w' := fun _ => 1) _ q e]
  exact P121.length_le_weighted D _

/-- One step: the exact rule for the scaled disk, and the change of the proxy under scaling. -/
theorem rul_step {d e : DiskState} (h : S07.ProxyChange d e f)
    (hs : ∀ p : InteriorPath (points dWin), length (unitProxy 2 e.1) p.1 0 1 ≤ ENNReal.ofReal k * length D' p.1 0 1)
    (hk : 0 ≤ k) : Rul (unitProxy 2 d.1) D' f k := by
  intro q
  rw [proxy_rule h q]
  refine (P129.weightedLength_len (M := ENNReal.ofReal k) (D' := D') fun a b ha hab hb => ?_).trans ?_
  · have := hs (part q ha hab hb)
    rwa [show length (unitProxy 2 e.1) (part q ha hab hb).1 0 1 = _ from P129.length_piece _ _ hab,
      show length D' (part q ha hab hb).1 0 1 = _ from P129.length_piece _ _ hab] at this
  · rw [weightedLength_eq_wl, weightedLength_eq_wl]
    exact mul_wl_le fun u _ => (ENNReal.ofReal_mul hk).ge

/-- Boundary networks of the disk are networks of the root. -/
theorem rul_network {h : StripField} {T : ℝ≥0∞} (hF : Conf f dWin dWin) (hc : ContinuousOn f (Metric.closedBall 0 1))
    (hk : 0 < k) (hl : Rul D (unitProxy 2 h) f k) (hT : ImageBound 2 h boundaryCircle T) :
    NetworkBound (points dWin) D (fun _ => 1) id (f '' boundaryCircle) (ENNReal.ofReal k * T) := by
  intro n a ha ε hε
  obtain ⟨v, hv, q, hq⟩ := hT f hF hc n a ha (min ε (ε / k)) (lt_min hε (div_pos hε hk))
  have hcU : ContinuousOn f (points dWin) := hF.diff.continuousOn
  refine ⟨f v, hF.maps hv, fun i => clamp f hcU hF.maps (q i), fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [clamp_eq f hcU hF.maps (q i) (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)]
    exact congrArg f (hq i).1
  · rw [id, clamp_eq f hcU hF.maps (q i) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)]
    exact (hq i).2.1.trans_le (min_le_left _ _)
  · refine le_trans (P129.weightedLength_le_length (M := 1) fun _ _ => le_rfl) ?_
    rw [one_mul, show length D (clamp f hcU hF.maps (q i)).1 0 1 = length D (f ∘ (q i).1) 0 1 from
      P129.length_congr fun u hu => clamp_eq f hcU hF.maps (q i) hu]
    refine (hl (q i)).trans ?_
    have e : weightedLength (unitProxy 2 h) (fun z => ENNReal.ofReal (k * ‖deriv f z‖ ^ chargeWeight 2)) (q i).1 ≤
        ENNReal.ofReal k * weightedLength (unitProxy 2 h) (fun z => ENNReal.ofReal (‖deriv f z‖ ^ chargeWeight 2)) (q i).1 := by
      have hk' : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.2 hk).ne'
      have h2 : ENNReal.ofReal k⁻¹ * weightedLength (unitProxy 2 h) (fun z => ENNReal.ofReal (k * ‖deriv f z‖ ^ chargeWeight 2)) (q i).1 ≤
          weightedLength (unitProxy 2 h) (fun z => ENNReal.ofReal (‖deriv f z‖ ^ chargeWeight 2)) (q i).1 := by
        rw [weightedLength_eq_wl, weightedLength_eq_wl]
        refine mul_wl_le fun u _ => ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hk.le), ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
      have h3 := mul_le_mul_right h2 (ENNReal.ofReal k)
      rwa [← mul_assoc, ← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul] at h3
    refine e.trans ((mul_le_mul_right (hq i).2.2 _).trans ?_)
    rw [mul_add, ← ENNReal.ofReal_mul hk.le]
    gcongr
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le).trans (le_of_eq ?_)
    field_simp

/-- **The cell is small**, if the constant of its disk is small against the cost in the root. -/
theorem cell_small {h : StripField} {T : ℝ≥0∞} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (hF : Conf f dWin dWin)
    (hc : ContinuousOn f (Metric.closedBall 0 1)) (hk : 0 < k) (hl : Rul D (unitProxy 2 h) f k)
    (hI : InteriorMetric (points dWin) D) (hlow : ENNReal.ofReal t < lowerCost (points dWin) D (ε / 2))
    (hT : ImageBound 2 h boundaryCircle T) (hTt : ENNReal.ofReal k * T ≤ ENNReal.ofReal (t / 8)) :
    Metric.ediam (f '' Metric.closedBall 0 1) < ENNReal.ofReal ε := by
  by_contra hn
  have hd : DifferentiableOn ℂ f (Metric.ball 0 1) := by have := hF.diff; rwa [P131.points_dWin] at this
  have hs : boundaryCircle = Metric.sphere (0 : ℂ) 1 := by ext z; simp [boundaryCircle]
  have hdiam : ENNReal.ofReal ε ≤ Metric.ediam (f '' boundaryCircle) := by
    rw [hs]; exact (not_lt.1 hn).trans (P121.U4_7_domain_of f hd hc)
  exact absurd (P121.lowerCost_le hε ht hI (rul_network hF hc hk hl hT) hdiam hTt) (not_le.2 hlow)

/-! ### Scaling -/

lemma fst_K {s : ℝ} : Measure.QuasiMeasurePreserving Prod.fst (S05.K 2 s) (diskLaw 2 s) := by
  refine ⟨measurable_fst, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply measurable_fst hS, show S05.K 2 s = sampledRootLaw 2 s from rfl, P91.sampled_eq,
    P91.graph_apply _ (measurable_fst hS), lintegral_eq_zero_iff
    (Kernel.measurable_kernel_prodMk_left (measurable_fst hS))]
  have : ∀ᵐ a ∂diskLaw 2 s, a ∉ S := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [this] with x hx
  have : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S : Set (DiskState × ℂ)) = ∅ := by ext b; simp [hx]
  rw [this]; simp

lemma measurable_unit : Measurable fun x : S05.D => S05.unitField 2 x.1 :=
  (measurable_chg 2 P132.conf_lg).comp measurable_fst.fst

/-- The change of the proxy when a critical disk is scaled by a random factor (which may depend on the disk). -/
theorem scale_ae (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Ω → S05.D} (md : Measurable d) (hd : P.map d = S05.K 2 1) {l : Ω → ℝ} (ml : Measurable l) :
    ∀ᵐ ω ∂P, 0 < l ω → ∀ p : InteriorPath (points dWin),
      length (unitProxy 2 (S08.scaleDisk (l ω ^ 2) (d ω).1).1) p.1 0 1 ≤
        ENNReal.ofReal (l ω ^ xi0) * length (unitProxy 2 (d ω).1.1) p.1 0 1 := by
  have mh : Measurable fun ω => S05.unitField 2 (d ω).1 := measurable_unit.comp md
  have Lh : LocGFF dWin (P.map fun ω => S05.unitField 2 (d ω).1) := by
    refine S03S2.loc_mono (P132.loc_pf (P131.data_of h1 h2 (Or.inr rfl) one_pos)) ?_
    have e : P.map (fun ω => S05.unitField 2 (d ω).1) = (S05.K 2 1).map fun x => S05.unitField 2 x.1 := by
      rw [← hd, Measure.map_map measurable_unit md]; rfl
    have h := (fst_K (s := 1)).absolutelyContinuous.map (P132.measurable_pf 2)
    rw [Measure.map_map (P132.measurable_pf 2) measurable_fst] at h
    rw [e]; exact h
  have hX : Measurable fun ω => Real.log (l ω) := Real.measurable_log.comp ml
  have hv := P126.U4_6_versions_repaired_of P124.D4_6_proxy_repaired_of P dWin
    (fun ω => S05.unitField 2 (d ω).1) (fun ω => IGBlueprint.shift (S05.unitField 2 (d ω).1) (Real.log (l ω)))
    (fun ω _ => Real.log (l ω)) mh (P127.meas_shift mh hX) Lh (P127.loc_shift mh Lh hX)
    (Eventually.of_forall fun ω => ⟨continuousOn_const, rfl⟩)
  filter_upwards [hv] with ω hω hl p
  have e : unitProxy 2 (S08.scaleDisk (l ω ^ 2) (d ω).1).1 =
      localProxy dWin (IGBlueprint.shift (S05.unitField 2 (d ω).1) (Real.log (l ω))) := by
    have e1 : Real.log (l ω ^ 2) / 2 = Real.log (l ω) := by rw [Real.log_pow]; push_cast; ring
    unfold unitProxy S08.scaleDisk
    congr 1
    dsimp only
    rw [e1]
    unfold IGBlueprint.shift
    exact S03S2.chg_add 2 P132.conf_lg _ continuousOn_const
  rw [e, hω p]
  have hx : Real.exp (xi0 * Real.log (l ω)) = l ω ^ xi0 := by rw [Real.rpow_def_of_pos hl, mul_comm]
  exact P129.weightedLength_le_length fun t _ => by rw [hx]

end CriticalFK.P485
