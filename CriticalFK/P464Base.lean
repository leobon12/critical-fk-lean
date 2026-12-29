import CriticalFK.P464EdgeCut

/-! P464, `Q13_grid`, 16: **the splitting by the trunk up to the capacity `T`** (`base_cut`): the pockets of the line which are closed at `T`, and
the domain which remains, in the coordinates with `V^L ↦ 0`, tip `↦ ∞`, `V^R ↦ -1`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25
open IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N4_5L (offAt)
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464

/-- The word of the trunk. -/
abbrev w1 : Word := Word.adjacent (-1) (-1)

theorem w1_legal : w1.legal := N7_1.legal_adj (by norm_num) (by norm_num)

/-- The stage of the trunk. -/
abbrev sW (c : Curve) : Stage := N78_Kmv.stageOf w1 c

/-- The images of the two sides of `0`. -/
def vL (T : ℝ≥0) (c : Curve) : ℝ := (sW c).V .left 0 T - (sW c).W T
def vR (T : ℝ≥0) (c : Curve) : ℝ := (sW c).V .right 0 T - (sW c).W T

theorem vL_meas (T : ℝ≥0) : Measurable (vL T) :=
  ((N4_1Stage.measurable_V_at _ _ _).comp (measurable_stageOf w1)).sub ((N4_1Stage.measurable_W_at _).comp (measurable_stageOf w1))
theorem vR_meas (T : ℝ≥0) : Measurable (vR T) :=
  ((N4_1Stage.measurable_V_at _ _ _).comp (measurable_stageOf w1)).sub ((N4_1Stage.measurable_W_at _).comp (measurable_stageOf w1))

/-- The driver, continuous from `0` for every curve. -/
def Wg (c : Curve) (t : ℝ≥0) : ℝ := if N4_1Stage.DriveCont (sW c) ∧ (sW c).W 0 = 0 then (sW c).W t else 0

/-- The good curves. -/
def Gc (T : ℝ≥0) : Set Curve := {c | vL T c < 0 ∧ 0 < vR T c}

theorem Gc_meas (T : ℝ≥0) : MeasurableSet (Gc T) :=
  (measurableSet_lt (vL_meas T) measurable_const).inter (measurableSet_lt measurable_const (vR_meas T))

theorem Wg_cont (c : Curve) : Continuous (Wg c) := by
  unfold Wg; by_cases h : N4_1Stage.DriveCont (sW c) ∧ (sW c).W 0 = 0
  · simp only [ite_eq_left h]; exact h.1.1
  · simp only [ite_eq_right h]; exact continuous_const

theorem Wg_zero (c : Curve) : Wg c 0 = 0 := by
  unfold Wg; split_ifs with h
  · exact h.2
  · rfl

theorem Wg_meas (t : ℝ≥0) : Measurable fun c => Wg c t := by
  have h1 := measurable_stageOf w1
  exact Measurable.ite ((h1 N4_1Stage.measurableSet_driveCont).inter (((N4_1Stage.measurable_W_at 0).comp h1) (measurableSet_singleton 0)))
    ((N4_1Stage.measurable_W_at t).comp h1) measurable_const

/-- The driver on the line. -/
def dg (c : Curve) (x : ℝ) : ℝ := Wg c x.toNNReal

theorem dg_cont (c : Curve) : Continuous (dg c) := (Wg_cont c).comp continuous_real_toNNReal
theorem dg_zero (c : Curve) : dg c 0 = 0 := by unfold dg; rw [Real.toNNReal_zero]; exact Wg_zero c

theorem dg_eq {c : Curve} (h : Whole w1 c) : dg c = drv (sW c) := by
  funext x; unfold dg Wg; rw [ite_eq_left ⟨⟨h.facts.frozen.1, h.facts.frozen.2.1⟩, h.facts.zero⟩]

/-- **The chart of the domain which remains.** -/
def fO (T : ℝ≥0) (c : Curve) : ℂ → ℂ := if c ∈ Gc T then fwdMapInv (dg c) T ∘ nu (vL T c) (vR T c) else fun z => z

theorem wk_inv (T : ℝ≥0) (c : Curve) : Wk (fwdMapInv (dg c) T) where
  maps z hz := by
    have : fwdMapInv (dg c) T z ∈ H \ fwdHull (dg c) T :=
      (QuantumZipper.RS.image_fwdMapInv_H (dg_cont c) (dg_zero c) T.2).subset ⟨z, hz, rfl⟩
    exact this.1
  inj := QuantumZipper.RS.injOn_fwdMapInv_H (dg_cont c) (dg_zero c) T.2
  diff := QuantumZipper.RS.differentiableOn_fwdMapInv (dg_cont c) (dg_zero c) T.2

theorem wk_nu {a b : ℝ} (ha : a < 0) (hb : 0 < b) : Wk (nu a b) :=
  ⟨fun _ hz => nu_mem ha hb hz, fun x _ y _ h => by have := congrArg (mu a b) h; rwa [mu_nu ha hb, mu_nu ha hb] at this, nu_diff ha hb⟩

theorem fO_wk (T : ℝ≥0) (c : Curve) : Wk (fO T c) := by
  unfold fO; split_ifs with h
  · exact (wk_inv T c).comp (wk_nu h.1 h.2)
  · exact wk_id

theorem fO_meas (T : ℝ≥0) {z : ℂ} (hz : z ∈ H) : Measurable fun c => fO T c z := by
  have h1 : Measurable fun c => (if c ∈ Gc T then nu (vL T c) (vR T c) z else z : ℂ) := by
    refine Measurable.ite (Gc_meas T) ?_ measurable_const
    unfold nu mb
    have h2 := Complex.measurable_ofReal.comp (vL_meas T)
    have h3 := Complex.measurable_ofReal.comp ((vR_meas T).inv.sub (vL_meas T).inv).inv
    exact (h2.inv.sub (measurable_const.div h3)).inv
  have h4 := InteractingSLE.Theorem14.GW2Later.measurable_fwdMapInv_of_continuous (B := fun t c => Wg c t) Wg_meas Wg_cont Wg_zero T.2 h1
    (fun c => by split_ifs with h
                 · exact nu_mem h.1 h.2 hz
                 · exact hz)
  have e : (fun c => fO T c z) = fun c => if c ∈ Gc T then fwdMapInv (fun x : ℝ => Wg c x.toNNReal) T (if c ∈ Gc T then nu (vL T c) (vR T c) z else z) else z := by
    funext c; unfold fO; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (Gc_meas T) h4 measurable_const

theorem fO_V {T : ℝ≥0} {c : Curve} (h : c ∈ Gc T) : Vw (fO T c) = H \ fwdHull (dg c) T := by
  unfold fO; rw [ite_eq_left h, Vw_comp]
  have : Vw (nu (vL T c) (vR T c)) = H := Subset.antisymm (wk_nu h.1 h.2).V_sub fun z hz => ⟨mu (vL T c) (vR T c) z, mu_mem h.1 h.2 hz, nu_mu h.1 h.2 z⟩
  rw [this]; exact QuantumZipper.RS.image_fwdMapInv_H (dg_cont c) (dg_zero c) T.2

theorem ndense : ∃ d : ℕ → ℂ, (∀ n, d n ∈ H) ∧ ∀ O : Set ℂ, IsOpen O → (O ∩ H).Nonempty → ∃ n, d n ∈ O := by
  have : Nonempty H := ⟨⟨Complex.I, show 0 < Complex.I.im by simp⟩⟩
  refine ⟨fun n => denseSeq H n, fun n => (denseSeq H n).2, fun O hO ⟨z, hz, hzH⟩ => ?_⟩
  exact (denseRange_denseSeq H).exists_mem_open (hO.preimage continuous_subtype_val) ⟨⟨z, hzH⟩, hz⟩

/-- Countably many points of the half-plane. -/
def dH : ℕ → ℂ := ndense.choose

/-- The pocket `i` is closed at `T`. -/
def Cz (T : ℝ≥0) (i : Ix) : Set Curve := {c | ∀ n, localCoord (kw w1 i c) (dH n) ∈ fwdHull (dg c) T}

theorem Cz_meas (T : ℝ≥0) (i : Ix) : MeasurableSet (Cz T i) := by
  have h1 := w_image (F := fun c => fwdMapInv (dg c) T) (wk_inv T) (fun z hz =>
    InteractingSLE.Theorem14.GW2Later.measurable_fwdMapInv_of_continuous (B := fun t c => Wg c t) Wg_meas Wg_cont Wg_zero T.2 measurable_const (fun _ => hz))
    QuantumZipper.isOpen_H.measurableSet subset_rfl
  have h2 : ∀ n, Measurable fun c => (c, localCoord (kw w1 i c) (dH n)) := fun n =>
    measurable_id.prodMk (Lib.N34_4.OfChordMeas.measurable_value.comp (kw_meas w1_legal i _))
  have e : Cz T i = ⋂ n, ((fun c => (c, localCoord (kw w1 i c) (dH n))) ⁻¹' {p : Curve × ℂ | p.2 ∈ fwdMapInv (dg p.1) T '' QuantumZipper.H})ᶜ := by
    ext c
    simp only [Cz, mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_iInter]
    refine forall_congr' fun n => ?_
    have hI : localCoord (kw w1 i c) (dH n) ∈ H := (wk_gd (kw_gd _ _)).maps (ndense.choose_spec.1 n)
    have h3 := QuantumZipper.RS.image_fwdMapInv_H (dg_cont c) (dg_zero c) T.2
    exact ⟨fun h h' => (h3.subset h').2 h, fun h => by_contra fun hn => h (h3.symm.subset ⟨hI, hn⟩)⟩
  rw [e]; exact MeasurableSet.iInter fun n => ((h2 n) h1).compl

/-- Then all its points are swallowed. -/
theorem Cz_sub {T : ℝ≥0} {i : Ix} {c : Curve} (h : c ∈ Cz T i) : V (kw w1 i c) ⊆ fwdHull (dg c) T := by
  rintro _ ⟨y, hy, rfl⟩
  by_contra hn
  have h3 := QuantumZipper.RS.image_fwdMapInv_H (dg_cont c) (dg_zero c) T.2
  have h4 : IsOpen (H \ fwdHull (dg c) T) := h3 ▸ (wk_inv T c).V_open
  have hw := wk_gd (kw_gd (w := w1) i c)
  have h5 : IsOpen (H ∩ localCoord (kw w1 i c) ⁻¹' (H \ fwdHull (dg c) T)) := hw.diff.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H h4
  obtain ⟨n, hn⟩ := ndense.choose_spec.2 _ h5 ⟨y, ⟨hy, hw.maps hy, hn⟩, hy⟩
  exact hn.2.2 (h n)

/-- The cells. -/
def bA (T : ℝ≥0) : Option Ix → Set Curve
  | none => Gc T
  | some i => okw w1 i ∩ Cz T i ∩ Gc T

def bF (T : ℝ≥0) : Option Ix → Curve → ℂ → ℂ
  | none => fO T
  | some i => fun c => localCoord (kw w1 i c)

def bu : Option Ix → ℂ → ℝ
  | none => uO
  | some (.left, _) => two 0 (-(Real.pi / 2))
  | some (.right, _) => two (Real.pi / 2) 0

theorem hull_eq {T : ℝ≥0} {c : Curve} (h : Whole w1 c) : fwdHull (dg c) T = fwdHull (drv (sW c)) T := by rw [dg_eq h]

theorem hull_open {T : ℝ≥0} {c : Curve} (h : Whole w1 c) {z : ℂ} (hz : z ∈ H) (hn : z ∉ fwdHull (dg c) T) : z ∈ offAt (sW c) T := by
  obtain ⟨⟨x, hx, he⟩, -⟩ := h.facts.gen.1.2.2 T (life_lt h T)
  rw [hull_eq h] at hn
  have h1 : z ∈ connectedComponentIn (QuantumZipper.H \ (sW c).η '' Icc 0 T) x := he.symm.subset ⟨hz, hn⟩
  have h2 := connectedComponentIn_subset _ _ h1
  exact ⟨hz, fun h3 => h2.2 (by have h4 := h3.2; rwa [ENNReal.toNNReal_coe] at h4)⟩

theorem offT_off {T : ℝ≥0} {c : Curve} (h : Whole w1 c) : (offTr c : Set ℂ) ⊆ offAt (sW c) T := fun x hx => by
  rw [← off_sg h]
  exact ⟨hx.1, fun h' => hx.2 (head_sub h T ⟨hx.1, h'⟩).2⟩

/-- The closed pockets. -/
theorem closed_mem {T : ℝ≥0} {c : Curve} (h : Whole w1 c) {i : Ix} (hi : c ∈ okw w1 i) (hC : c ∈ Cz T i) {z : ℂ} (hz : z ∈ V (kw w1 i c)) :
    z ∈ offTr c ∧ z ∈ offAt (sW c) T ∧ z ∈ fwdHull (drv (sW c)) T := by
  obtain ⟨y, -, e⟩ := kw_comp hi
  have h1 : V (kw w1 i c) ⊆ offTr c := by rw [e]; exact connectedComponentIn_subset _ _
  have h2 : V (kw w1 i c) ⊆ offAt (sW c) T := h1.trans (offT_off h)
  refine ⟨h1 hz, h2 hz, ?_⟩
  rw [← hull_eq h]; exact Cz_sub hC hz

theorem base_cls (T : ℝ≥0) : Cls (bA T) (bF T) bu Real.pi where
  mA i := by
    rcases i with _ | i
    · exact Gc_meas T
    · exact ((okw_meas w1_legal i).inter (Cz_meas T i)).inter (Gc_meas T)
  wk i c := by
    rcases i with _ | i
    · exact fO_wk T c
    · exact wk_gd (kw_gd _ _)
  mF i z hz := by
    rcases i with _ | i
    · exact fO_meas T hz
    · exact Lib.N34_4.OfChordMeas.measurable_value.comp (kw_meas w1_legal i _)
  dj := by
    have key : ∀ c i, c ∈ bA T none → c ∈ bA T (some i) → Disjoint (Vw (bF T none c)) (Vw (bF T (some i) c)) := fun c i h1 h2 =>
      disjoint_left.2 fun z hz hz' => ((fO_V h1).subset hz).2 (Cz_sub h2.1.2 hz')
    rintro c (_ | i) (_ | j) hij h1 h2
    · exact absurd rfl hij
    · exact key c j h1 h2
    · exact (key c i h2 h1).symm
    · exact kw_disj (fun e => hij (by rw [e])) h1.1.1 h2.1.1
  mu i := by
    rcases i with _ | ⟨_ | _, i⟩
    · exact uO_meas
    · exact measurable_two _ _
    · exact measurable_two _ _
  bu i z hz := by
    have hp := Real.pi_pos
    rcases i with _ | ⟨_ | _, i⟩
    · exact uO_le hz
    · exact abs_le.2 (two_mem hz ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    · exact abs_le.2 (two_mem hz ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  B0 := Real.pi_pos.le

/-- **The cells fill the complement of the head.** -/
theorem base_reg {T : ℝ≥0} {c : Curve} (h : Whole w1 c) (hG : c ∈ Gc T) (hall : ∀ z ∈ H \ c.finiteTrace, ∃ i, c ∈ okw w1 i ∧ z ∈ V (kw w1 i c)) :
    rgn (bA T) (bF T) c = offTr (sg w1 T c) := by
  rw [off_sg h]
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, hz⟩ := mem_iUnion.1 hz
    rcases i with _ | i
    · have := (fO_V hi).subset hz
      exact hull_open h this.1 this.2
    · exact (closed_mem h hi.1.1 hi.1.2 hz).2.1
  · intro hz
    by_cases hn : z ∈ fwdHull (dg c) T
    · rw [hull_eq h] at hn
      have h1 := off_whole h.facts (life_lt h T) isPreconnected_singleton (singleton_subset_iff.2 hz) (mem_singleton z) hn (mem_singleton z)
      rw [h.path] at h1
      obtain ⟨i, hi, hzi⟩ := hall z h1
      refine mem_iUnion.2 ⟨some i, ⟨⟨hi, fun n => ?_⟩, hG⟩, hzi⟩
      obtain ⟨y, -, e⟩ := kw_comp hi
      have h2 : V (kw w1 i c) ⊆ offTr c := by rw [e]; exact connectedComponentIn_subset _ _
      have h3 : IsPreconnected (V (kw w1 i c)) := by rw [e]; exact isPreconnected_connectedComponentIn
      rw [hull_eq h]
      exact conn_closed h.facts (life_lt h T) h3 (h2.trans (offT_off h)) hzi hn ⟨_, ndense.choose_spec.1 n, rfl⟩
    · exact mem_iUnion.2 ⟨none, hG, (fO_V hG).symm.subset ⟨hz.1, hn⟩⟩

theorem w1_heights {a b x : ℝ} (ha : a < 0) (hb : 0 < b) : InteractingSLE.forceBoundaryData 4 w1.ρL w1.ρR (fun _ => a) (fun _ => b) x =
    if x < 0 then (if x < a then 0 else -(Real.pi / 2)) else (if b ≤ x then 0 else Real.pi / 2) := by
  unfold InteractingSLE.forceBoundaryData
  rw [sqrt_four]
  have e1 : ∑ i ∈ Finset.univ.filter (fun i : Fin w1.left.length => x < a), w1.ρL i = if x < a then -1 else 0 := by
    rw [Finset.sum_filter]
    exact Fin.sum_univ_one (M := ℝ) fun i : Fin 1 => if x < a then w1.ρL i else 0
  have e2 : ∑ i ∈ Finset.univ.filter (fun i : Fin w1.right.length => b ≤ x), w1.ρR i = if b ≤ x then -1 else 0 := by
    rw [Finset.sum_filter]
    exact Fin.sum_univ_one (M := ℝ) fun i : Fin 1 => if b ≤ x then w1.ρR i else 0
  rw [e1, e2]
  split_ifs <;> ring

/-- The mean in the domain which remains. -/
theorem stage_mean {T : ℝ≥0} {c : Curve} (hG : c ∈ Gc T) {z : ℂ} (hz : fwdMap (drv (sW c)) T z ∈ H) :
    N4_5W.stageMean 4 w1 (sW c) T z = uO (mu (vL T c) (vR T c) (fwdMap (drv (sW c)) T z)) := by
  rw [uO_mu hG.1 hG.2 hz]
  unfold N4_5W.stageMean InteractingSLE.couplingMean
  rw [show QuantumZipper.chiC 4 = 0 from chi_four, zero_mul, sub_zero]
  have hu := N2_2Integrand.uExt_spec 4 w1 (fun _ : Unit => sW c) () T
  have eL : (fun i : Fin w1.left.length => N2_2Integrand.drvL w1 (fun _ : Unit => sW c) i T () - N2_2Integrand.drvW (fun _ : Unit => sW c) T ()) =
      fun _ => vL T c := by
    funext i; have : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst this; rfl
  have eR : (fun i : Fin w1.right.length => N2_2Integrand.drvR w1 (fun _ : Unit => sW c) i T () - N2_2Integrand.drvW (fun _ : Unit => sW c) T ()) =
      fun _ => vR T c := by
    funext i; have : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst this; rfl
  rw [eL, eR] at hu
  have hL := hG.1; have hR := hG.2
  have h2 := tri_ext (1 / 2) (-1) (1 / 2) 0 (vL T c) (vR T c)
    (g := InteractingSLE.forceBoundaryData 4 w1.ρL w1.ρR (fun _ => vL T c) (fun _ => vR T c))
    (S := InteractingSLE.forceJumpSet (fun _ : Fin w1.left.length => vL T c) (fun _ : Fin w1.right.length => vR T c)) (fun x hx => by
      unfold InteractingSLE.forceJumpSet at hx
      have n1 : x ≠ vL T c := fun e => hx (Or.inr (Or.inl ⟨(⟨0, Nat.one_pos⟩ : Fin 1), e.symm⟩))
      have n2 : x ≠ vR T c := fun e => hx (Or.inr (Or.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), e.symm⟩))
      have n0 : x ≠ 0 := fun e => hx (Or.inl e)
      refine ⟨n1, n0, n2, ?_⟩
      rw [w1_heights hL hR]
      rcases lt_or_gt_of_ne n0 with h | h
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (show x < vR T c by linarith)]
        split_ifs <;> ring
      · rw [ite_eq_right h.not_gt, ite_eq_right h.not_gt, ite_eq_right (show ¬ x < vL T c by linarith)]
        rcases lt_or_gt_of_ne n2 with h' | h'
        · rw [ite_eq_right h'.not_ge, ite_eq_left h']; ring
        · rw [ite_eq_left h'.le, ite_eq_right h'.not_gt]; ring)
  have hf : (InteractingSLE.forceJumpSet (fun _ : Fin w1.left.length => vL T c) (fun _ : Fin w1.right.length => vR T c)).Finite :=
    ((finite_range _).union (finite_range _)).insert 0
  exact InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hf h2 hu hz

/-- **The mean in the cells.** -/
theorem base_val {T : ℝ≥0} (h0 : 0 < T) {c : Curve} (h : Nice w1 c) {i : Option Ix} (hi : c ∈ bA T i) {z : ℂ} (hz : z ∈ H) :
    mc w1 (sg w1 T c) (bF T i c z) = bu i z := by
  have hW := h.toWhole
  have hG : c ∈ Gc T := by
    rcases i with _ | i
    · exact hi
    · exact hi.2
  have hsub : bF T i c z ∈ offAt (sW c) T := by
    rcases i with _ | i
    · have := (fO_V hi).subset ⟨z, hz, rfl⟩
      exact hull_open hW this.1 this.2
    · exact (closed_mem hW hi.1.1 hi.1.2 ⟨z, hz, rfl⟩).2.1
  have e1 : mc w1 (sg w1 T c) (bF T i c z) = E3.obsMean 4 w1 (RootData.stopped (sW c) T).path (bF T i c z) := by
    rw [sg_eq hW, mc_stop h.facts h.life h0 (by rw [← sg_eq hW]; show _ ∈ (offTr _ : Set ℂ); rw [off_sg hW]; exact hsub), hm_stop h.facts h.life h0]
  rw [e1]
  rcases i with _ | i
  · have h1 := (fO_V hi).subset ⟨z, hz, rfl⟩
    have hn := h1.2
    rw [hull_eq hW] at hn
    refine (flow_open (z := fO T c z) h.facts (life_lt hW T) h1.1 hn).trans ?_
    have h2 : fwdMap (drv (sW c)) T (fO T c z) = nu (vL T c) (vR T c) z := by
      rw [← dg_eq hW]; unfold fO; rw [ite_eq_left hG]
      exact QuantumZipper.RS.fwdMap_fwdMapInv (dg_cont c) (dg_zero c) T.2 (nu_mem hi.1 hi.2 hz)
    show N4_5W.stageMean 4 w1 (sW c) T (fO T c z) = uO z
    rw [stage_mean hi (by rw [h2]; exact nu_mem hi.1 hi.2 hz), h2, mu_nu hi.1 hi.2]
  · have h1 := closed_mem hW hi.1.1 hi.1.2 ⟨z, hz, rfl⟩
    refine (flow_closed (z := localCoord (kw w1 i c) z) h.facts h.life w1_legal hsub h1.2.2).trans ?_
    have h2 : mc w1 c (localCoord (kw w1 i c) z) = N4_5MeanObserve.meanObs 4 w1 (localCoord (kw w1 i c) z, sW c) := mc_whole hW h1.1
    show N4_5MeanObserve.meanObs 4 w1 (localCoord (kw w1 i c) z, sW c) = _
    rw [← h2, kw_eq hi.1.1]
    have hp := hi.1.1.1.1
    have h3 := mean_two hp (h.mean _ hp) hz
    rw [h3, hi.1.1.1.2.1]
    rcases i with ⟨_ | _, i⟩
    · show two (hl (-1)) (-(Real.pi / 2)) z = two 0 (-(Real.pi / 2)) z
      unfold hl; norm_num
    · show two (Real.pi / 2) (hr (-1)) z = two (Real.pi / 2) 0 z
      unfold hr; norm_num

/-- **The splitting by the head.** -/
theorem base_cut {T : ℝ≥0} (h0 : 0 < T) (hG : ∀ᵐ c ∂chordal 4 w1, c ∈ Gc T) : Cut (chordal 4 w1) (bA T) (bF T) bu (fun _ => 0) Real.pi := by
  have := ch_prob w1_legal
  refine cut_of (w := w1) (g := sg w1 T) (base_cls T) measurable_const (fun z _ => by rw [abs_zero]; exact Real.pi_pos.le) (fun z hz => ?_)
    (head_id w1_legal h0) ?_ ?_ ?_ (fun z hz => ?_)
  · rw [mean_adj (-1) (-1) hz]; unfold two hl hr; norm_num
  · filter_upwards [hG, ae_nice w1_legal, kw_all w1_legal] with c h1 h2 h3 using base_reg h2.toWhole h1 h3
  · filter_upwards [ae_nice w1_legal] with c h2
    exact measure_mono_null (head_sub h2.toWhole T) (vol_of_dim h2.dim)
  · filter_upwards [ae_nice w1_legal] with c h2 i hi z hz using base_val h0 h2 hi hz
  · filter_upwards [ae_nice w1_legal, ch_off w1_legal hz] with c h2 h3 h4 using h3 (head_sub h2.toWhole T ⟨hz, h4⟩).2

end CriticalFK.P464
