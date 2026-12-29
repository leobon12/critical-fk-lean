import CriticalFK.P609Tree
import CriticalFK.P460Trans

/-! P609: the field of the tree; the first line of a node is the level line of S44 of its field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib IGBlueprint.Lib.N4_7
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open scoped ENNReal Classical
namespace CriticalFK.P609
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P460
open Kn (val spl nxt Vk Lf)
variable {k : Kn} {δ : Dl}

/-- The region of the final cells and the values there. -/
abbrev Rk (k : Kn) (δ : Dl) (ω : Om) : Set ℂ := (TK k δ).rg (Nn k) ω
abbrev Fk (k : Kn) (δ : Dl) (ω : Om) : ℂ → ℝ := (TK k δ).vf (Nn k) ω

theorem leaf_val {k : Kn} (h : k.Lf) : ∃ x, k = .old ⟨.P, x⟩ ∧ k.val = (x, x) ∧ (x = -(2 * lm4) ∨ x = 2 * lm4) := by
  rcases k with _ | ⟨s, e⟩ | ⟨k, x⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨h1, h2⟩ := h
    obtain rfl : k = .P := h1
    exact ⟨x, rfl, rfl, h2⟩

theorem bd_leaf {ω : Om} {ν : Nd} (h : (TK k δ).bd (Nn k) ω ν) : (sta k ν).Lf := not_not.1 h.1.2

theorem bd_same {ω : Om} {ν : Nd} (h : (TK k δ).bd (Nn k) ω ν) : ((TK k δ).vl ν).2 = ((TK k δ).vl ν).1 := by
  obtain ⟨x, -, h2, -⟩ := leaf_val (bd_leaf h)
  rw [TK_vl, h2]

theorem sum_k (hk : k.Vk) (hδ : Dp δ) (Φ : HTest) (ω : Om) :
    Complex.exp (∑' ν, (TK k δ).term Φ (Nn k) ω ν) = gc (Rk k δ ω) (Fk k δ ω) Φ :=
  (TK_ok hk hδ).sum_eq (fun _ hν => bd_same hν) Φ

theorem meas_gc (hk : k.Vk) (hδ : Dp δ) (Φ : HTest) : Measurable fun ω => gc (Rk k δ ω) (Fk k δ ω) Φ := by
  simp only [← sum_k hk hδ]
  exact Complex.measurable_exp.comp (Measurable.tsum fun ν => (TK_ok hk hδ).mterm Φ _ ν)

/-- **The mean of the characters.** -/
theorem mean_k (hk : k.Vk) (hδ : Dp δ) (Φ : HTest) :
    ∫ ω, gc (Rk k δ ω) (Fk k δ ω) Φ ∂(TK k δ).P = gc H (two k.val.1 k.val.2) Φ := by
  simp only [← sum_k hk hδ]
  rw [(TK_ok hk hδ).lim_id (full hk hδ) Φ, exp_ee, V_id]
  unfold gc
  congr 3
  refine congrArg _ (setIntegral_congr_fun QuantumZipper.isOpen_H.measurableSet fun z hz => ?_)
  have : iv id z = z := gd_id.iv_coord hz
  show two _ _ (iv id z) * _ = _
  rw [this]; rfl

/-- The random set of the tree with zero boundary values. -/
theorem rgn_k (hk : k.Vk) (hδ : Dp δ) (h0 : k.val = (0, 0)) : Rgn (TK k δ).P (2 * lm4) (2 * lm4) (Rk k δ) (Fk k δ) := by
  have h := TK_ok hk hδ
  refine ⟨h.rg_open _, h.rg_sub _, fun K hK => ?_, h.mvf _, ⟨_, h.vf_le _⟩, fun ω z hz => ?_,
    h.vf_cont _, full hk hδ, ?_, fun Φ => meas_gc hk hδ Φ, fun Φ => ?_⟩
  · exact meas_compact (F := (TK k δ).ch) (fun ν => h.gd ν) (fun ν => h.mch ν)
      (A := fun ν => {ω | (TK k δ).bd (Nn k) ω ν}) (fun ν => (MeasurableSet.const _).inter (h.mex ν)) hK
  · obtain ⟨ν, hν, hz⟩ := h.mem_cl hz
    obtain ⟨x, -, h2, h3⟩ := leaf_val (bd_leaf hν)
    have e : Fk k δ ω z = x := by
      show (TK k δ).vf _ ω z = _
      rw [h.vf_eq hz, TK_vl, h2]
    rw [e]; exact h3
  · have hpr := fun ν => (h ν).prob
    have h1 : ∀ᵐ ω ∂(TK k δ).P, ∀ ν, NI H (((TK k δ).S ν).reg (ω ν)) := ae_all_iff.2 fun ν => by
      refine (measurePreserving_eval_infinitePi (fun ν => ((TK k δ).S ν).law) ν).quasiMeasurePreserving.ae
        (p := fun c => NI H (((TK k δ).S ν).reg c)) ?_
      filter_upwards [spl_ni (sta_vk hk ν)] with c hc
      show NI H ((dls _ _).reg c)
      rw [dls_reg (hδ ν)]; exact hc
    filter_upwards [full hk hδ, h1] with ω h2 h3 using h.ni h2 h3
  · rw [mean_k hk hδ, h0]
    congr 1
    funext z; exact two_same 0 _

/-- The law of the field given the tree. -/
structure Ker (k : Kn) (δ : Dl) (N : Kernel Om HField) : Prop where
  mar : IsMarkovKernel N
  ch : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω = gc (Rk k δ ω) (Fk k δ ω) Φ

theorem exists_ker (hk : k.Vk) (hδ : Dp δ) : ∃ N : Kernel Om HField, Ker k δ N := by
  have h := TK_ok hk hδ
  obtain ⟨N, h1, h2⟩ := exists_kernel (fun ω => ⟨h.rg_open (Nn k) ω, h.rg_sub (Nn k) ω⟩)
    (fun ω => (h.mvf (Nn k)).comp measurable_prodMk_left) (h.vf_le (Nn k)) (meas_gc hk hδ)
  exact ⟨N, h1, h2⟩

theorem prob_k (hk : k.Vk) (hδ : Dp δ) : IsProbabilityMeasure (TK k δ).P := (TK_ok hk hδ).prob

/-- The characters of the field with a weight which reads the first line. -/
theorem first_char (hk : k.Vk) (hδ : Dp δ) (hl : ¬ k.Lf) {N : Kernel Om HField} (hN : Ker k δ N) (Φ : HTest)
    {g : Curve → ℂ} (hg : Measurable g) (hg1 : ∀ c, ‖g c‖ ≤ 1) :
    ∫ q, g (q.1 []) * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂((TK k δ).P ⊗ₘ N) =
      ∫ c, g c * gc (k.spl.reg c) (k.spl.M c) Φ ∂k.spl.law := by
  have := hN.mar
  have h := TK_ok hk hδ
  have hP := prob_k hk hδ
  have hme : Measurable fun q : Om × HField => g (q.1 []) * Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    (hg.comp ((measurable_pi_apply []).comp measurable_fst)).mul ((meas_exp Φ).comp measurable_snd)
  have hint : Integrable (fun q : Om × HField => g (q.1 []) * Complex.exp (Complex.I * (q.2 Φ : ℂ)))
      ((TK k δ).P ⊗ₘ N) :=
    Integrable.of_bound hme.aestronglyMeasurable (1 * 1) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul (hg1 _) (norm_exp1 _) (norm_nonneg _) zero_le_one)
  rw [Measure.integral_compProd hint]
  have e1 : ∀ ω, ∫ u, g (ω []) * Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω =
      g (ω []) * Complex.exp (∑' ν, (TK k δ).term Φ (Nn k) ω ν) := fun ω => by
    rw [integral_const_mul, hN.ch, sum_k hk hδ]
  simp only [e1]
  rw [w_lim Φ h hg hg1 (show ([] : Nd) ∈ Nn k from hl) (full hk hδ)]
  have hpr := fun ν => (h ν).prob
  have e2 := (measurePreserving_eval_infinitePi (fun ν => ((TK k δ).S ν).law) ([] : Nd)).map_eq
  set G : Curve → ℂ := fun c => g c * gc (((TK k δ).S []).reg c) (((TK k δ).S []).M c) Φ with hG
  have hGm : AEStronglyMeasurable G ((TK k δ).S []).law := hg.aestronglyMeasurable.mul ((h []).id Φ).1
  have e3 : ∫ ω, g (ω []) * Complex.exp (∑' ν, (TK k δ).term Φ {[]} ω ν) ∂(TK k δ).P = ∫ ω, G (ω []) ∂(TK k δ).P := by
    refine integral_congr_ae ?_
    filter_upwards [w_root Φ h] with ω hω
    rw [hω]
  have e4 : ∫ ω, G (ω []) ∂(TK k δ).P = ∫ c, G c ∂((TK k δ).S []).law := by
    conv_rhs => rw [← e2]
    rw [← e2] at hGm
    exact (integral_map (measurable_pi_apply []).aemeasurable hGm).symm
  rw [e3, e4]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  show g c * gc ((dls k.spl (δ [])).reg c) _ Φ = _
  rw [dls_reg (hδ [])]; rfl

theorem smul_test (σ : ℝ) (Φ : HTest) (u : HField) : u (σ • Φ : HTest) = σ * u Φ := by
  rw [map_smul]; rfl

/-- **The first line and the normalized field.** -/
theorem line_law (hk : k.Vk) (hδ : Dp δ) (hl : ¬ k.Lf) {N : Kernel Om HField} (hN : Ker k δ N) {x : ℝ × ℝ} {s σ : ℝ}
    (hf : Fits x s σ) (hs : k.spl = std x s σ) {L : HField → HField} (hL : Measurable L)
    (hLv : ∀ u (Φ : HTest), L u Φ = σ * (u Φ - s * ∫ z, Φ z)) :
    ((TK k δ).P ⊗ₘ N).map (fun q => (q.1 [], L q.2)) = paired 4 (Word.adjacent (wl x s σ) (wr x s σ)) := by
  have := hN.mar
  have hP := prob_k hk hδ
  have hw := N5_2.ready_of_legal (N7_1.legal_adj hf.wl hf.wr)
  have hP : IsProbabilityMeasure (paired 4 (Word.adjacent (wl x s σ) (wr x s σ))) := N4_5K.isProb_paired ord4 hw
  have hm : Measurable fun q : Om × HField => (q.1 [], L q.2) :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk (hL.comp measurable_snd)
  refine pair_ext fun Φ g hg hg1 => ?_
  have e0 := integral_map (μ := (TK k δ).P ⊗ₘ N) (f := fun q : Curve × HField => g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ))) hm.aemeasurable
    ((hg.comp measurable_fst).mul ((meas_exp Φ).comp measurable_snd)).aestronglyMeasurable
  rw [line_pair_char hf.wl hf.wr Φ hg hg1, e0]
  have e1 : ∀ q : Om × HField, g (q.1 []) * Complex.exp (Complex.I * (L q.2 Φ : ℂ)) =
      Complex.exp (Complex.I * ((-(σ * s * ∫ z, Φ z) : ℝ) : ℂ)) *
        (g (q.1 []) * Complex.exp (Complex.I * (q.2 (σ • Φ : HTest) : ℂ))) := fun q => by
    rw [hLv, smul_test, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp only [e1]
  rw [integral_const_mul, first_char hk hδ hl hN (σ • Φ) hg hg1, hs, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [kd_reg hf.wl hf.wr, (mn_spec hf.wl hf.wr).2.1, ln_vol hf.wl hf.wr] with c e hv h0
  have hO : (std x s σ).reg c = (offTr c : Set ℂ) := e
  set C := max (max |pL (wl x s σ) .left| |pL (wl x s σ) .right|) (max |pR (wr x s σ) .left| |pR (wr x s σ) .right|) with hC
  have hb : ∀ t, |pL (wl x s σ) t| ≤ C ∧ |pR (wr x s σ) t| ≤ C := fun t => by
    rcases t with _ | _
    · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have h1 := gc_affine (D := offTr c) (offTr_sub c) (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzH
      exact ⟨hzH, fun h => hz ⟨hzH, h⟩⟩) ((mn_spec hf.wl hf.wr).1 c) (C := C) (fun z hz => by
      rw [← SetLike.mem_coe, ← hO] at hz
      simp only [Spl.reg, mem_iUnion] at hz
      obtain ⟨i, hi, w, hw, rfl⟩ := hz
      show |mn _ _ c (localCoord (kd _ _ i c) w)| ≤ C
      rw [kd_eq hi, hv _ hi.1.1 w hw, abs_le]
      exact two_mem hw (abs_le.1 (hb _).1) (abs_le.1 (hb _).2)) s hf.sg (σ • Φ)
  have e2 : (σ • (σ • Φ : HTest) : HTest) = Φ := by rw [smul_smul, hf.sq, one_smul]
  have e3 : ∫ z, (σ • Φ : HTest) z = σ * ∫ z, Φ z := by rw [← integral_const_mul]; rfl
  rw [e2, e3] at h1
  show _ * (g c * gc ((std x s σ).reg c) (fun z => s + σ * mn (wl x s σ) (wr x s σ) c z) (σ • Φ)) = g c * _
  rw [hO, h1, mul_left_comm, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
  have e4 : Complex.I * ((-(σ * s * ∫ z, Φ z) : ℝ) : ℂ) + Complex.I * ((s * (σ * ∫ z, Φ z) : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [e4, Complex.exp_zero, one_mul]
  congr 1
  show _ = gc (⋃ i, ⋃ _ : c ∈ oks (wl x s σ) (wr x s σ) i, V (kd (wl x s σ) (wr x s σ) i c)) _ Φ
  rw [show (⋃ i, ⋃ _ : c ∈ oks (wl x s σ) (wr x s σ) i, V (kd (wl x s σ) (wr x s σ) i c)) = (offTr c : Set ℂ) from e]
  have h2 := gc_affine (D := offTr c) (offTr_sub c) (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzH
      exact ⟨hzH, fun h => hz ⟨hzH, h⟩⟩) ((mn_spec hf.wl hf.wr).1 c) (C := C) (fun z hz => by
      rw [← SetLike.mem_coe, ← hO] at hz
      simp only [Spl.reg, mem_iUnion] at hz
      obtain ⟨i, hi, w, hw, rfl⟩ := hz
      show |mn _ _ c (localCoord (kd _ _ i c) w)| ≤ C
      rw [kd_eq hi, hv _ hi.1.1 w hw, abs_le]
      exact two_mem hw (abs_le.1 (hb _).1) (abs_le.1 (hb _).2)) 0 (Or.inl rfl) Φ
  simp only [zero_add, one_mul, one_smul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h2
  exact h2.symm

/-! ## The lines of S44 -/

/-- `±(ψ - ℓ)`: the field for the line in a bead. -/
def inn (s : Side) (e : Bool) (u : HField) : HField := if e then shift u (-ls s) else -shift u (-ls s)

/-- The line of a node of the kind `k`, as a function of its field. -/
def lin : Kn → HField → Curve
  | .root => S44.line
  | .bd s e => fun u => graphPath 4 (Word.adjacent (s.select 0 (-1)) (s.select (-1) 0)) (inn s e u)
  | .old _ => fun _ => default

theorem lin_node (s : Side) (n : ℕ) (hn : n ≠ 0) (u : HField) : S44.nodeLine s n u = lin (.bd s (decide (Even n))) u := by
  unfold S44.nodeLine
  rw [ite_eq_right hn]
  show graphPath 4 _ (S44.innerField s n u) = graphPath 4 _ (inn s (decide (Even n)) u)
  congr 1
  unfold S44.innerField inn
  by_cases h : Even n <;> simp [h, ls, gap_eq]

theorem shift_val (u : HField) (c : ℝ) (Φ : HTest) : shift u c Φ = u Φ + c * ∫ z, Φ z := by
  show u Φ + regular hWin (fun _ => c) Φ = _
  rw [Lib.N25_2.regular_apply (P202.locInt_const c _), integral_const_mul]

theorem inn_val (s : Side) (e : Bool) (u : HField) (Φ : HTest) : inn s e u Φ = og e * (u Φ - ls s * ∫ z, Φ z) := by
  unfold inn
  rcases e
  · show -(shift u (-ls s) Φ) = _
    rw [shift_val, og_f]; ring
  · show shift u (-ls s) Φ = _
    rw [shift_val, og_t]; ring

theorem inn_meas (s : Side) (e : Bool) : Measurable (inn s e) := by
  refine LQGMetric.measurable_distOn_iff.2 fun Φ => ?_
  simp only [inn_val]
  exact ((LQGMetric.measurable_distOn_apply Φ).sub_const _).const_mul _

theorem bd_wl (s : Side) (e : Bool) : wl (Kn.bd s e).val (ls s) (og e) = s.select 0 (-1) ∧
    wr (Kn.bd s e).val (ls s) (og e) = s.select (-1) 0 := by
  have := lm4_pos.ne'
  rcases s <;> rcases e <;> simp only [wl, wr, val, ls_l, ls_r, cv_f, cv_lt, cv_rt, og_t, og_f, sel_l, sel_r] <;>
    constructor <;> field_simp <;> ring

theorem lin_meas (k : Kn) : Measurable (lin k) := by
  rcases k with _ | ⟨s, e⟩ | t
  · exact line_meas
  · exact (Lib.N15_6.fieldGraph_graphPath (show (0 : ℝ) < 4 by norm_num) (Lib.N3_2.ordered_adj _ _)).1.comp (inn_meas s e)
  · exact measurable_const

/-- A node with a line of S44. -/
def Trk : Kn → Prop
  | .old _ => False
  | _ => True

theorem Trk.nl (h : Trk k) : ¬ k.Lf := by
  rcases k with _ | ⟨s, e⟩ | t
  · exact fun h => h
  · exact fun h => h
  · exact h.elim

theorem Trk.vk (h : Trk k) : k.Vk := by
  rcases k with _ | ⟨s, e⟩ | t
  · trivial
  · trivial
  · exact h.elim

/-- **The first line of the tree is the line of S44 of the field.** -/
theorem first_line (h : Trk k) (hδ : Dp δ) {N : Kernel Om HField} (hN : Ker k δ N) :
    ∀ᵐ q ∂((TK k δ).P ⊗ₘ N), q.1 [] = lin k q.2 := by
  have := hN.mar
  have hP := prob_k h.vk hδ
  have key : ∀ {x : ℝ × ℝ} {s σ l r : ℝ} (hf : Fits x s σ) (hs : k.spl = std x s σ) (h1 : wl x s σ = l) (h2 : wr x s σ = r)
      {L : HField → HField} (hL : Measurable L) (hLv : ∀ u (Φ : HTest), L u Φ = σ * (u Φ - s * ∫ z, Φ z)),
      ∀ᵐ q ∂((TK k δ).P ⊗ₘ N), q.1 [] = graphPath 4 (Word.adjacent l r) (L q.2) := by
    intro x s σ l r hf hs h1 h2 L hL hLv
    have h3 := line_law h.vk hδ h.nl hN hf hs hL hLv
    rw [h1, h2] at h3
    have h4 := (Lib.N15_6.fieldGraph_graphPath (show (0 : ℝ) < 4 by norm_num) (Lib.N3_2.ordered_adj l r)).2
    rw [← h3] at h4
    have hm : Measurable fun q : Om × HField => (q.1 [], L q.2) :=
      ((measurable_pi_apply []).comp measurable_fst).prodMk (hL.comp measurable_snd)
    filter_upwards [ae_of_ae_map hm.aemeasurable h4] with q hq using hq.symm
  rcases k with _ | ⟨s, e⟩ | t
  · exact key root_fits rfl wl0 wr0 (L := id) measurable_id fun u Φ => by simp
  · exact key (bd_fits s e) rfl (bd_wl s e).1 (bd_wl s e).2 (inn_meas s e) (inn_val s e)
  · exact h.elim

end CriticalFK.P609
