import CriticalFK.P290Match

/-! P290, 36: a test whose positions are moved by at most `η`; the functional of a chain is squeezed between two functionals of a part. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per)

/-- The values after shifts of at most `η`. -/
def shS (g : BeadTest) (η : ℝ) (x : ℝ × S04.DiskState) : Set ℝ := (fun τ : ℝ => g.fn (x.1 + τ, x.2)) '' Icc 0 η

theorem shS_cpt (g : BeadTest) (η : ℝ) (x : ℝ × S04.DiskState) : IsCompact (shS g η x) :=
  isCompact_Icc.image (g.cont.comp ((continuous_const.add continuous_id).prodMk continuous_const))

theorem shS_mem (g : BeadTest) {η : ℝ} (x : ℝ × S04.DiskState) {τ : ℝ} (h : τ ∈ Icc 0 η) : g.fn (x.1 + τ, x.2) ∈ shS g η x := ⟨τ, h, rfl⟩

theorem shS_ne (g : BeadTest) {η : ℝ} (hη : 0 ≤ η) (x : ℝ × S04.DiskState) : (shS g η x).Nonempty := ⟨_, shS_mem g x ⟨le_rfl, hη⟩⟩

theorem shS_zero (g : BeadTest) {η : ℝ} (hη : 0 ≤ η) {t : ℝ} {d : S04.DiskState} (h : (d.2.2 : Measure ℂ).real univ ≤ g.cut) : shS g η (t, d) = {0} := by
  ext y; constructor
  · rintro ⟨τ, -, rfl⟩; exact g.small _ _ h
  · rintro rfl; exact ⟨0, ⟨le_rfl, hη⟩, g.small _ _ h⟩

/-- The largest value after a small shift. -/
def upT (g : BeadTest) (η : ℝ) (hη : 0 ≤ η) : BeadTest where
  fn x := sSup (shS g η x)
  cont := isCompact_Icc.continuous_sSup (f := fun (x : ℝ × S04.DiskState) (τ : ℝ) => g.fn (x.1 + τ, x.2))
    (g.cont.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd))
  bdd := by
    obtain ⟨C, hC⟩ := g.bdd
    exact ⟨C, fun x => csSup_le (shS_ne g hη x) (by rintro _ ⟨τ, -, rfl⟩; exact hC _)⟩
  nonneg x := (g.nonneg _).trans (le_csSup (shS_cpt g η x).bddAbove (shS_mem g x ⟨le_rfl, hη⟩))
  cut := g.cut
  cut_pos := g.cut_pos
  small t d h := by rw [shS_zero g hη h, csSup_singleton]

/-- The smallest value after a small shift. -/
def dnT (g : BeadTest) (η : ℝ) (hη : 0 ≤ η) : BeadTest where
  fn x := sInf (shS g η x)
  cont := isCompact_Icc.continuous_sInf (f := fun (x : ℝ × S04.DiskState) (τ : ℝ) => g.fn (x.1 + τ, x.2))
    (g.cont.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd))
  bdd := by
    obtain ⟨C, hC⟩ := g.bdd
    exact ⟨C, fun x => (csInf_le (shS_cpt g η x).bddBelow (shS_mem g x ⟨le_rfl, hη⟩)).trans (hC _)⟩
  nonneg x := le_csInf (shS_ne g hη x) (by rintro _ ⟨τ, -, rfl⟩; exact g.nonneg _)
  cut := g.cut
  cut_pos := g.cut_pos
  small t d h := by rw [shS_zero g hη h, csInf_singleton]

theorem le_up (g : BeadTest) {η : ℝ} (hη : 0 ≤ η) (x : ℝ × S04.DiskState) {τ : ℝ} (h : τ ∈ Icc 0 η) : g.fn (x.1 + τ, x.2) ≤ (upT g η hη).fn x :=
  le_csSup (shS_cpt g η x).bddAbove (shS_mem g x h)
theorem dn_le (g : BeadTest) {η : ℝ} (hη : 0 ≤ η) (x : ℝ × S04.DiskState) {τ : ℝ} (h : τ ∈ Icc 0 η) : (dnT g η hη).fn x ≤ g.fn (x.1 + τ, x.2) :=
  csInf_le (shS_cpt g η x).bddBelow (shS_mem g x h)

/-- The moved tests converge. -/
theorem sh_close (g : BeadTest) (x : ℝ × S04.DiskState) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ η, ∀ hη : 0 ≤ η, η < δ →
    |(upT g η hη).fn x - g.fn x| ≤ ε ∧ |(dnT g η hη).fn x - g.fn x| ≤ ε := by
  have hc : Continuous fun τ : ℝ => g.fn (x.1 + τ, x.2) := g.cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)
  obtain ⟨δ, h1, h2⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ, h1, fun η hη h => ?_⟩
  have h3 : ∀ y ∈ shS g η x, |y - g.fn x| ≤ ε := by
    rintro _ ⟨τ, hτ, rfl⟩
    have := h2 (x := τ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; exact hτ.2.trans_lt h)
    rw [Real.dist_eq, add_zero] at this
    exact this.le
  exact ⟨h3 _ ((shS_cpt g η x).sSup_mem (shS_ne g hη x)), h3 _ ((shS_cpt g η x).sInf_mem (shS_ne g hη x))⟩

/-! ## The squeeze -/

/-- The value of one bead. -/
def vl (γ : ℝ) (t : Side) (g : BeadTest) (R : RawChain HField) (m : ℕ) : ℝ := (R m).elim 0 fun p => g.fn ((chainStart γ R t m).toReal, state γ p.2)

theorem laplace_vl (γ : ℝ) (t : Side) (g : BeadTest) (R : RawChain HField) : laplace γ t g R = Real.exp (-∑' m, vl γ t g R m) := rfl

variable {γ : ℝ} {M : NSet γ}

theorem vl_zero {R : RawChain HField} (H : AllIn M R) (t : Side) (g : BeadTest) {m : ℕ} (h : (per γ (fieldAt R m)).toReal ≤ g.cut) : vl γ t g R m = 0 := by
  unfold vl
  cases hm : R m with
  | none => rfl
  | some p =>
    rw [P285.fieldAt_eq, hm] at h
    exact g.small _ _ (by rw [state_mass (H m p hm)]; exact h)

theorem vl_supp {R : RawChain HField} (H : AllIn M R) (t : Side) (g : BeadTest) (hf : {m | m ∈ occ R ∧ g.cut ≤ (per γ (fieldAt R m)).toReal}.Finite) :
    Summable (vl γ t g R) := by
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun m hm => ?_
  by_cases h : m ∈ occ R
  · exact vl_zero H t g (not_le.1 fun k => hm (hf.mem_toFinset.2 ⟨h, k⟩)).le
  · unfold vl; rw [Option.not_isSome_iff_eq_none.1 h]; rfl

/-- The part of a chain with the numbers in `K`. -/
def pt' (R : RawChain HField) (K : ℕ → Prop) : RawChain HField := fun m => if K m then R m else none

theorem pt_occ {R : RawChain HField} {K : ℕ → Prop} {m : ℕ} (h : m ∈ occ (pt' R K)) : m ∈ occ R ∧ K m := by
  by_cases k : K m
  · refine ⟨?_, k⟩
    have h : (pt' R K m).isSome := h
    unfold pt' at h; rwa [ite_eq_left k] at h
  · have h : (pt' R K m).isSome := h
    unfold pt' at h; rw [ite_eq_right k] at h; simp at h

theorem pt_val {R : RawChain HField} {K : ℕ → Prop} {m : ℕ} (h : K m) : pt' R K m = R m := ite_eq_left h
theorem pt_field {R : RawChain HField} {K : ℕ → Prop} {m : ℕ} (h : K m) : fieldAt (pt' R K) m = fieldAt R m := by
  rw [P285.fieldAt_eq, P285.fieldAt_eq, pt_val h]
theorem pt_lab {R : RawChain HField} {K : ℕ → Prop} {m : ℕ} (h : K m) : lab (pt' R K) m = lab R m := by unfold lab; rw [pt_val h]

theorem AllIn.pt {R : RawChain HField} (H : AllIn M R) (K : ℕ → Prop) : AllIn M (pt' R K) := fun m p h => by
  have h1 := (pt_occ (R := R) (K := K) (m := m) (by show (_ : Option _).isSome = true; rw [h]; rfl)).2
  rw [pt_val h1] at h; exact H m p h

/-- The starts in a part. -/
theorem pt_start (R : RawChain HField) (K : ℕ → Prop) (t : Side) {m : ℕ} (hm : K m) :
    chainStart γ (pt' R K) t m ≤ chainStart γ R t m ∧
      chainStart γ R t m ≤ chainStart γ (pt' R K) t m + ∑' j, if j ∈ occ R ∧ ¬ K j then len γ t (fieldAt R j) else 0 := by
  unfold chainStart
  constructor
  · refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases h : (pt' R K j).isSome ∧ lab (pt' R K) j < lab (pt' R K) m
    · have h1 := pt_occ (R := R) (K := K) (m := j) h.1
      have h2 := h.2
      rw [pt_lab h1.2, pt_lab hm] at h2
      rw [ite_eq_left h, ite_eq_left ⟨h1.1, h2⟩, pt_field h1.2]
    · rw [ite_eq_right h]; exact zero_le
  · rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases h : (R j).isSome ∧ lab R j < lab R m
    · rw [ite_eq_left h]
      by_cases k : K j
      · rw [ite_eq_left (show (pt' R K j).isSome ∧ lab (pt' R K) j < lab (pt' R K) m by rw [pt_val k, pt_lab k, pt_lab hm]; exact h), pt_field k]
        exact self_le_add_right _ _
      · rw [ite_eq_left (show j ∈ occ R ∧ ¬ K j from ⟨h.1, k⟩)]
        exact self_le_add_left _ _
    · rw [ite_eq_right h]; exact zero_le

/-- **The squeeze.** The beads outside the part are small and their total length along `t` is at most `η`. -/
theorem squeeze {R : RawChain HField} (H : AllIn M R) (K : ℕ → Prop) (t : Side) (g : BeadTest) {η : ℝ} (hη : 0 ≤ η)
    (hf : {m | m ∈ occ R ∧ g.cut ≤ (per γ (fieldAt R m)).toReal}.Finite) (h1 : ∀ m ∈ occ R, ¬ K m → (per γ (fieldAt R m)).toReal ≤ g.cut)
    (h2 : ∑' j, (if j ∈ occ R ∧ ¬ K j then len γ t (fieldAt R j) else 0) ≤ ENNReal.ofReal η) (h3 : chainLen γ t R ≠ ⊤) :
    laplace γ t (upT g η hη) (pt' R K) ≤ laplace γ t g R ∧ laplace γ t g R ≤ laplace γ t (dnT g η hη) (pt' R K) := by
  have hf' : {m | m ∈ occ (pt' R K) ∧ g.cut ≤ (per γ (fieldAt (pt' R K) m)).toReal}.Finite := hf.subset fun m hm => by
    have := pt_occ hm.1
    refine ⟨this.1, ?_⟩
    have h := hm.2
    rwa [pt_field this.2] at h
  have key : ∀ m, vl γ t (dnT g η hη) (pt' R K) m ≤ vl γ t g R m ∧ vl γ t g R m ≤ vl γ t (upT g η hη) (pt' R K) m := fun m => by
    by_cases k : K m
    · unfold vl
      rw [pt_val k]
      cases hm : R m with
      | none => exact ⟨le_rfl, le_rfl⟩
      | some p =>
        obtain ⟨a1, a2⟩ := pt_start (γ := γ) R K t k
        have b1 : chainStart γ R t m ≠ ⊤ := by
          refine ne_top_of_le_ne_top h3 ?_
          rw [chainLen_occ]
          refine ENNReal.tsum_le_tsum fun j => ?_
          by_cases h : (R j).isSome ∧ lab R j < lab R m
          · rw [ite_eq_left h, ite_eq_left (show j ∈ occ R from h.1)]
          · rw [ite_eq_right h]; exact zero_le
        have b2 := ne_top_of_le_ne_top b1 a1
        have c1 : (chainStart γ (pt' R K) t m).toReal ≤ (chainStart γ R t m).toReal := ENNReal.toReal_mono b1 a1
        have c2 : (chainStart γ R t m).toReal ≤ (chainStart γ (pt' R K) t m).toReal + η := by
          have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨b2, ENNReal.ofReal_ne_top⟩) (a2.trans (add_le_add le_rfl h2))
          rwa [ENNReal.toReal_add b2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη] at this
        have hτ : (chainStart γ R t m).toReal - (chainStart γ (pt' R K) t m).toReal ∈ Icc 0 η := ⟨by linarith, by linarith⟩
        have e1 := dn_le g hη ((chainStart γ (pt' R K) t m).toReal, state γ p.2) hτ
        have e2 := le_up g hη ((chainStart γ (pt' R K) t m).toReal, state γ p.2) hτ
        simp only [add_sub_cancel] at e1 e2
        exact ⟨e1, e2⟩
    · have e1 : ∀ g' : BeadTest, vl γ t g' (pt' R K) m = 0 := fun g' => by unfold vl pt'; rw [ite_eq_right k]; rfl
      have e2 : vl γ t g R m = 0 := by
        by_cases hm : m ∈ occ R
        · exact vl_zero H t g (h1 m hm k)
        · unfold vl; rw [Option.not_isSome_iff_eq_none.1 hm]; rfl
      rw [e1, e1, e2]; exact ⟨le_rfl, le_rfl⟩
  have s0 := vl_supp H t g hf
  have s1 : Summable (vl γ t (upT g η hη) (pt' R K)) := vl_supp (H.pt K) t (upT g η hη) hf'
  have s2 : Summable (vl γ t (dnT g η hη) (pt' R K)) := vl_supp (H.pt K) t (dnT g η hη) hf'
  simp only [laplace_vl]
  exact ⟨Real.exp_le_exp.2 (neg_le_neg (s0.tsum_le_tsum (fun m => (key m).2) s1)), Real.exp_le_exp.2 (neg_le_neg (s2.tsum_le_tsum (fun m => (key m).1) s0))⟩

/-- The functionals of the moved tests converge. -/
theorem lap_sh {R : RawChain HField} (H : AllIn M R) (t : Side) (g : BeadTest) (hf : {m | m ∈ occ R ∧ g.cut ≤ (per γ (fieldAt R m)).toReal}.Finite)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (h : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => laplace γ t (upT g (η n) (hη n)) R) atTop (𝓝 (laplace γ t g R)) ∧
      Tendsto (fun n => laplace γ t (dnT g (η n) (hη n)) R) atTop (𝓝 (laplace γ t g R)) := by
  have key : ∀ G : ℕ → BeadTest, (∀ n, (G n).cut = g.cut) → (∀ x, Tendsto (fun n => (G n).fn x) atTop (𝓝 (g.fn x))) →
      Tendsto (fun n => laplace γ t (G n) R) atTop (𝓝 (laplace γ t g R)) := fun G e hG => by
    have z : ∀ g' : BeadTest, g'.cut = g.cut → ∑' m, vl γ t g' R m = ∑ m ∈ hf.toFinset, vl γ t g' R m := fun g' e' => by
      refine tsum_eq_sum fun m hm => ?_
      by_cases h : m ∈ occ R
      · exact vl_zero H t g' (by rw [e']; exact (not_le.1 fun k => hm (hf.mem_toFinset.2 ⟨h, k⟩)).le)
      · unfold vl; rw [Option.not_isSome_iff_eq_none.1 h]; rfl
    simp only [laplace_vl, z g rfl, fun n => z (G n) (e n)]
    refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg (tendsto_finsetSum _ fun m _ => ?_))
    unfold vl
    cases R m with
    | none => exact tendsto_const_nhds
    | some p => exact hG _
  have hx : ∀ x, ∀ ε > 0, ∀ᶠ n in atTop, |(upT g (η n) (hη n)).fn x - g.fn x| ≤ ε ∧ |(dnT g (η n) (hη n)).fn x - g.fn x| ≤ ε := fun x ε hε => by
    obtain ⟨δ, h1, h2⟩ := sh_close g x hε
    filter_upwards [h.eventually (gt_mem_nhds h1)] with n hn using h2 _ _ hn
  exact ⟨key _ (fun _ => rfl) fun x => Metric.tendsto_nhds.2 fun ε hε => (hx x _ (half_pos hε)).mono fun n hn => hn.1.trans_lt (half_lt_self hε),
    key _ (fun _ => rfl) fun x => Metric.tendsto_nhds.2 fun ε hε => (hx x _ (half_pos hε)).mono fun n hn => hn.2.trans_lt (half_lt_self hε)⟩

end CriticalFK.P290
