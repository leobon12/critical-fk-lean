import CriticalFK.P430Geo

/-! P430, part E: three marks by length are exchangeable. `Phi 0`: a third mark on the right bank; `Phi 1`: the closing mark moved to a mark
on the left bank; `Phi 2`: the opening mark moved there; each time with the length of the right bank up to the third (old) mark. After the
marks are taken by length (`P99.bead_id`), all three are the same integral over three points (`avg_eq`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430
open P99 (third)

def nuK : Kernel HField ℝ := ⟨nu, measurable_nu⟩

theorem sFinite_kernel {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (κ : Kernel α β) (h : ∀ a, IsFiniteMeasure (κ a)) :
    IsSFiniteKernel κ := by
  let S : ℕ → Set α := fun n => {a | (n : ℝ≥0∞) ≤ κ a univ ∧ κ a univ < n + 1}
  have hS : ∀ n, MeasurableSet (S n) := fun n =>
    (measurableSet_le measurable_const (κ.measurable_coe MeasurableSet.univ)).inter
      (measurableSet_lt (κ.measurable_coe MeasurableSet.univ) measurable_const)
  let η : ℕ → Kernel α β := fun n => Kernel.piecewise (hS n) κ 0
  have hf : ∀ n, IsFiniteKernel (η n) := fun n => ⟨n + 1, by finiteness, fun a => by
    show Kernel.piecewise (hS n) κ 0 a univ ≤ _
    rw [Kernel.piecewise_apply]
    split_ifs with ha
    · exact ha.2.le
    · simp⟩
  have e : κ = Kernel.sum η := by
    ext a B hB
    rw [Kernel.sum_apply' _ _ hB]
    have hl : κ a univ ≠ ⊤ := measure_ne_top _ _
    set m : ℕ := ⌊(κ a univ).toNNReal⌋₊ with hm
    have hr : ((κ a univ).toNNReal : ℝ≥0∞) = κ a univ := ENNReal.coe_toNNReal hl
    have ha : a ∈ S m := by
      constructor
      · rw [← hr]; exact_mod_cast Nat.floor_le (zero_le : 0 ≤ (κ a univ).toNNReal)
      · rw [← hr]; exact_mod_cast Nat.lt_floor_add_one (κ a univ).toNNReal
    rw [tsum_eq_single m fun n hn => ?_]
    · show _ = Kernel.piecewise (hS m) κ 0 a B
      rw [Kernel.piecewise_apply, ite_eq_left ha]
    · show Kernel.piecewise (hS n) κ 0 a B = 0
      rw [Kernel.piecewise_apply, ite_eq_right]
      · rfl
      · intro hn'
        refine hn ?_
        have h1 : (n : ℝ≥0) ≤ (κ a univ).toNNReal := by have := hn'.1; rw [← hr] at this; exact_mod_cast this
        have h2 : (κ a univ).toNNReal < n + 1 := by have := hn'.2; rw [← hr] at this; exact_mod_cast this
        exact ((Nat.floor_eq_iff zero_le).2 ⟨h1, h2⟩).symm
  rw [e]
  exact Kernel.isSFiniteKernel_sum (hκs := fun n => by have := hf n; infer_instance)

instance (h : HField) : IsFiniteMeasure (nuK h) := inferInstanceAs (IsFiniteMeasure (nu h))
instance : IsSFiniteKernel nuK := sFinite_kernel nuK fun _ => inferInstance

/-- Length of a set which depends on the field and on a point. -/
theorem measurable_len {A : Set ((HField × ℝ) × ℝ)} (hA : MeasurableSet A) : Measurable fun p : HField × ℝ => (nu p.1 {t | (p, t) ∈ A}).toReal := by
  refine ENNReal.measurable_toReal.comp ?_
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := nuK.comap Prod.fst measurable_fst) hA fun p => inferInstanceAs (IsFiniteMeasure (nu p.1))

theorem measurable_sh : Measurable fun p : HField × ℝ => sh p.1 p.2 :=
  S05M6.measurable_chg_family 2 (F := fun (c : ℝ) (z : ℂ) => z + (c : ℂ)) conf_sh fun _ _ => measurable_const.add Complex.measurable_ofReal

theorem meas_pos : MeasurableSet {t : ℝ | 0 < t} := measurableSet_lt measurable_const measurable_id

theorem meas_bet (x y : ℝ) : MeasurableSet {t : ℝ | x < t ∧ t < y} :=
  (measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const)

/-- The three integrands, `c` the third mark. -/
def In (F : Bead 2 × ℝ → ℝ≥0∞) : Fin 3 → HField × ℝ → ℝ≥0∞
  | 0 => fun p => if 0 < p.2 then F (Bead.of 2 p.1, (nu p.1 {t | 0 < t ∧ t < p.2}).toReal) else 0
  | 1 => fun p => if p.2 < 0 then F (Bead.of 2 (mv p.1 0 p.2), (nu p.1 {t | 0 < t}).toReal) else 0
  | 2 => fun p => if p.2 < 0 then F (Bead.of 2 (sh p.1 p.2), (nu p.1 {t | p.2 < t ∧ t < 0}).toReal) else 0

def Phi (F : Bead 2 × ℝ → ℝ≥0∞) (i : Fin 3) (h : HField) : ℝ≥0∞ := ∫⁻ c, In F i (h, c) ∂nu h

variable {F : Bead 2 × ℝ → ℝ≥0∞} (hF : Measurable F)
include hF

theorem measurable_In (i : Fin 3) : Measurable (In F i) := by
  have hb := Bead.measurable_of 2
  fin_cases i
  · refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) (hF.comp ((hb.comp measurable_fst).prodMk ?_)) measurable_const
    exact measurable_len (A := {q | 0 < q.2 ∧ q.2 < q.1.2}) ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd))
  · refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) (hF.comp ((hb.comp ?_).prodMk ?_)) measurable_const
    · exact (S24N9B.measurable_mv 2).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    · exact measurable_len (A := {q | 0 < q.2}) (measurableSet_lt measurable_const measurable_snd)
  · refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) (hF.comp ((hb.comp measurable_sh).prodMk ?_)) measurable_const
    exact measurable_len (A := {q | q.1.2 < q.2 ∧ q.2 < 0}) ((measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

theorem measurable_In_at (i : Fin 3) (h : HField) : Measurable fun c : ℝ => In F i (h, c) :=
  (measurable_In hF i).comp (measurable_const.prodMk measurable_id)

theorem measurable_Phi (i : Fin 3) : Measurable (Phi F i) :=
  Measurable.lintegral_kernel_prod_right' (κ := nuK) (measurable_In hF i)

/-- Dilations do not change the observations. -/
theorem Phi_dil (i : Fin 3) {s : ℝ} (hs : 0 < s) (h : HField) : Phi F i (dil s h) = Phi F i h := by
  have md : Measurable fun y : ℝ => y / s := measurable_id.div_const s
  have hp : ∀ t : ℝ, 0 < t / s ↔ 0 < t := fun t => div_pos_iff_of_pos_right hs
  have hn : ∀ t : ℝ, t / s < 0 ↔ t < 0 := fun t => by rw [div_lt_iff₀ hs, zero_mul]
  have hl : ∀ t u : ℝ, t / s < u / s ↔ t < u := fun t u => div_lt_div_iff_of_pos_right hs
  have key : ∀ (j : Fin 3) (c : ℝ), In F j (dil s h, c / s) = In F j (h, c) := by
    intro j c
    fin_cases j
    · show (if 0 < c / s then F (Bead.of 2 (dil s h), (nu (dil s h) {t | 0 < t ∧ t < c / s}).toReal) else 0) =
        if 0 < c then F (Bead.of 2 h, (nu h {t | 0 < t ∧ t < c}).toReal) else 0
      rw [nu_dil hs, Measure.map_apply md (meas_bet 0 (c / s)), bead_dil hs]
      simp only [preimage_ofPred_eq, hp, hl]
    · show (if c / s < 0 then F (Bead.of 2 (mv (dil s h) 0 (c / s)), (nu (dil s h) {t | 0 < t}).toReal) else 0) =
        if c < 0 then F (Bead.of 2 (mv h 0 c), (nu h {t | 0 < t}).toReal) else 0
      rw [nu_dil hs, Measure.map_apply md meas_pos, mv_dil hs]
      simp only [preimage_ofPred_eq, hp, hn]
    · show (if c / s < 0 then F (Bead.of 2 (sh (dil s h) (c / s)), (nu (dil s h) {t | c / s < t ∧ t < 0}).toReal) else 0) =
        if c < 0 then F (Bead.of 2 (sh h c), (nu h {t | c < t ∧ t < 0}).toReal) else 0
      rw [nu_dil hs, Measure.map_apply md (meas_bet (c / s) 0), sh_dil hs]
      simp only [preimage_ofPred_eq, hn, hl]
  unfold Phi
  rw [nu_dil hs h, lintegral_map (measurable_In_at hF i _) md]
  exact lintegral_congr fun c => key i c

/-- Marks `a`, `b`, the third mark `c` on the right bank, observed with the length from `a` to `c`. -/
def Kt (F : Bead 2 × ℝ → ℝ≥0∞) (h : HField) (a b c : ℝ) : ℝ≥0∞ :=
  if 0 < third a b c then F (Bead.of 2 (mv h a b), (nu h {t | 0 < cyc a t c}).toReal) else 0

omit hF in
theorem measurable_cyc : Measurable fun q : ℝ × ℝ × ℝ => cyc q.1 q.2.1 q.2.2 := by unfold cyc; fun_prop

theorem measurable_Kt (h : HField) : Measurable fun q : ℝ × ℝ × ℝ => Kt F h q.1 q.2.1 q.2.2 := by
  have m3 : Measurable fun q : ℝ × ℝ × ℝ => third q.1 q.2.1 q.2.2 := by unfold third; fun_prop
  refine Measurable.ite (measurableSet_lt measurable_const m3) (hF.comp (Measurable.prodMk ?_ (ENNReal.measurable_toReal.comp ?_))) measurable_const
  · exact (Bead.measurable_of 2).comp ((S24N9B.measurable_mv 2).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd.fst)))
  · have hA : MeasurableSet {q : (ℝ × ℝ × ℝ) × ℝ | 0 < cyc q.1.1 q.2 q.1.2.2} :=
      measurableSet_lt measurable_const (measurable_cyc.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)))
    exact measurable_measure_prodMk_left (ν := nu h) hA

/-- **The observation after the marks are taken at `a`, `b`** is one function of three points, in three orders. -/
theorem Phi_mv (h : HField) {a b : ℝ} (hab : a ≠ b) :
    Phi F 0 (mv h a b) = ∫⁻ c, Kt F h a b c ∂nu h ∧ Phi F 1 (mv h a b) = ∫⁻ c, Kt F h a c b ∂nu h ∧
      Phi F 2 (mv h a b) = ∫⁻ c, Kt F h c b a ∂nu h := by
  have mT : Measurable (third a b) := by unfold third; fun_prop
  have hn : ∀ x : ℝ, ∀ᵐ t ∂nu h, t ≠ x := fun x => (measure_eq_zero_iff_ae_notMem.1 (nu_atom h x)).mono fun t ht => ht
  have go : ∀ i, Phi F i (mv h a b) = ∫⁻ c, In F i (mv h a b, third a b c) ∂nu h := fun i => by
    unfold Phi
    rw [nu_mv, lintegral_map (measurable_In_at hF i _) mT]
  have len : ∀ {S B : Set ℝ}, MeasurableSet S → (∀ t, t ≠ b → (third a b t ∈ S ↔ t ∈ B)) → nu (mv h a b) S = nu h B := fun hS e => by
    rw [nu_mv, Measure.map_apply mT hS]
    refine measure_congr ?_
    filter_upwards [hn b] with t ht using propext (e t ht)
  refine ⟨?_, ?_, ?_⟩
  · rw [go]
    refine lintegral_congr_ae ?_
    filter_upwards [hn b] with c hcb
    show (if 0 < third a b c then F (Bead.of 2 (mv h a b), (nu (mv h a b) {t | 0 < t ∧ t < third a b c}).toReal) else 0) = Kt F h a b c
    unfold Kt
    split_ifs with h0
    · rw [len (B := {t | 0 < cyc a t c}) (meas_bet 0 _) fun t ht => ?_]
      have h1 := cyc_third a hab ht hcb
      rw [third_self] at h1
      show 0 < _ ∧ _ < _ ↔ 0 < cyc a t c
      rw [← h1]; unfold cyc
      rw [sub_zero, sub_zero, mul_pos_iff_of_pos_right h0]
      exact ⟨fun h => mul_pos h.1 (sub_pos.2 h.2), fun h => by
        rcases mul_pos_iff.1 h with h | h
        · exact ⟨h.1, sub_pos.1 h.2⟩
        · linarith [h.1, h.2]⟩
    · rfl
  · rw [go]
    refine lintegral_congr_ae ?_
    filter_upwards [hn a, hn b] with c hca hcb
    show (if third a b c < 0 then F (Bead.of 2 (mv (mv h a b) 0 (third a b c)), (nu (mv h a b) {t | 0 < t}).toReal) else 0) = Kt F h a c b
    unfold Kt
    simp only [third_swap hab hcb.symm hca.symm]
    split_ifs with h0
    · rw [len (B := {t | 0 < cyc a t b}) meas_pos fun t ht => cyc_zero hab ht,
        mv_mv h hab hcb.symm hca.symm]
    · rfl
  · rw [go]
    refine lintegral_congr_ae ?_
    filter_upwards [hn b] with c hcb
    show (if third a b c < 0 then F (Bead.of 2 (sh (mv h a b) (third a b c)), (nu (mv h a b) {t | third a b c < t ∧ t < 0}).toReal) else 0) =
      Kt F h c b a
    unfold Kt
    simp only [third_flip]
    split_ifs with h0
    · rw [len (B := {t | 0 < cyc c t a}) (meas_bet _ 0) fun t ht => ?_, sh_mv]
      have h1 := cyc_third a hcb ht hab
      rw [third_self] at h1
      show _ < _ ∧ _ < _ ↔ 0 < cyc c t a
      rw [← h1]; unfold cyc
      rw [zero_sub, zero_sub, mul_pos_iff_of_pos_right (neg_pos.2 h0)]
      exact ⟨fun h => mul_pos (sub_pos.2 h.1) (neg_pos.2 h.2), fun h => by
        rcases mul_pos_iff.1 h with h | h
        · exact ⟨sub_pos.1 h.1, neg_pos.1 h.2⟩
        · linarith [h.1, h.2]⟩
    · rfl

/-- **Exchange of the three marks**, for every field. -/
theorem avg_eq (h : HField) (i : Fin 3) :
    ∫⁻ b, ∫⁻ a, Phi F i (mv h a b) ∂nu h ∂nu h = ∫⁻ b, ∫⁻ a, ∫⁻ c, Kt F h a b c ∂nu h ∂nu h ∂nu h := by
  have hK := measurable_Kt hF h
  have ae1 : ∀ {G H : ℝ → ℝ → ℝ≥0∞}, (∀ a b, a ≠ b → G a b = H a b) → ∫⁻ b, ∫⁻ a, G a b ∂nu h ∂nu h = ∫⁻ b, ∫⁻ a, H a b ∂nu h ∂nu h :=
    fun e => lintegral_congr fun b => lintegral_congr_ae
      ((measure_eq_zero_iff_ae_notMem.1 (nu_atom h b)).mono fun a ha => e a b fun h => ha h)
  have m2 : ∀ (f : ℝ × ℝ → ℝ × ℝ × ℝ), Measurable f → Measurable fun q => Kt F h (f q).1 (f q).2.1 (f q).2.2 := fun f hf => hK.comp hf
  fin_cases i
  · exact ae1 fun a b hab => (Phi_mv hF h hab).1
  · refine (ae1 fun a b hab => (Phi_mv hF h hab).2.1).trans ?_
    have m3 : Measurable fun q : (ℝ × ℝ) × ℝ => Kt F h q.1.2 q.2 q.1.1 := hK.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))
    have m4 : Measurable fun q : (ℝ × ℝ) × ℝ => Kt F h q.1.1 q.1.2 q.2 := hK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    rw [lintegral_lintegral_swap (f := fun b a => ∫⁻ c, Kt F h a c b ∂nu h) (m3.lintegral_prod_right' (ν := nu h)).aemeasurable]
    refine Eq.trans (lintegral_congr fun a => ?_)
      (lintegral_lintegral_swap (f := fun a b => ∫⁻ c, Kt F h a b c ∂nu h) (m4.lintegral_prod_right' (ν := nu h)).aemeasurable)
    exact lintegral_lintegral_swap (f := fun b c => Kt F h a c b)
      (m2 (fun q => (a, q.2, q.1)) (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).aemeasurable
  · refine (ae1 fun a b hab => (Phi_mv hF h hab).2.2).trans (lintegral_congr fun b => ?_)
    exact lintegral_lintegral_swap (f := fun a c => Kt F h c b a)
      (m2 (fun q => (q.2, b, q.1)) (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable

open S04 P99 in
/-- **The three observations have the same mean** under the disk of length `s`. -/
theorem exch_s (hc : U4_2_local_chaos) (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) {s : ℝ} (hs : 0 < s)
    (H : ∀ᵐ h ∂diskHalfLaw 2 s, nu h = halfLength 2 h) (i : Fin 3) :
    ∫⁻ h, Phi F i h ∂diskHalfLaw 2 s = ∫⁻ h, Phi F 0 h ∂diskHalfLaw 2 s := by
  have hL : diskHalfLaw 2 s = stripNoiseLaw.map (half 2 s) := by rw [diskHalfLaw, shapeLaw, ite_eq_left rfl]; rfl
  have key : ∀ i, ∫⁻ h, Phi F i h ∂diskHalfLaw 2 s = ∫⁻ h, (ENNReal.ofReal s)⁻¹ * ((ENNReal.ofReal s)⁻¹ *
      ∫⁻ b, ∫⁻ a, ∫⁻ c, Kt F h a b c ∂nu h ∂nu h ∂nu h) ∂diskHalfLaw 2 s := fun i => by
    obtain ⟨φ, mφ, eφ⟩ := exists_onBead (measurable_Phi hF i) fun t ht h => Phi_dil hF i ht h
    have h4 := bead_id hc h2 h3 hs mφ
    simp only [eφ] at h4
    rw [hL] at H ⊢
    refine h4.trans (lintegral_congr_ae ?_)
    filter_upwards [H, half_good hc h2 h3 hs] with h e1 e2
    rw [e2.1, ← e1, ← avg_eq hF h i, lintegral_smul_measure]
    simp only [lintegral_smul_measure, smul_eq_mul]
    have m : Measurable fun b => ∫⁻ a, Phi F i (mv h a b) ∂nu h :=
      Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => Phi F i (mv h q.2 q.1)) ((measurable_Phi hF i).comp
        ((S24N9B.measurable_mv 2).comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))))
    rw [lintegral_const_mul _ m]
  rw [key i, key 0]

end CriticalFK.P430
