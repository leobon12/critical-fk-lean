import CriticalFK.P459Law

/-! # P459, part 3: the two sides of `cornerMix` are two bridges with a common length -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

/-- The conclusion of `Q11_pair` for one choice of the masses. -/
def PairLaw (n1 : ℝ → ℝ → ℝ≥0∞) (M : ℝ × ℝ → Measure SidePath) (k : ℝ≥0∞) : Prop :=
  ∀ (G : (S07.Side → ℝ) × ℝ → ℝ≥0∞) (F : S07.Side → (ℝ → ℝ) → ℝ≥0∞), Measurable G → (∀ s, Measurable (F s)) →
    ∫⁻ q, G (q.1, (Real.pi / 2) * q.2.1.toReal) * ∏ s, F s (trunkPath q.2 s) ∂cornerMix =
      k * ∫⁻ z in univ.pi fun _ : S07.Side => Ioi (0 : ℝ), ∫⁻ T in Ioi 0,
        G (z, T) * ∏ s, (n1 (z s) T * ∫⁻ x, F s (onLine x.val) ∂M (z s, T))

abbrev Tr := (ℝ × ℝ) × ℝ

/-- Two measures which are finite on the pieces `A n` and agree on boxes are equal. -/
theorem ext_boxes {W S : Type} [MeasurableSpace W] [MeasurableSpace S] {m m' : Measure (W × S × S)} {A : ℕ → Set W}
    (hA : ∀ n, MeasurableSet (A n)) (hfin : ∀ n, m' (A n ×ˢ univ) < ⊤) (hnull : m' ((⋃ n, A n)ᶜ ×ˢ univ) = 0)
    (h : ∀ C : Set W, MeasurableSet C → ∀ B B' : Set S, MeasurableSet B → MeasurableSet B' → m (C ×ˢ B ×ˢ B') = m' (C ×ˢ B ×ˢ B')) :
    m = m' := by
  have hu : ∀ C : Set W, MeasurableSet C → m (C ×ˢ univ) = m' (C ×ˢ univ) := fun C hC => by
    have := h C hC univ univ .univ .univ
    rwa [univ_prod_univ] at this
  let s : Option ℕ → Set (W × S × S) := fun o => o.elim ((⋃ n, A n)ᶜ ×ˢ univ) fun n => A n ×ˢ univ
  have hs : ⋃ o, s o = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases hp : p.1 ∈ ⋃ n, A n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨some n, hn, trivial⟩
    · exact mem_iUnion.2 ⟨none, hp, trivial⟩
  refine Measure.ext_of_iUnion_eq_univ hs fun o => ?_
  rcases o with _ | n
  · rw [Measure.restrict_eq_zero.2 (show m (s none) = 0 from (hu _ (MeasurableSet.iUnion hA).compl).trans hnull),
      Measure.restrict_eq_zero.2 (show m' (s none) = 0 from hnull)]
  · have hf : IsFiniteMeasure (m.restrict (s (some n))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hu _ (hA n)).trans_lt (hfin n)⟩
    refine Measure.ext_prod₃ fun {C B B'} hC hB hB' => ?_
    rw [Measure.restrict_apply (hC.prod (hB.prod hB')), Measure.restrict_apply (hC.prod (hB.prod hB'))]
    have e : C ×ˢ B ×ˢ B' ∩ s (some n) = (C ∩ A n) ×ˢ B ×ˢ B' := by
      ext p
      simp only [s, Option.elim, mem_inter_iff, mem_prod, mem_univ, and_true]
      tauto
    rw [e]
    exact h _ (hC.inter (hA n)) _ _ hB hB'

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SidePath} {M : ℝ × ℝ → Measure SidePath}

/-- Starts and common length first, then the two paths. -/
def re (p : Tr × SidePath × SidePath) : Pt × Pt := (((p.1.1.1, p.1.2), p.2.1), ((p.1.1.2, p.1.2), p.2.2))

lemma measurable_re : Measurable re := by unfold re; fun_prop

def kerTwo (hM : IsBridge n1 μ M) : Kernel Tr (SidePath × SidePath) :=
  ((ker hM).comap (fun w : Tr => (w.1.1, w.2)) (by fun_prop)) ×ₖ ((ker hM).comap (fun w : Tr => (w.1.2, w.2)) (by fun_prop))

instance (hM : IsBridge n1 μ M) : IsMarkovKernel (kerTwo hM) := by unfold kerTwo; infer_instance

def base (n1 : ℝ → ℝ → ℝ≥0∞) : Measure Tr := ((half.prod half).prod half).withDensity fun w => n1 w.1.1 w.2 * n1 w.1.2 w.2

instance : SFinite (base n1) := by unfold base; infer_instance

def lawTwo (hM : IsBridge n1 μ M) : Measure (Tr × SidePath × SidePath) := base n1 ⊗ₘ kerTwo hM

lemma measurable_dens (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) :
    Measurable fun w : Tr => n1 w.1.1 w.2 * n1 w.1.2 w.2 :=
  (hn.comp (by fun_prop : Measurable fun w : Tr => (w.1.1, w.2))).mul (hn.comp (by fun_prop : Measurable fun w : Tr => (w.1.2, w.2)))

lemma lintegral_lawTwo (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {F : Pt × Pt → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ p, F (re p) ∂lawTwo hM = two n1 M F := by
  have hF' : Measurable fun p => F (re p) := hF.comp measurable_re
  have h1 : Measurable fun w : Tr => ∫⁻ p, F (re (w, p)) ∂kerTwo hM w := hF'.lintegral_kernel_prod_right'
  have h2 : Measurable fun w : Tr => n1 w.1.1 w.2 * n1 w.1.2 w.2 * ∫⁻ p, F (re (w, p)) ∂kerTwo hM w := (measurable_dens hn).mul h1
  rw [lawTwo, Measure.lintegral_compProd hF', base]
  refine (lintegral_withDensity_eq_lintegral_mul _ (measurable_dens hn) h1).trans ?_
  refine (lintegral_prod_symm' _ h2).trans (lintegral_congr fun T => ?_)
  refine (lintegral_prod _ (h2.comp measurable_prodMk_right).aemeasurable).trans ?_
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  show n1 a T * n1 b T * _ = _
  rw [mul_assoc]
  congr 2
  exact Kernel.lintegral_prod _ _ _ (hF'.comp measurable_prodMk_left)

/-- The integral over the starts as functions on the sides, for products. -/
lemma two_prod (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {G : (S07.Side → ℝ) × ℝ → ℝ≥0∞}
    (hG : Measurable G) {g : S07.Side → Pt → ℝ≥0∞} (hg : ∀ s, Measurable (g s)) :
    ∫⁻ z in univ.pi fun _ : S07.Side => Ioi (0 : ℝ), ∫⁻ T in Ioi 0,
        G (z, T) * ∏ s, (n1 (z s) T * ∫⁻ x, g s ((z s, T), x) ∂M (z s, T)) =
      two n1 M fun p => G (both (p.1.1.1, p.2.1.1), p.1.1.2) * (g .left p.1 * g .right p.2) := by
  have := hM.prob
  have m1 : ∀ s, Measurable fun p : ℝ × ℝ => n1 p.1 p.2 * ∫⁻ x, g s (p, x) ∂M p := fun s =>
    hn.mul ((hg s).lintegral_kernel_prod_right' (κ := ker hM))
  have m2 : Measurable fun p : (S07.Side → ℝ) × ℝ => G p * ∏ s, (n1 (p.1 s) p.2 * ∫⁻ x, g s ((p.1 s, p.2), x) ∂M (p.1 s, p.2)) :=
    hG.mul (Finset.measurable_prod _ fun s _ => Measurable.comp (g := fun p : ℝ × ℝ => n1 p.1 p.2 * ∫⁻ x, g s (p, x) ∂M p)
      (f := fun p : (S07.Side → ℝ) × ℝ => (p.1 s, p.2)) (m1 s) (((measurable_pi_apply s).comp measurable_fst).prodMk measurable_snd))
  have m3 : Measurable fun w : Tr => G (both w.1, w.2) * ∏ s, (n1 (both w.1 s) w.2 * ∫⁻ x, g s ((both w.1 s, w.2), x) ∂M (both w.1 s, w.2)) :=
    m2.comp ((measurable_both.comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_side m2.lintegral_prod_right']
  rw [lintegral_lintegral_swap (f := fun (p : ℝ × ℝ) (T : ℝ) => G (both p, T) *
    ∏ s, (n1 (both p s) T * ∫⁻ x, g s ((both p s, T), x) ∂M (both p s, T))) m3.aemeasurable]
  refine lintegral_congr fun T => ?_
  refine (lintegral_prod _ (m3.comp measurable_prodMk_right).aemeasurable).trans ?_
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  have i1 : Measurable fun x : SidePath => g .left ((a, T), x) := (hg _).comp measurable_prodMk_left
  have i2 : Measurable fun x : SidePath => g .right ((b, T), x) := (hg _).comp measurable_prodMk_left
  have e : ∫⁻ x, ∫⁻ y, G (both (a, b), T) * (g .left ((a, T), x) * g .right ((b, T), y)) ∂M (b, T) ∂M (a, T) =
      G (both (a, b), T) * ((∫⁻ x, g .left ((a, T), x) ∂M (a, T)) * ∫⁻ y, g .right ((b, T), y) ∂M (b, T)) := by
    rw [← lintegral_mul_const _ i1, ← lintegral_const_mul _ (i1.mul_const _)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul _ (i2.const_mul _), lintegral_const_mul _ i2]
  refine Eq.trans (congrArg (G (both (a, b), T) * ·) (prod_side fun s : S07.Side =>
    n1 (both (a, b) s) T * ∫⁻ x, g s ((both (a, b) s, T), x) ∂M (both (a, b) s, T))) ?_
  refine Eq.trans ?_ (congrArg (fun u => n1 a T * (n1 b T * u)) e).symm
  show G (both (a, b), T) * ((n1 a T * ∫⁻ x, g .left ((a, T), x) ∂M (a, T)) * (n1 b T * ∫⁻ x, g .right ((b, T), x) ∂M (b, T))) = _
  ring

/-- The pieces on which the law is finite. -/
def piece (n1 : ℝ → ℝ → ℝ≥0∞) (n : ℕ) : Set Tr :=
  (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) ×ˢ Icc (-(n : ℝ)) n ∩ {w | n1 w.1.1 w.2 ≤ n ∧ n1 w.1.2 w.2 ≤ n}

lemma measurable_piece (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (n : ℕ) : MeasurableSet (piece n1 n) :=
  ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc).inter
    ((measurableSet_le (hn.comp (by fun_prop : Measurable fun w : Tr => (w.1.1, w.2))) measurable_const).inter
      (measurableSet_le (hn.comp (by fun_prop : Measurable fun w : Tr => (w.1.2, w.2))) measurable_const))

lemma lawTwo_fst (hM : IsBridge n1 μ M) {C : Set Tr} (hC : MeasurableSet C) : lawTwo hM (C ×ˢ univ) = base n1 C := by
  rw [lawTwo, Measure.compProd_apply_prod hC .univ]
  simp

lemma piece_finite (hM : IsBridge n1 μ M) (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (n : ℕ) :
    lawTwo hM (piece n1 n ×ˢ univ) < ⊤ := by
  rw [lawTwo_fst hM (measurable_piece hn n), base, withDensity_apply _ (measurable_piece hn n)]
  have hfin : half (Icc (-(n : ℝ)) n) < ⊤ := (Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top
  calc _ ≤ ∫⁻ _ in piece n1 n, (n : ℝ≥0∞) * n ∂(half.prod half).prod half :=
        setLIntegral_mono measurable_const fun w hw => mul_le_mul' hw.2.1 hw.2.2
    _ = (n : ℝ≥0∞) * n * ((half.prod half).prod half) (piece n1 n) := by rw [setLIntegral_const]
    _ ≤ (n : ℝ≥0∞) * n * ((half.prod half).prod half) ((Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) ×ˢ Icc (-(n : ℝ)) n) := by
        gcongr; exact inter_subset_left
    _ < ⊤ := by
        rw [Measure.prod_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (ENNReal.natCast_lt_top n))
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top hfin hfin) hfin)

lemma mass_finite {n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} (hm : Masses n1 n3 c) : ∀ᵐ p ∂half.prod half, n1 p.1 p.2 < ⊤ := by
  obtain ⟨Φ, -, -, h⟩ := hm.exponent 1 1 zero_le_one zero_le_one (by norm_num)
  have hg : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(1 * p.1 + 1 * p.2))) * n1 p.1 p.2 :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(1 * p.1 + 1 * p.2)))).mul hm.meas1
  have h1 : ∫⁻ p, ENNReal.ofReal (Real.exp (-(1 * p.1 + 1 * p.2))) * n1 p.1 p.2 ∂half.prod half ≠ ⊤ := by
    rw [lintegral_prod _ hg.aemeasurable]; exact h ▸ ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top hg h1] with p hp
  exact ENNReal.lt_top_of_mul_ne_top_right hp.ne (by simp [Real.exp_pos])

lemma pieces_null {n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} (hm : Masses n1 n3 c) (hM : IsBridge n1 μ M) :
    lawTwo hM ((⋃ n, piece n1 n)ᶜ ×ˢ univ) = 0 := by
  rw [lawTwo_fst hM (MeasurableSet.iUnion (measurable_piece hm.meas1)).compl, base]
  refine withDensity_absolutelyContinuous _ _ ?_
  have hf := mass_finite hm
  have hf' : ∀ᵐ p ∂half.prod half, n1 p.2 p.1 < ⊤ :=
    (Measure.measurePreserving_swap (μ := half) (ν := half)).quasiMeasurePreserving.ae hf
  have h1 : ∀ᵐ T ∂half, ∀ᵐ a ∂half, n1 a T < ⊤ := Measure.ae_ae_of_ae_prod hf'
  have hS : MeasurableSet {p : ℝ × ℝ × ℝ | n1 p.2.1 p.1 < ⊤ ∧ n1 p.2.2 p.1 < ⊤} :=
    (measurableSet_lt (hm.meas1.comp (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ => (p.2.1, p.1))) measurable_const).inter
      (measurableSet_lt (hm.meas1.comp (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ => (p.2.2, p.1))) measurable_const)
  have h2 : ∀ᵐ p ∂half.prod (half.prod half), n1 p.2.1 p.1 < ⊤ ∧ n1 p.2.2 p.1 < ⊤ :=
    (Measure.ae_prod_iff_ae_ae hS).2 (h1.mono fun T hT =>
      ((Measure.quasiMeasurePreserving_fst (μ := half) (ν := half)).ae hT).and
        ((Measure.quasiMeasurePreserving_snd (μ := half) (ν := half)).ae hT))
  have h3 : ∀ᵐ w ∂(half.prod half).prod half, n1 w.1.1 w.2 < ⊤ ∧ n1 w.1.2 w.2 < ⊤ :=
    (Measure.measurePreserving_swap (μ := half.prod half) (ν := half)).quasiMeasurePreserving.ae h2
  have : ∀ᵐ w ∂(half.prod half).prod half, w ∈ ⋃ n, piece n1 n := by
    filter_upwards [h3] with w hw
    obtain ⟨h1, h2⟩ := hw
    obtain ⟨n, hn⟩ := exists_nat_ge (max (max |w.1.1| |w.1.2|) (max |w.2| (max (n1 w.1.1 w.2).toReal (n1 w.1.2 w.2).toReal)))
    simp only [max_le_iff] at hn
    have hc : ∀ x : ℝ≥0∞, x < ⊤ → x.toReal ≤ n → x ≤ n := fun x hx h => by
      rw [← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h
    exact mem_iUnion.2 ⟨n, ⟨⟨abs_le.1 hn.1.1, abs_le.1 hn.1.2⟩, abs_le.1 hn.2.1⟩, hc _ h1 hn.2.2.1, hc _ h2 hn.2.2.2⟩
  exact this

/-- **The law of the two sides.** -/
theorem sides_law {n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} (hm : Masses n1 n3 c) (hM : IsBridge n1 μ M) {k : ℝ≥0∞} (hk : k < ⊤)
    (h : PairLaw n1 M k) {F : Pt × Pt → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (smp .left q, smp .right q) ∂cornerMix = k * two n1 M F := by
  have hn := hm.meas1
  let R : (S07.Side → ℝ) × S07.CornerPath → Tr × SidePath × SidePath := fun q =>
    (((q.1 .left, q.1 .right), Real.pi / 2 * q.2.1.toReal), sideOf q.2 .left, sideOf q.2 .right)
  have hR : Measurable R := by
    have h1 := (measurable_smp .left).prodMk (measurable_smp .right)
    exact (((h1.fst.fst.fst).prodMk (h1.snd.fst.fst)).prodMk (h1.fst.fst.snd)).prodMk ((h1.fst.snd).prodMk (h1.snd.snd))
  have key : cornerMix.map R = k • lawTwo hM := by
    refine ext_boxes (measurable_piece hn) (fun n => ?_) ?_ fun C hC B B' hB hB' => ?_
    · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hk (piece_finite hM hn n)
    · rw [Measure.smul_apply, pieces_null hm hM, smul_zero]
    · have hBB : ∀ s : S07.Side, ∃ D : Set (ℝ≥0 → ℝ), MeasurableSet D ∧ Subtype.val ⁻¹' D = (match s with | .left => B | .right => B') := by
        rintro (_ | _)
        exacts [hB, hB']
      choose D hD hDB using hBB
      let G : (S07.Side → ℝ) × ℝ → ℝ≥0∞ := fun w => C.indicator 1 ((w.1 .left, w.1 .right), w.2)
      let f : S07.Side → (ℝ → ℝ) → ℝ≥0∞ := fun s y => (D s).indicator 1 fun t : ℝ≥0 => y t
      have hG : Measurable G := (measurable_one.indicator hC).comp
        ((((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_fst)).prodMk measurable_snd)
      have hf : ∀ s, Measurable (f s) := fun s => (measurable_one.indicator (hD s)).comp (Measurable.of_eval fun t => measurable_pi_apply _)
      have hbox : MeasurableSet (C ×ˢ B ×ˢ B') := hC.prod (hB.prod hB')
      have f1 : ∀ x : SidePath, f .left (onLine x.val) = B.indicator 1 x := fun x => by
        have e : (fun t : ℝ≥0 => onLine x.val t) = x.val := funext fun t => congrArg x.val Real.toNNReal_coe
        show (D .left).indicator 1 (fun t : ℝ≥0 => onLine x.val t) = _
        rw [e]; have := hDB .left; simp only at this; rw [← this]; rfl
      have f2 : ∀ x : SidePath, f .right (onLine x.val) = B'.indicator 1 x := fun x => by
        have e : (fun t : ℝ≥0 => onLine x.val t) = x.val := funext fun t => congrArg x.val Real.toNNReal_coe
        show (D .right).indicator 1 (fun t : ℝ≥0 => onLine x.val t) = _
        rw [e]; have := hDB .right; simp only at this; rw [← this]; rfl
      have hg := h G f hG hf
      have hH : Measurable fun p : Pt × Pt => C.indicator (1 : Tr → ℝ≥0∞) ((p.1.1.1, p.2.1.1), p.1.1.2) *
          (B.indicator 1 p.1.2 * B'.indicator 1 p.2.2) :=
        ((measurable_one.indicator hC).comp (by fun_prop)).mul
          (((measurable_one.indicator hB).comp (by fun_prop)).mul ((measurable_one.indicator hB').comp (by fun_prop)))
      have hprod : ∀ p : Tr × SidePath × SidePath, (C ×ˢ B ×ˢ B').indicator (1 : Tr × SidePath × SidePath → ℝ≥0∞) p =
          C.indicator 1 p.1 * (B.indicator 1 p.2.1 * B'.indicator 1 p.2.2) := fun p => by
        by_cases h1 : p.1 ∈ C <;> by_cases h2 : p.2.1 ∈ B <;> by_cases h3 : p.2.2 ∈ B' <;> simp [indicator, h1, h2, h3]
      have hl : (cornerMix.map R) (C ×ˢ B ×ˢ B') = ∫⁻ q, G (q.1, (Real.pi / 2) * q.2.1.toReal) * ∏ s, f s (trunkPath q.2 s) ∂cornerMix := by
        rw [← lintegral_indicator_one hbox, lintegral_map (measurable_one.indicator hbox) hR]
        refine lintegral_congr fun q => ?_
        rw [hprod, prod_side, ← onLine_sideOf, ← onLine_sideOf, f1, f2]
      have hr : (lawTwo hM) (C ×ˢ B ×ˢ B') = two n1 M fun p => C.indicator (1 : Tr → ℝ≥0∞) ((p.1.1.1, p.2.1.1), p.1.1.2) *
          (B.indicator 1 p.1.2 * B'.indicator 1 p.2.2) := by
        rw [← lintegral_lawTwo hn hM hH, ← lintegral_indicator_one hbox]
        exact lintegral_congr hprod
      rw [hl, hg, Measure.smul_apply, smul_eq_mul, hr]
      congr 1
      refine (two_prod (g := fun s p => f s (onLine p.2.val)) hn hM hG fun s => ?_).trans ?_
      · refine (hf s).comp (Measurable.of_eval fun u => ?_)
        exact (measurable_pi_apply u.toNNReal).comp (measurable_subtype_coe.comp measurable_snd)
      · simp only [f1, f2]; rfl
  have h2 : ∫⁻ q, F (smp .left q, smp .right q) ∂cornerMix = ∫⁻ p, F (re p) ∂cornerMix.map R :=
    (lintegral_map (hF.comp measurable_re) hR).symm
  rw [h2, key, lintegral_smul_measure, smul_eq_mul, lintegral_lawTwo hn hM hF]

end CriticalFK.P459
