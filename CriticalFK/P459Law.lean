import CriticalFK.P459Side

/-! # P459, part 2: two bridges with a common length -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

abbrev half : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
abbrev Pt := (ℝ × ℝ) × SidePath

lemma quadrant_eq : (volume : Measure (ℝ × ℝ)).restrict S41.quadrant = half.prod half := by
  rw [S41.quadrant, Measure.volume_eq_prod, Measure.prod_restrict]

/-! ## The integral over the two starts -/

def both (p : ℝ × ℝ) : S07.Side → ℝ := fun s => S07.coordinate s p

lemma measurable_both : Measurable both :=
  Measurable.of_eval fun s => by cases s; exacts [measurable_fst, measurable_snd]

lemma prod_side {β : Type} [CommMonoid β] (f : S07.Side → β) : ∏ s, f s = f .left * f .right := by
  have : (Finset.univ : Finset S07.Side) = {.left, .right} := by
    ext s; cases s <;> simp
  rw [this, Finset.prod_insert (by simp), Finset.prod_singleton]

lemma pi_side : (volume : Measure (S07.Side → ℝ)).restrict (univ.pi fun _ => Ioi (0 : ℝ)) = (half.prod half).map both := by
  rw [volume_pi, Measure.restrict_pi_pi]
  symm
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_both (MeasurableSet.univ_pi hs), prod_side,
    ← Measure.prod_prod]
  congr 1
  ext p
  constructor
  · intro h; exact ⟨h .left trivial, h .right trivial⟩
  · rintro ⟨h1, h2⟩ (_ | _) -; exacts [h1, h2]

lemma lintegral_side {f : (S07.Side → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in univ.pi fun _ => Ioi (0 : ℝ), f z = ∫⁻ p, f (both p) ∂half.prod half := by
  rw [pi_side, lintegral_map hf measurable_both]

/-! ## The two laws -/

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SidePath} {M : ℝ × ℝ → Measure SidePath}

/-- The kernel of the bridge. -/
def ker (hM : IsBridge n1 μ M) : Kernel (ℝ × ℝ) SidePath := ⟨M, hM.meas⟩

instance (hM : IsBridge n1 μ M) : IsMarkovKernel (ker hM) := ⟨hM.prob⟩

lemma bridge_lintegral (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {F : Pt → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ q, F q ∂bridgeLaw n1 M = ∫⁻ p, n1 p.1 p.2 * ∫⁻ x, F (p, x) ∂M p ∂half.prod half := by
  have hK : Measurable fun p : ℝ × ℝ => (M p).map fun x => (p, x) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h := Kernel.measurable_kernel_prodMk_left (κ := ker hM) hs
    have e : (fun p : ℝ × ℝ => ((M p).map fun x => (p, x)) s) = fun p => ker hM p (Prod.mk p ⁻¹' s) :=
      funext fun p => Measure.map_apply measurable_prodMk_left hs
    rw [e]; exact h
  have hin : Measurable fun p : ℝ × ℝ => ∫⁻ x, F (p, x) ∂M p := hF.lintegral_kernel_prod_right' (κ := ker hM)
  rw [bridgeLaw, Measure.lintegral_bind hK.aemeasurable hF.aemeasurable, quadrant_eq]
  simp_rw [lintegral_map hF measurable_prodMk_left]
  rw [lintegral_withDensity_eq_lintegral_mul _ hn hin]
  rfl

/-- The integral over two bridges with the same length. -/
def two (n1 : ℝ → ℝ → ℝ≥0∞) (M : ℝ × ℝ → Measure SidePath) (F : Pt × Pt → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ T, ∫⁻ a, ∫⁻ b, n1 a T * (n1 b T * ∫⁻ x, ∫⁻ y, F (((a, T), x), ((b, T), y)) ∂M (b, T) ∂M (a, T)) ∂half ∂half ∂half

/-- The other side, given one. -/
def rest (n1 : ℝ → ℝ → ℝ≥0∞) (M : ℝ × ℝ → Measure SidePath) (F : Pt → ℝ≥0∞) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ b, n1 b T * ∫⁻ y, F ((b, T), y) ∂M (b, T) ∂half

lemma measurable_rest (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {W : Type} [MeasurableSpace W]
    {F : W × Pt → ℝ≥0∞} (hF : Measurable F) {t : W → ℝ} (ht : Measurable t) :
    Measurable fun w => rest n1 M (fun q => F (w, q)) (t w) := by
  let g : W × ℝ → ℝ × ℝ := fun p => (p.2, t p.1)
  have hg : Measurable g := measurable_snd.prodMk (ht.comp measurable_fst)
  have h1 : Measurable fun p : (W × ℝ) × SidePath => F (p.1.1, (g p.1, p.2)) :=
    hF.comp (measurable_fst.fst.prodMk ((hg.comp measurable_fst).prodMk measurable_snd))
  have h2 : Measurable fun p : W × ℝ => ∫⁻ y, F (p.1, (g p, y)) ∂M (g p) :=
    h1.lintegral_kernel_prod_right' (κ := (ker hM).comap g hg)
  exact ((hn.comp hg).mul h2).lintegral_prod_right'

lemma two_left (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {F : Pt × Pt → ℝ≥0∞}
    (hF : Measurable F) : two n1 M F = ∫⁻ q, rest n1 M (fun r => F (q, r)) q.1.2 ∂bridgeLaw n1 M := by
  have hR : Measurable fun q : Pt => rest n1 M (fun r => F (q, r)) q.1.2 := measurable_rest hn hM hF measurable_fst.snd
  have hin : Measurable fun p : ℝ × ℝ => ∫⁻ x, rest n1 M (fun r => F ((p, x), r)) p.2 ∂M p :=
    hR.lintegral_kernel_prod_right' (κ := ker hM)
  have hm : Measurable fun p : ℝ × ℝ => n1 p.1 p.2 * ∫⁻ x, rest n1 M (fun r => F ((p, x), r)) p.2 ∂M p := hn.mul hin
  rw [bridge_lintegral hn hM hR]
  refine Eq.trans ?_ (lintegral_prod_symm' _ hm).symm
  refine lintegral_congr fun T => lintegral_congr fun a => ?_
  have := hM.prob
  have h3 : Measurable fun p : ℝ × SidePath × SidePath => F (((a, T), p.2.1), ((p.1, T), p.2.2)) := by
    refine hF.comp ?_
    fun_prop
  have h4 : Measurable fun p : ℝ × SidePath => ∫⁻ y, F (((a, T), p.2), ((p.1, T), y)) ∂M (p.1, T) := by
    have h5 : Measurable fun p : (ℝ × SidePath) × SidePath => F (((a, T), p.1.2), ((p.1.1, T), p.2)) := by
      refine hF.comp ?_
      fun_prop
    exact h5.lintegral_kernel_prod_right' (κ := (ker hM).comap (fun p : ℝ × SidePath => (p.1, T)) (by fun_prop))
  have h6 : Measurable fun b => n1 b T := hn.comp (by fun_prop : Measurable fun b : ℝ => (b, T))
  have h7 : Measurable fun b => ∫⁻ x, ∫⁻ y, F (((a, T), x), ((b, T), y)) ∂M (b, T) ∂M (a, T) := h4.lintegral_prod_right'
  have h8 : Measurable fun b => n1 b T * ∫⁻ x, ∫⁻ y, F (((a, T), x), ((b, T), y)) ∂M (b, T) ∂M (a, T) := h6.mul h7
  refine (lintegral_const_mul _ h8).trans ?_
  congr 1
  simp only [rest]
  rw [lintegral_lintegral_swap ((h6.comp measurable_snd).mul (h4.comp measurable_swap)).aemeasurable]
  refine lintegral_congr fun b => ?_
  have h9 : Measurable fun x : SidePath => ∫⁻ y, F (((a, T), x), ((b, T), y)) ∂M (b, T) := h4.comp measurable_prodMk_left
  exact (lintegral_const_mul _ h9).symm

lemma two_swap (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {F : Pt × Pt → ℝ≥0∞}
    (hF : Measurable F) : two n1 M F = two n1 M fun p => F p.swap := by
  refine lintegral_congr fun T => ?_
  have := hM.prob
  have h4 : Measurable fun p : (ℝ × ℝ) × SidePath => ∫⁻ y, F (((p.1.1, T), p.2), ((p.1.2, T), y)) ∂M (p.1.2, T) := by
    have h5 : Measurable fun p : ((ℝ × ℝ) × SidePath) × SidePath => F (((p.1.1.1, T), p.1.2), ((p.1.1.2, T), p.2)) := by
      refine hF.comp ?_
      fun_prop
    exact h5.lintegral_kernel_prod_right' (κ := (ker hM).comap (fun p : (ℝ × ℝ) × SidePath => (p.1.2, T)) (by fun_prop))
  have h7 : Measurable fun p : ℝ × ℝ => ∫⁻ x, ∫⁻ y, F (((p.1, T), x), ((p.2, T), y)) ∂M (p.2, T) ∂M (p.1, T) :=
    h4.lintegral_kernel_prod_right' (κ := (ker hM).comap (fun p : ℝ × ℝ => (p.1, T)) (by fun_prop))
  have h6 : Measurable fun b => n1 b T := hn.comp (by fun_prop : Measurable fun b : ℝ => (b, T))
  rw [lintegral_lintegral_swap ((h6.comp measurable_fst).mul ((h6.comp measurable_snd).mul h7)).aemeasurable]
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  rw [mul_left_comm]
  congr 2
  exact lintegral_lintegral_swap (hF.comp (by fun_prop :
    Measurable fun p : SidePath × SidePath => (((b, T), p.1), ((a, T), p.2)))).aemeasurable

lemma two_right (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {F : Pt × Pt → ℝ≥0∞}
    (hF : Measurable F) : two n1 M F = ∫⁻ q, rest n1 M (fun r => F (r, q)) q.1.2 ∂bridgeLaw n1 M := by
  exact (two_swap hn hM hF).trans (two_left (F := fun p => F p.swap) hn hM (hF.comp measurable_swap))

/-- **One side after the other**: identities for one side hold for both sides together. -/
theorem two_step (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {Z : Type} [MeasurableSpace Z] {Y : Pt → Z}
    (hY : Measurable Y) {A B : S07.Side → Pt → ℝ≥0∞} (hA : ∀ s, Measurable (A s)) (hB : ∀ s, Measurable (B s))
    (h : ∀ s (G : (ℝ × ℝ) × Z → ℝ≥0∞), Measurable G →
      ∫⁻ q, G (q.1, Y q) * A s q ∂bridgeLaw n1 M = ∫⁻ q, G (q.1, Y q) * B s q ∂bridgeLaw n1 M)
    {G : ((ℝ × ℝ) × Z) × ((ℝ × ℝ) × Z) → ℝ≥0∞} (hG : Measurable G) :
    two n1 M (fun p => G ((p.1.1, Y p.1), (p.2.1, Y p.2)) * (A .left p.1 * A .right p.2)) =
      two n1 M fun p => G ((p.1.1, Y p.1), (p.2.1, Y p.2)) * (B .left p.1 * B .right p.2) := by
  have hY' : Measurable fun q : Pt => (q.1, Y q) := measurable_fst.prodMk hY
  have key : ∀ (D : Pt → ℝ≥0∞), Measurable D → ∀ (U : ((ℝ × ℝ) × Z) × ((ℝ × ℝ) × Z) → ℝ≥0∞), Measurable U → ∀ s,
      ∫⁻ q, rest n1 M (fun r => U ((q.1, Y q), (r.1, Y r)) * (D r * A s q)) q.1.2 ∂bridgeLaw n1 M =
      ∫⁻ q, rest n1 M (fun r => U ((q.1, Y q), (r.1, Y r)) * (D r * B s q)) q.1.2 ∂bridgeLaw n1 M := by
    intro D hD U hU s
    have hV : Measurable fun w : ((ℝ × ℝ) × Z) × Pt => U (w.1, (w.2.1, Y w.2)) * D w.2 :=
      (hU.comp (measurable_fst.prodMk (hY'.comp measurable_snd))).mul (hD.comp measurable_snd)
    have e : ∀ (c : ℝ≥0∞) (q : Pt), rest n1 M (fun r => U ((q.1, Y q), (r.1, Y r)) * (D r * c)) q.1.2 =
        rest n1 M (fun r => U ((q.1, Y q), (r.1, Y r)) * D r) q.1.2 * c := by
      intro c q
      have i1 : Measurable fun r : Pt => U ((q.1, Y q), (r.1, Y r)) * D r := hV.comp measurable_prodMk_left
      have i2 : Measurable fun b : ℝ => ∫⁻ y, U ((q.1, Y q), ((b, q.1.2), Y ((b, q.1.2), y))) * D ((b, q.1.2), y) ∂M (b, q.1.2) := by
        have i3 : Measurable fun p : ℝ × SidePath =>
            U ((q.1, Y q), ((p.1, q.1.2), Y ((p.1, q.1.2), p.2))) * D ((p.1, q.1.2), p.2) :=
          i1.comp (by fun_prop : Measurable fun p : ℝ × SidePath => (((p.1, q.1.2), p.2) : Pt))
        exact i3.lintegral_kernel_prod_right' (κ := (ker hM).comap (fun b : ℝ => (b, q.1.2)) (by fun_prop))
      have i4 : Measurable fun b => n1 b q.1.2 := hn.comp (by fun_prop : Measurable fun b : ℝ => (b, q.1.2))
      unfold rest
      have i5 : Measurable fun b : ℝ => n1 b q.1.2 *
          ∫⁻ y, U ((q.1, Y q), ((b, q.1.2), Y ((b, q.1.2), y))) * D ((b, q.1.2), y) ∂M (b, q.1.2) := i4.mul i2
      refine Eq.trans ?_ (lintegral_mul_const _ i5)
      refine lintegral_congr fun b => ?_
      have i6 : Measurable fun y : SidePath => U ((q.1, Y q), ((b, q.1.2), Y ((b, q.1.2), y))) * D ((b, q.1.2), y) :=
        i1.comp measurable_prodMk_left
      rw [mul_assoc, ← lintegral_mul_const _ i6]
      simp only [mul_assoc]
    simp_rw [e]
    exact h s (fun w => rest n1 M (fun r => U (w, (r.1, Y r)) * D r) w.1.2) (measurable_rest hn hM hV measurable_fst.snd)
  have hG1 : Measurable fun p : Pt × Pt => G ((p.1.1, Y p.1), (p.2.1, Y p.2)) :=
    hG.comp ((hY'.comp measurable_fst).prodMk (hY'.comp measurable_snd))
  have m : ∀ {C D : Pt → ℝ≥0∞}, Measurable C → Measurable D →
      Measurable fun p : Pt × Pt => G ((p.1.1, Y p.1), (p.2.1, Y p.2)) * (C p.1 * D p.2) := fun hC hD =>
    hG1.mul ((hC.comp measurable_fst).mul (hD.comp measurable_snd))
  have k1 := key (A .right) (hA _) G hG .left
  simp only [mul_comm (A .right _)] at k1
  have k2 := key (B .left) (hB _) (fun p => G p.swap) (hG.comp measurable_swap) .right
  exact (two_left hn hM (m (hA _) (hA _))).trans (k1.trans ((two_left hn hM (m (hB _) (hA _))).symm.trans
    ((two_right hn hM (m (hB _) (hA _))).trans (k2.trans (two_right hn hM (m (hB _) (hB _))).symm))))

/-- A property which holds for almost every bridge holds for both sides. -/
theorem two_null (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) {E : Set Pt} (hE : MeasurableSet E)
    (h0 : bridgeLaw n1 M E = 0) :
    two n1 M (fun p => E.indicator 1 p.1) = 0 ∧ two n1 M (fun p => E.indicator 1 p.2) = 0 := by
  have hi : Measurable (E.indicator (1 : Pt → ℝ≥0∞)) := measurable_one.indicator hE
  have hz : ∀ᵐ q ∂bridgeLaw n1 M, q ∉ E := measure_eq_zero_iff_ae_notMem.1 h0
  constructor
  · rw [two_left (F := fun p => E.indicator 1 p.1) hn hM (hi.comp measurable_fst), lintegral_eq_zero_iff (measurable_rest (F := fun p : Pt × Pt => E.indicator 1 p.1) hn hM (hi.comp measurable_fst) measurable_fst.snd)]
    filter_upwards [hz] with q hq
    simp [rest, indicator_of_notMem hq]
  · rw [two_right (F := fun p => E.indicator 1 p.2) hn hM (hi.comp measurable_snd), lintegral_eq_zero_iff (measurable_rest (F := fun p : Pt × Pt => E.indicator 1 p.1) hn hM (hi.comp measurable_fst) measurable_fst.snd)]
    filter_upwards [hz] with q hq
    simp [rest, indicator_of_notMem hq]

/-- One side of a sample of `cornerMix`: start, length of the trunk, path in trunk time. -/
def smp (s : S07.Side) (q : (S07.Side → ℝ) × S07.CornerPath) : Pt := ((q.1 s, Real.pi / 2 * q.2.1.toReal), sideOf q.2 s)

lemma measurable_smp (s : S07.Side) : Measurable (smp s) :=
  (((measurable_pi_apply s).comp measurable_fst).prodMk (measurable_snd.fst.ennreal_toReal.const_mul _)).prodMk
    ((measurable_sideOf s).comp measurable_snd)

end CriticalFK.P459
