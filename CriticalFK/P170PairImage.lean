import CriticalFK.P170Pieces

/-! P170: the integral over pairs of path pieces is conformally invariant. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170

/-- A conformal chart `φ` of a bounded open set, with a continuous extension `Φ`, a measurable inverse `ψ` and a
weight `ρ` which continues `‖φ'‖²`. -/
structure Chart (φ Φ ψ : ℂ → ℂ) (ρ : ℂ → ℝ) (c C : ℝ) (V D : Set ℂ) : Prop where
  wt : Weight ρ c C
  cont : Continuous Φ
  opV : IsOpen V
  bdd : Bornology.IsBounded V
  opD : IsOpen D
  sub : closure V ⊆ D
  hol : DifferentiableOn ℂ φ D
  inj : InjOn φ D
  ext : ∀ w ∈ closure V, Φ w = φ w
  der : ∀ w ∈ closure V, ρ w = ‖deriv φ w‖ ^ 2
  opU : IsOpen (φ '' V)
  mInv : Measurable ψ
  inv : ∀ w ∈ V, ψ (φ w) = w

variable {φ Φ ψ : ℂ → ℂ} {ρ : ℂ → ℝ} {c C : ℝ} {V D : Set ℂ}

/-- The image of a piece. -/
def Im (Φ : ℂ → ℂ) (ρ : ℂ → ℝ) (p : Piece) : Piece := ((ck ρ p.2 p.1).toNNReal, im Φ ρ p.2)

namespace Chart
variable (h : Chart φ Φ ψ ρ c C V D)
include h

theorem mIm : Measurable (Im Φ ρ) :=
  (measurable_real_toNNReal.comp ((measurable_ck h.wt).comp measurable_swap)).prodMk
    ((measurable_im h.wt h.cont).comp measurable_snd)

theorem Im_end (p : Piece) : (Im Φ ρ p).2 (Im Φ ρ p).1 = Φ (p.2 p.1) := im_ck h.wt h.cont p.2 p.1

theorem ext' {z : ℂ} (hz : z ∈ V) : Φ z = φ z := h.ext z (subset_closure hz)

theorem killed {H : Piece → ℝ≥0∞} (hH : Measurable H) {z : ℂ} (hz : z ∈ V) :
    ∫⁻ b in Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (ρ u) * brV V (fun p => H (Im Φ ρ p)) b.toNNReal z u =
      ∫⁻ b in Ioi (0 : ℝ), ∫⁻ u, brV (φ '' V) H b.toNNReal (φ z) u := by
  refine (occ_bridge h.wt.cont h.opV (H := fun p => H (Im Φ ρ p)) (hH.comp h.mIm) z).symm.trans ?_
  refine (killed_image h.wt h.cont h.opV h.bdd h.opD h.sub h.hol h.inj h.ext h.der h.opU hH hz).trans ?_
  rw [occ_bridge continuous_const h.opU hH (φ z)]
  simp only [ENNReal.ofReal_one, one_mul]

/-- The first piece is moved. -/
theorem first {Q : Piece × Piece → ℝ≥0∞} (hQ : Measurable Q) {z : ℂ} (hz : z ∈ V) :
    ∫⁻ b in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (ρ u) *
        BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b.toNNReal d.toNNReal z u u z =
      ∫⁻ b in Ioi (0 : ℝ), ∫⁻ u, ∫⁻ d in Ioi (0 : ℝ),
        BB (φ '' V) V (fun q => Q (q.1, Im Φ ρ q.2)) b.toNNReal d.toNNReal (Φ z) u (ψ u) z := by
  have hI := h.mIm
  have mQ1 : Measurable fun q : Piece × Piece => Q (Im Φ ρ q.1, Im Φ ρ q.2) :=
    hQ.comp ((hI.comp measurable_fst).prodMk (hI.comp measurable_snd))
  have mQ2 : Measurable fun q : Piece × Piece => Q (q.1, Im Φ ρ q.2) :=
    hQ.comp (measurable_fst.prodMk (hI.comp measurable_snd))
  have mρ : Measurable fun u => ENNReal.ofReal (ρ u) := ENNReal.measurable_ofReal.comp h.wt.cont.measurable
  -- the functional of the first piece
  let K : ℝ × Piece → ℝ≥0∞ := fun q => brV V (fun p => Q (q.2, Im Φ ρ p)) q.1.toNNReal (ψ (q.2.2 q.2.1)) z
  have mend : Measurable fun q : ℝ × Piece => ψ (q.2.2 q.2.1) :=
    h.mInv.comp (measurable_eval2.comp ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
  have mK : Measurable K := measurable_brV (α := ℝ × Piece) h.opV (Q := fun a => Q (a.1.2, Im Φ ρ a.2))
    (hQ.comp ((measurable_snd.comp measurable_fst).prodMk (hI.comp measurable_snd)))
    (measurable_real_toNNReal.comp measurable_fst) mend measurable_const
  let H : Piece → ℝ≥0∞ := fun p => ∫⁻ d in Ioi (0 : ℝ), K (d, p)
  have mH : Measurable H := (mK.comp measurable_swap).lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have e1 (b : ℝ) (hb : b ∈ Ioi (0 : ℝ)) : ∫⁻ d in Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (ρ u) *
        BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b.toNNReal d.toNNReal z u u z =
      ∫⁻ u, ENNReal.ofReal (ρ u) * brV V (fun p => H (Im Φ ρ p)) b.toNNReal z u := by
    have hb' : 0 < b.toNNReal := Real.toNNReal_pos.2 hb
    have m1 : Measurable fun q : ℝ × ℂ => BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b.toNNReal q.1.toNNReal z q.2 q.2 z :=
      measurable_BB h.opV h.opV mQ1 measurable_const (measurable_real_toNNReal.comp measurable_fst) measurable_const
        measurable_snd measurable_snd measurable_const
    have m2 : Measurable fun q : ℝ × ℂ => ENNReal.ofReal (ρ q.2) *
        BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b.toNNReal q.1.toNNReal z q.2 q.2 z := (mρ.comp measurable_snd).mul m1
    rw [lintegral_lintegral_swap (f := fun (d : ℝ) (u : ℂ) => ENNReal.ofReal (ρ u) *
        BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b.toNNReal d.toNNReal z u u z) m2.aemeasurable]
    refine lintegral_congr fun u => ?_
    refine (lintegral_const_mul _ (m1.comp (measurable_id.prodMk measurable_const))).trans (congrArg _ ?_)
    have m3 : Measurable fun q : ℝ × Piece => brV V (fun p => Q (Im Φ ρ q.2, Im Φ ρ p)) q.1.toNNReal u z :=
      measurable_brV (α := ℝ × Piece) h.opV (Q := fun a => Q (Im Φ ρ a.1.2, Im Φ ρ a.2))
        (mQ1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        (measurable_real_toNNReal.comp measurable_fst) measurable_const measurable_const
    refine (brV_lint h.opV (ν := volume.restrict (Ioi (0 : ℝ))) m3 b.toNNReal z u).symm.trans ?_
    refine brV_congr fun w hs => ?_
    have h1 : u ∈ V := by
      have := hs b.toNNReal le_rfl
      simp only [br_end _ _ hb' le_rfl] at this; exact this
    have h2 : ψ ((Im Φ ρ (b.toNNReal, br z u b.toNNReal w)).2 (Im Φ ρ (b.toNNReal, br z u b.toNNReal w)).1) = u := by
      rw [h.Im_end]
      simp only [br_end _ _ hb' le_rfl]
      rw [h.ext' h1, h.inv u h1]
    simp only [H, K, h2]
  rw [setLIntegral_congr_fun measurableSet_Ioi e1, h.killed mH hz, h.ext' hz]
  refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => lintegral_congr fun u => ?_
  have hb' : 0 < b.toNNReal := Real.toNNReal_pos.2 hb
  have e2 : brV (φ '' V) H b.toNNReal (φ z) u =
      brV (φ '' V) (fun p => ∫⁻ d in Ioi (0 : ℝ), brV V (fun q => Q (p, Im Φ ρ q)) d.toNNReal (ψ u) z) b.toNNReal (φ z) u := by
    refine brV_congr fun w _ => ?_
    simp only [H, K, br_end _ _ hb' le_rfl]
  have m4 : Measurable fun q : ℝ × Piece => brV V (fun p => Q (q.2, Im Φ ρ p)) q.1.toNNReal (ψ u) z :=
    measurable_brV (α := ℝ × Piece) h.opV (Q := fun a => Q (a.1.2, Im Φ ρ a.2))
      (mQ2.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (measurable_real_toNNReal.comp measurable_fst) measurable_const measurable_const
  rw [e2]
  exact brV_lint h.opU (ν := volume.restrict (Ioi (0 : ℝ))) m4 b.toNNReal (φ z) u

/-- The second piece is moved. -/
theorem second {Q : Piece × Piece → ℝ≥0∞} (hQ : Measurable Q) {b : ℝ≥0} (hb : 0 < b) (u : ℂ) :
    ∫⁻ d in Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (ρ z) *
        BB (φ '' V) V (fun q => Q (q.1, Im Φ ρ q.2)) b d.toNNReal (Φ z) u (ψ u) z =
      ∫⁻ d in Ioi (0 : ℝ), ∫⁻ z, BB (φ '' V) (φ '' V) Q b d.toNNReal z u u z := by
  by_cases hu : u ∈ φ '' V
  swap
  · have e (W : Set ℂ) (Q' : Piece × Piece → ℝ≥0∞) (d : ℝ≥0) (z x y : ℂ) : BB (φ '' V) W Q' b d z u x y = 0 := brV_end hb hu
    simp only [e, mul_zero, lintegral_zero]
  obtain ⟨v, hv, rfl⟩ := hu
  rw [h.inv v hv]
  have hI := h.mIm
  have mQ2 : Measurable fun q : Piece × Piece => Q (q.1, Im Φ ρ q.2) :=
    hQ.comp (measurable_fst.prodMk (hI.comp measurable_snd))
  let K : Piece → ℝ≥0∞ := fun q => brV (φ '' V) (fun p => Q (p, q)) b (q.2 q.1) (φ v)
  have mK : Measurable K := measurable_brV (α := Piece) h.opU (Q := fun a => Q (a.2, a.1)) (hQ.comp measurable_swap)
    measurable_const (measurable_eval2.comp measurable_swap) measurable_const
  have e1 (d : ℝ) (hd : d ∈ Ioi (0 : ℝ)) (z : ℂ) :
      BB (φ '' V) V (fun q => Q (q.1, Im Φ ρ q.2)) b d.toNNReal (Φ z) (φ v) v z =
        brV V (fun p => K (Im Φ ρ p)) d.toNNReal v z := by
    have hd' : 0 < d.toNNReal := Real.toNNReal_pos.2 hd
    rw [BB_swap h.opU h.opV mQ2]
    refine brV_congr fun w _ => ?_
    have h2 := h.Im_end (d.toNNReal, br v z d.toNNReal w)
    simp only [br_end _ _ hd' le_rfl] at h2
    simp only [K, h2]
  have e2 (d : ℝ) (hd : d ∈ Ioi (0 : ℝ)) (z : ℂ) : BB (φ '' V) (φ '' V) Q b d.toNNReal z (φ v) (φ v) z =
      brV (φ '' V) K d.toNNReal (φ v) z := by
    have hd' : 0 < d.toNNReal := Real.toNNReal_pos.2 hd
    rw [BB_swap h.opU h.opU hQ]
    refine brV_congr fun w _ => ?_
    simp only [K, br_end _ _ hd' le_rfl]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun d hd => lintegral_congr fun z => congrArg _ (e1 d hd z),
    setLIntegral_congr_fun measurableSet_Ioi fun d hd => lintegral_congr fun z => e2 d hd z]
  exact h.killed mK hv

/-- **Conformal invariance of the integral over pairs of pieces.** -/
theorem pairs {Q : Piece × Piece → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ z, ENNReal.ofReal (ρ z) * ∫⁻ b in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (ρ u) *
        BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b.toNNReal d.toNNReal z u u z =
      ∫⁻ z, ∫⁻ b in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ∫⁻ u, BB (φ '' V) (φ '' V) Q b.toNNReal d.toNNReal z u u z := by
  have hI := h.mIm
  have mρ : Measurable fun u => ENNReal.ofReal (ρ u) := ENNReal.measurable_ofReal.comp h.wt.cont.measurable
  have mQ2 : Measurable fun q : Piece × Piece => Q (q.1, Im Φ ρ q.2) :=
    hQ.comp (measurable_fst.prodMk (hI.comp measurable_snd))
  have q1 : Measurable fun q : (ℂ × ℝ) × ℂ × ℝ => q.1.1 := measurable_fst.comp measurable_fst
  have q2 : Measurable fun q : (ℂ × ℝ) × ℂ × ℝ => q.1.2.toNNReal :=
    measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)
  have q3 : Measurable fun q : (ℂ × ℝ) × ℂ × ℝ => q.2.1 := measurable_fst.comp measurable_snd
  have q4 : Measurable fun q : (ℂ × ℝ) × ℂ × ℝ => q.2.2.toNNReal :=
    measurable_real_toNNReal.comp (measurable_snd.comp measurable_snd)
  have mf0 : Measurable fun q : (ℂ × ℝ) × ℂ × ℝ => BB (φ '' V) V (fun q => Q (q.1, Im Φ ρ q.2)) q.1.2.toNNReal
      q.2.2.toNNReal (Φ q.1.1) q.2.1 (ψ q.2.1) q.1.1 :=
    measurable_BB h.opU h.opV mQ2 q2 q4 (h.cont.measurable.comp q1) q3 (h.mInv.comp q3) q1
  let f : (ℂ × ℝ) × ℂ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (ρ q.1.1) *
    BB (φ '' V) V (fun q => Q (q.1, Im Φ ρ q.2)) q.1.2.toNNReal q.2.2.toNNReal (Φ q.1.1) q.2.1 (ψ q.2.1) q.1.1
  have mf : Measurable f := (mρ.comp q1).mul mf0
  let f' : (ℂ × ℝ) × ℂ × ℝ → ℝ≥0∞ := fun q => BB (φ '' V) (φ '' V) Q q.1.2.toNNReal q.2.2.toNNReal q.1.1 q.2.1 q.2.1 q.1.1
  have mf' : Measurable f' := measurable_BB h.opU h.opU hQ q2 q4 q1 q3 q3 q1
  let τ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have s1 (z : ℂ) : ENNReal.ofReal (ρ z) * ∫⁻ b in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (ρ u) *
        BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b.toNNReal d.toNNReal z u u z =
      ∫⁻ b, (∫⁻ u : ℂ, (∫⁻ d, f ((z, b), (u, d)) ∂τ)) ∂τ := by
    by_cases hz : z ∈ V
    · have m3 : Measurable fun q : (ℝ × ℂ) × ℝ => f ((z, q.1.1), (q.1.2, q.2)) :=
        mf.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      rw [h.first hQ hz, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun b => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · have e0 (Q' : Piece × Piece → ℝ≥0∞) (b d : ℝ≥0) (u : ℂ) : BB V V Q' b d z u u z = 0 := brV_start hz
      have hf0 (b : ℝ) (hb : b ∈ Ioi (0 : ℝ)) (u : ℂ) (d : ℝ) (hd : d ∈ Ioi (0 : ℝ)) : f ((z, b), (u, d)) = 0 := by
        have : BB (φ '' V) V (fun q => Q (q.1, Im Φ ρ q.2)) b.toNNReal d.toNNReal (Φ z) u (ψ u) z = 0 := by
          rw [BB_swap h.opU h.opV mQ2]; exact brV_end (Real.toNNReal_pos.2 hd) hz
        simp only [f, this, mul_zero]
      simp only [e0, mul_zero, lintegral_zero]
      symm
      refine (setLIntegral_congr_fun measurableSet_Ioi fun b hb => lintegral_congr fun u =>
        setLIntegral_congr_fun measurableSet_Ioi fun d hd => hf0 b hb u d hd).trans ?_
      simp only [lintegral_zero]
  simp only [s1]
  rw [swap_in mf]
  have s2 : ∫⁻ b, (∫⁻ u : ℂ, (∫⁻ d, (∫⁻ z : ℂ, f ((z, b), (u, d))) ∂τ)) ∂τ =
      ∫⁻ b, (∫⁻ u : ℂ, (∫⁻ d, (∫⁻ z : ℂ, f' ((z, b), (u, d))) ∂τ)) ∂τ :=
    setLIntegral_congr_fun measurableSet_Ioi fun b hb => lintegral_congr fun u =>
      h.second hQ (Real.toNNReal_pos.2 hb) u
  rw [s2, ← swap_in mf']
  refine lintegral_congr fun z => lintegral_congr fun b => ?_
  exact lintegral_lintegral_swap (f := fun (u : ℂ) (d : ℝ) => f' ((z, b), (u, d)))
    (mf'.comp (measurable_const.prodMk measurable_id)).aemeasurable

end Chart
end CriticalFK.P170
