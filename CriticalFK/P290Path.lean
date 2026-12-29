import CriticalFK.P290Kern
import CriticalFK.P290State
import CriticalFK.P290Field

/-! P290, 24: one sample of the sequence of cut disks with all its good properties, and the convergence of one piece. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P99 (Conv)
open CriticalFK.P287 (per)
open MoT.S13V (PieceOn sumOf)
open MoT.Anc (outerImage)

/-- `wt` of the perimeter, as a function of the surface. -/
def wtB {γ : ℝ} (M : NSet γ) (b : Bead γ) : ℝ≥0∞ := wt (lenB M .left b + lenB M .right b)

theorem measurable_wtB {γ : ℝ} (M : NSet γ) : Measurable (wtB M) := measurable_wt.comp ((measurable_lenB M _).add (measurable_lenB M _))

/-- **One sample.** -/
structure Smpl (γ : ℕ → ℝ) (M : ∀ n, NSet (γ n)) (M₂ : NSet 2) (p : ℕ → Cut) (p₀ : Cut) : Prop where
  lim : Tendsto γ atTop (𝓝 2)
  tr : Tr γ (fun n => (p n).1) p₀.1
  out : ∀ n, Outer (γ n) (p n)
  good₀ : Good p₀.2
  null₀ : volume p₀.2.realTrace = 0
  contact₀ : lenM 2 p₀.1 p₀.2.realTrace = 0
  curve : ∀ q : ℚ × ℚ, 0 < q.2 → ∃ s F, MarkedAt p₀.2 ⟨q.1, q.2⟩ s F ∧ ∃ G : ℕ → SphereMap, (∀ᶠ n in atTop, MarkedAt (p n).2 ⟨q.1, q.2⟩ s (G n)) ∧
    TendstoLocallyUniformlyOn (fun n => localCoord (G n)) (localCoord F) atTop H
  inN : ∀ n s q, PieceOn (p n).2 s q → fd (γ n) (p n).1 q ∈ (M n).N
  nice : ∀ h ∈ M₂.N, P291.Nice h
  bdd : ∀ s, ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ᶠ n in atTop, sumOf (wtB (M n)) ((p n).side (γ n) s) ≤ R
  small : ∀ s t, ∀ c > (0 : ℝ), ∃ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ q, PieceOn (p n).2 s q → c ≤ (per (γ n) (fd (γ n) (p n).1 q)).toReal →
    η < (len (γ n) t (fd (γ n) (p n).1 q)).toReal
  code : ∀ s, ∀ c > (0 : ℝ), ∀ (ns : ℕ → ℕ) (q : ℕ → Piece), Tendsto ns atTop atTop →
    (∀ m, PieceOn (p (ns m)).2 s (q m) ∧ c ≤ (per (γ (ns m)) (fd (γ (ns m)) (p (ns m)).1 (q m))).toReal) →
    ∃ h ∈ M₂.N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m => code (state (γ (ns (φ m))) (fd (γ (ns (φ m))) (p (ns (φ m))).1 (q (φ m))))) atTop (𝓝 (code (state 2 h)))

variable {γ : ℕ → ℝ} {M : ∀ n, NSet (γ n)} {M₂ : NSet 2} {p : ℕ → Cut} {p₀ : Cut}

theorem Smpl.sub (S : Smpl γ M M₂ p p₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Smpl (fun n => γ (φ n)) (fun n => M (φ n)) M₂ (fun n => p (φ n)) p₀ where
  lim := S.lim.comp hφ
  tr := S.tr.sub hφ
  out n := S.out _
  good₀ := S.good₀
  null₀ := S.null₀
  contact₀ := S.contact₀
  curve q hq := by
    obtain ⟨s, F, h1, G, h2, h3⟩ := S.curve q hq
    exact ⟨s, F, h1, fun n => G (φ n), hφ.eventually h2, fun u hu x hx => by
      obtain ⟨t, ht, h4⟩ := h3 u hu x hx
      exact ⟨t, ht, hφ.eventually h4⟩⟩
  inN n := S.inN _
  nice := S.nice
  bdd s := by
    obtain ⟨R, h1, h2⟩ := S.bdd s
    exact ⟨R, h1, hφ.eventually h2⟩
  small s t c hc := by
    obtain ⟨η, h1, h2⟩ := S.small s t c hc
    exact ⟨η, h1, hφ.eventually h2⟩
  code s c hc ns q hns h := S.code s c hc (fun m => φ (ns m)) q (hφ.comp hns) h

theorem fd_conf {c : Curve} {s : Side} {q : Piece} (hq : PieceOn c s q) : Conf (localCoord q.F) hWin hWin := P291.piece_conf hq

/-- What is known of the approximation `Q n` of the piece `q`. -/
structure Close (γ : ℕ → ℝ) (p : ℕ → Cut) (p₀ : Cut) (s : Side) (q : Piece) (Q : ℕ → Piece) : Prop where
  piece : ∀ᶠ n in atTop, PieceOn (p n).2 s (Q n)
  chart : TendstoLocallyUniformlyOn (fun n => localCoord (Q n).F) (localCoord q.F) atTop H
  state : Tendsto (fun n => state (γ n) (fd (γ n) (p n).1 (Q n))) atTop (𝓝 (state 2 (fd 2 p₀.1 q)))
  len : ∀ t, Tendsto (fun n => len (γ n) t (fd (γ n) (p n).1 (Q n))) atTop (𝓝 (len 2 t (fd 2 p₀.1 q)))
  med : ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, medianRadius (γ n) (fd (γ n) (p n).1 (Q n)) ∈ Icc R⁻¹ R
  outer : ∃ (v : ℕ → ℝ) (v₀ : ℝ), v₀ ∈ outerImage q.F s (Ioi 0) ∧ (∀ᶠ n in atTop, v n ∈ outerImage (Q n).F s (Ioi 0)) ∧ Tendsto v atTop (𝓝 v₀)

/-- **One piece, all indices good.** -/
theorem Smpl.one_aux (S : Smpl γ M M₂ p p₀) {s : Side} {q : Piece} (hq : PieceOn p₀.2 s q) {Q : ℕ → Piece} (hQ : ∀ n, PieceOn (p n).2 s (Q n))
    (hc : TendstoLocallyUniformlyOn (fun n => localCoord (Q n).F) (localCoord q.F) atTop H) : fd 2 p₀.1 q ∈ M₂.N ∧ Close γ p p₀ s q Q := by
  have hQt : Tendsto (fun n => MoT.Q (γ n)) atTop (𝓝 (MoT.Q 2)) := by
    have : ContinuousAt MoT.Q 2 := by
      unfold MoT.Q QuantumZipper.Qc
      fun_prop (disch := norm_num)
    exact this.tendsto.comp S.lim
  have hk : Conv (fun n => fd (γ n) (p n).1 (Q n)) (fd 2 p₀.1 q) := fun φ =>
    chg_tendsto hQt (fun n => fd_conf (hQ n)) (fd_conf hq) hc S.tr.conv φ
  have hcz : ∀ z ∈ H, Tendsto (fun n => localCoord (Q n).F z) atTop (𝓝 (localCoord q.F z)) := fun z hz => hc.tendsto_at hz
  have hσ : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hr : ∀ x > 0, Tendsto (fun n => localCoord (Q n).F ((s.sign * x : ℝ) : ℂ)) atTop (𝓝 (localCoord q.F ((s.sign * x : ℝ) : ℂ))) := fun x hx =>
    ray_tendsto hσ (Eventually.of_forall fun n => ray_map (S.out n).good (hQ n)) (ray_map S.good₀ hq) hcz (by rw [P291.sgn]; exact hx)
  choose G G1 G2 G3 G4 G5 G6 using fun n => ray_fun (hQ n)
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := ray_fun hq
  have hG : ∀ x > 0, Tendsto (fun n => G n x) atTop (𝓝 (g x)) := fun x hx => by
    have h1 := (Complex.continuous_re.tendsto _).comp (hr x hx)
    simp only [Function.comp_def, fun n => G4 n x hx, g4 x hx, Complex.ofReal_re] at h1
    have h2 := h1.const_mul s.sign
    simpa only [P291.sgn] using h2
  -- the window
  have h12 : g 1 < g 2 := g2 (show (0 : ℝ) < 1 from one_pos) (show (0 : ℝ) < 2 from two_pos) one_lt_two
  obtain ⟨a, a1, a2⟩ := exists_between h12
  obtain ⟨b, b1, b2⟩ := exists_between a2
  have a0 : 0 < a := (g1 1 one_pos).trans a1
  obtain ⟨w1, w2⟩ := seg_tendsto S.tr s a0 b1
  obtain ⟨η, η0, η1⟩ := exists_between w2
  have hw : ∀ᶠ n in atTop, η ≤ lenM (γ n) (fd (γ n) (p n).1 (Q n)) Wn := by
    filter_upwards [w1.eventually (lt_mem_nhds η1), (hG 1 one_pos).eventually (gt_mem_nhds a1), (hG 2 two_pos).eventually (lt_mem_nhds b2)] with n h1 h2 h3
    calc η ≤ lenM (γ n) (p n).1 (seg s a b) := h1.le
      _ ≤ lenM (γ n) (p n).1 (outerImage (Q n).F s (Icc 1 2)) := measure_mono fun v hv => G6 n v (h2.le.trans hv.1) (hv.2.trans h3.le)
      _ = bank (γ n) (fd (γ n) (p n).1 (Q n)) s (Icc 1 2) := ((S.out n).outer s _ (hQ n) _ (fun x hx => zero_lt_one.trans_le hx.1) measurableSet_Icc).symm
      _ ≤ lenM (γ n) (fd (γ n) (p n).1 (Q n)) Wn := by
        unfold S41.bank
        refine (Measure.restrict_apply_le _ _).trans ?_
        rw [Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
        refine measure_mono fun x hx => ?_
        have hx : 1 ≤ s.sign * x ∧ s.sign * x ≤ 2 := hx
        have h5 : s.sign * x = |x| := by
          have h6 : |s.sign * x| = |x| := by cases s <;> simp [Side.sign]
          rw [← h6, abs_of_nonneg (zero_le_one.trans hx.1)]
        rw [h5] at hx; exact hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hw
  have sh := tendsto_add_atTop_nat N
  have hat : ∀ h ∈ M₂.N, ∀ x, lenM 2 h {x} = 0 := fun h hh x => by
    rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul, (S.nice h hh).atom, mul_zero]
  have ηt : η ≠ ⊤ := (η1.trans_le le_top).ne
  have good : ∀ n, P285.Good (γ n) (fd (γ n) (p n).1 (Q n)) := fun n => ((M n).reg _ (S.inN n s _ (hQ n))).2
  obtain ⟨k0, k1⟩ := piece_state (γ := fun n => γ (n + N)) (k := fun n => fd (γ (n + N)) (p (n + N)).1 (Q (n + N))) (M := fun n => M (n + N)) (M₂ := M₂)
    (fun n => (M _).le) (S.lim.comp sh) (fun φ => (hk φ).comp sh) (fun n => S.inN _ s _ (hQ _)) hat η0 (fun n => hN _ (Nat.le_add_left _ _)) fun ns hns => by
      refine S.code s η.toReal (ENNReal.toReal_pos η0.ne' ηt) (fun m => ns m + N) (fun m => Q (ns m + N)) (sh.comp hns) fun m => ⟨hQ _, ?_⟩
      refine ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨(good _ _).2, (good _ _).2⟩).ne ?_
      refine (hN (ns m + N) (Nat.le_add_left _ _)).trans ((measure_mono (subset_univ _)).trans ?_)
      exact (P285.lenM_univ _ _).le
  have k1 := (tendsto_add_atTop_iff_nat (f := fun n => state (γ n) (fd (γ n) (p n).1 (Q n))) N).1 k1
  have good₀ := (M₂.reg _ k0).2
  have cg : ∀ n, P285.Good (γ n) (canon (γ n) (fd (γ n) (p n).1 (Q n))) := fun n => ((M n).reg _ (canon_mem _ (S.inN n s _ (hQ n)))).2
  have cg₀ : P285.Good 2 (canon 2 (fd 2 p₀.1 q)) := (M₂.reg _ (canon_mem _ k0)).2
  have cd := (continuous_snd.snd.tendsto _).comp k1
  simp only [Function.comp_def, state_len] at cd
  have hl : ∀ t, Tendsto (fun n => len (γ n) t (fd (γ n) (p n).1 (Q n))) atTop (𝓝 (len 2 t (fd 2 p₀.1 q))) := fun t => by
    have h1 := P283.len_tendsto cg cg₀ cd t
    simp only [canon_eq_dil, fun n => len_dil ((M n).reg _ (S.inN n s _ (hQ n))).1 (P285.med_pos (good n)) t, len_dil (M₂.reg _ k0).1 (P285.med_pos good₀) t] at h1
    exact h1
  refine ⟨k0, Eventually.of_forall hQ, hc, k1, hl, ?_, fun n => s.sign * G n 1, s.sign * g 1, g5 1 one_pos, Eventually.of_forall fun n => G5 n 1 one_pos, (hG 1 one_pos).const_mul _⟩
  obtain ⟨R, R1, R2⟩ := scale_bdd (γ := fun n => γ (n + N)) (k := fun n => fd (γ (n + N)) (p (n + N)).1 (Q (n + N))) (M := fun n => M (n + N)) (M₂ := M₂)
    (fun n => S.inN _ s _ (hQ _)) hat η0 (fun n => hN _ (Nat.le_add_left _ _)) k0 (((continuous_snd.snd.tendsto _).comp k1).comp sh)
  refine ⟨R, R1, eventually_atTop.2 ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 R2
  refine ⟨K + N, fun n hn => ?_⟩
  have := hK (n - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

theorem Close.unshift {s : Side} {q : Piece} {Q : ℕ → Piece} (N : ℕ)
    (C : Close (fun n => γ (n + N)) (fun n => p (n + N)) p₀ s q (fun n => Q (n + N))) : Close γ p p₀ s q Q := by
  have ev : ∀ {P : ℕ → Prop}, (∀ᶠ n in atTop, P (n + N)) → ∀ᶠ n in atTop, P n := fun {P} h => by
    obtain ⟨K, hK⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨K + N, fun n hn => ?_⟩
    have := hK (n - N) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  obtain ⟨R, R1, R2⟩ := C.med
  obtain ⟨v, v₀, h1, h2, h3⟩ := C.outer
  refine ⟨ev C.piece, fun u hu x hx => ?_, (tendsto_add_atTop_iff_nat (f := fun n => S41.state (γ n) (fd (γ n) (p n).1 (Q n))) N).1 C.state,
    fun t => (tendsto_add_atTop_iff_nat (f := fun n => S41.len (γ n) t (fd (γ n) (p n).1 (Q n))) N).1 (C.len t), ⟨R, R1, ev R2⟩, fun n => v (n - N), v₀, h1, ?_, ?_⟩
  · obtain ⟨t, ht, h⟩ := C.chart u hu x hx
    exact ⟨t, ht, ev h⟩
  · refine ev (P := fun n => v (n - N) ∈ outerImage (Q n).F s (Ioi 0)) ?_
    simpa only [Nat.add_sub_cancel] using h2
  · refine (tendsto_add_atTop_iff_nat (f := fun n => v (n - N)) N).1 ?_
    simpa only [Nat.add_sub_cancel] using h3

theorem exists_rat {U : Set ℂ} (hU : IsOpen U) (hn : U.Nonempty) : ∃ q : ℚ × ℚ, (⟨q.1, q.2⟩ : ℂ) ∈ U := by
  have h1 : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨z, hz⟩ := hn
  obtain ⟨_, h2, ⟨q, rfl⟩⟩ := h1.inter_open_nonempty _ (hU.preimage Complex.equivRealProdCLM.symm.continuous) ⟨Complex.equivRealProdCLM z, by
    show Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) ∈ U
    rwa [ContinuousLinearEquiv.symm_apply_apply]⟩
  refine ⟨q, ?_⟩
  have h3 : Complex.equivRealProdCLM.symm ((q.1 : ℝ), (q.2 : ℝ)) ∈ U := h2
  convert h3 using 1
  first
    | rfl
    | exact Complex.ext (by simp [Complex.equivRealProdCLM_symm_apply]) (by simp [Complex.equivRealProdCLM_symm_apply])

/-- **One piece.** Another chart `q₁` of the piece. -/
theorem Smpl.one (S : Smpl γ M M₂ p p₀) {s : Side} {q : Piece} (hq : PieceOn p₀.2 s q) :
    ∃ (q₁ : Piece) (Q : ℕ → Piece), PieceOn p₀.2 s q₁ ∧ q₁.U = q.U ∧ fd 2 p₀.1 q₁ ∈ M₂.N ∧ Close γ p p₀ s q₁ Q := by
  obtain ⟨x, hx⟩ := exists_rat (S13P1.dom_open hq) ⟨localCoord q.F Complex.I, chart_mem hq (by show 0 < Complex.I.im; simp)⟩
  have hx0 : 0 < x.2 := by
    have h1 : (⟨x.1, x.2⟩ : ℂ) ∈ localCoord q.F '' points hWin := by rw [S13P1.image_dom hq]; exact hx
    obtain ⟨z, hz, e⟩ := h1
    have h2 : (0 : ℝ) < (localCoord q.F z).im := (fd_conf hq).maps hz
    rw [e] at h2
    exact_mod_cast (show (0 : ℝ) < (x.2 : ℝ) from h2)
  have mk : ∀ {c : Curve} {t : Side} {F : SphereMap}, MarkedAt c ⟨x.1, x.2⟩ t F → ∃ r, PieceOn c t r ∧ r.F = F ∧ pt ⟨x.1, x.2⟩ ∈ r.U := by
    rintro c t F ⟨r, h1, h2, w, hw, -, h3⟩
    refine ⟨r, h1, h2, ?_⟩
    have h4 := chart_mem (s := t) h1 hw
    rwa [← (S13O.piece_fin h1).2 w hw, h2, h3] at h4
  obtain ⟨s', F, h1, G, h2, h3⟩ := S.curve x hx0
  obtain ⟨q₁, a1, a2, a3⟩ := mk h1
  obtain ⟨rfl, e⟩ := same_dom S.good₀ a1 hq a3 hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  choose Q b1 b2 b3 using fun n => mk (hN (n + N) (Nat.le_add_left _ _))
  have h3' : TendstoLocallyUniformlyOn (fun n => localCoord (Q n).F) (localCoord q₁.F) atTop H := by
    rw [a2]; simp only [b2]
    intro u hu y hy
    obtain ⟨t, ht, h⟩ := h3 u hu y hy
    exact ⟨t, ht, (tendsto_add_atTop_nat N).eventually h⟩
  obtain ⟨c1, c2⟩ := (S.sub (tendsto_add_atTop_nat N)).one_aux a1 b1 h3'
  refine ⟨q₁, fun n => Q (n - N), a1, e, c1, Close.unshift N ?_⟩
  simpa only [Nat.add_sub_cancel] using c2

theorem mem_of_dom {γ : ℝ} {M : NSet γ} {c : Curve} (hc : Good c) {h : HField} {s : Side} {q q' : Piece} (hq : PieceOn c s q) (hq' : PieceOn c s q') (hU : q.U = q'.U)
    (H : fd γ h q ∈ M.N) : fd γ h q' ∈ M.N := by
  obtain ⟨a, ha, -, e⟩ := dom_dil hc hq hq' hU
  rw [e] at H
  exact (M.inv a ha _).1 H

/-- All limit pieces are good. -/
theorem Smpl.inN₀ (S : Smpl γ M M₂ p p₀) {s : Side} {q : Piece} (hq : PieceOn p₀.2 s q) : fd 2 p₀.1 q ∈ M₂.N := by
  obtain ⟨q₁, -, h1, h2, h3, -⟩ := S.one hq
  exact mem_of_dom S.good₀ h1 hq h2 h3

/-- The outer lengths in the limit. -/
theorem Smpl.out₀ (S : Smpl γ M M₂ p p₀) : Outer 2 p₀ :=
  ⟨S.good₀, S.null₀, S.contact₀, fun s q hq B hB hm => P291.outer_rule hq S.tr.nice.cg (S.nice _ (S.inN₀ hq)).cg hB hm⟩

end CriticalFK.P290
