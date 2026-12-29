import CriticalFK.P432View
import CriticalFK.P432End
import CriticalFK.P431Main

/-! P432, part 29: **the identity of the two sides**: exchange of the marks, (C1) for both trunks, coupling of the trunks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.P431 (mv mv_inv mv_cont)
open CriticalFK.S41 (len bank chainLen pointAt moveStart moveEnd turnField trunkLaw viewLaw chainBy weldInt D1 D2 D3 sideLens GoodShape)
open CriticalFK.P291 (Nice bank_atom)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField} {F : ℝ × Cn × Cn → ℝ≥0∞} {S : HField × Curve → Cn × Cn}

/-- Everything of `Q7_target`, with the curve `c` in its own chart. -/
theorem target : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X c Z : Ω → Curve), IsProbabilityMeasure P ∧
    HasLawOn P (fun ω => (X ω, Z ω)) ((trunkLaw 2).prod viewLaw) ∧ HasLawOn P c (trunkLaw 2) ∧
    ∀ᵐ ω ∂P, GoodShape (Z ω) ∧ (1 : ℝ) ∉ (c ω).realTrace ∧ ∃ p v t t₂, Tgt (X ω) (c ω) (Z ω) p v t t₂ := by
  obtain ⟨Ω, mΩ, P, X, X', Z, hP, L1, L2, H⟩ := P431.Q7_target_of
  have mb : Measurable fun c : Curve => c.map bv := N61_1.measurable_cmap bv_cont
  have mm : Measurable fun c : Curve => c.map S41.toMinusOne := N61_1.measurable_cmap (by rw [P431.toMinusOne_eq]; exact mv_cont)
  have back : ∀ c : Curve, (c.map S41.toMinusOne).map bv = c := fun c => by
    rw [P431.toMinusOne_eq, N73_1Fin.map_map_univ _ mv_cont bv_cont]
    show c.map (bv ∘ mv) = c
    rw [show bv ∘ mv = id from funext fun u => P431.inv_mv u]
    exact N61_1.map_id_curve _
  have forth : ∀ c : Curve, (c.map bv).map mv = c := fun c => by
    rw [N73_1Fin.map_map_univ _ bv_cont mv_cont]
    show c.map (mv ∘ bv) = c
    rw [show mv ∘ bv = id from funext fun u => mv_inv u]
    exact N61_1.map_id_curve _
  have L3 : HasLawOn P (fun ω => (X' ω).map bv) (trunkLaw 2) := by
    refine ⟨mb.comp_aemeasurable L2.1, ?_⟩
    have h := AEMeasurable.map_map_of_aemeasurable (μ := P) mb.aemeasurable L2.1
    refine h.symm.trans ?_
    rw [L2.2, Measure.map_map mb mm, show ((fun c : Curve => c.map bv) ∘ fun c : Curve => c.map S41.toMinusOne) = id from funext back, Measure.map_id]
  refine ⟨Ω, mΩ, P, X, fun ω => (X' ω).map bv, Z, hP, L1, L3, ?_⟩
  have h1 : ∀ᵐ ω ∂P, Good (X ω) := by
    have h : ∀ᵐ q ∂(trunkLaw 2).prod viewLaw, Good q.1 := Measure.quasiMeasurePreserving_fst.ae trunk_good
    rw [← L1.2] at h; exact ae_of_ae_map L1.1 h
  have h2 : ∀ᵐ ω ∂P, GoodShape (Z ω) ∧ Disjoint (Z ω).trace (realPt '' Ico (-1) 0) := by
    have h : ∀ᵐ q ∂(trunkLaw 2).prod viewLaw, GoodShape q.2 ∧ Disjoint q.2.trace (realPt '' Ico (-1) 0) :=
      Measure.quasiMeasurePreserving_snd.ae P289.Q5_geometry_of.2.1
    rw [← L1.2] at h; exact ae_of_ae_map L1.1 h
  have h3 : ∀ᵐ ω ∂P, Good ((X' ω).map bv) ∧ (1 : ℝ) ∉ ((X' ω).map bv).realTrace := by
    have h : ∀ᵐ c ∂trunkLaw 2, Good c ∧ (1 : ℝ) ∉ c.realTrace := trunk_good.and (trunk_miss.2 1 one_ne_zero)
    rw [← L3.2] at h; exact ae_of_ae_map L3.1 h
  filter_upwards [h1, h2, h3, H] with ω k1 k2 k3 ⟨p, v, t, t', q1, q2, q3, q4, q5, q6, q7, q8⟩
  refine ⟨k2.1, k3.2, p, v, t, t', ⟨k1, k3.1, ⟨k2.1.1, k2.1.2.1⟩, q1, q2, q3, q4, q5, q6, ?_, ?_, fun r _ x hx e => ?_⟩⟩
  · rw [forth]; exact q7
  · rw [forth]; exact q8
  · by_contra! h
    exact Set.disjoint_left.1 k2.2 (N9_8.run_mem_trace (Z ω) r) ⟨-x, ⟨by linarith, by linarith⟩, e.symm⟩

/-- What holds for almost every surface with a mark. -/
theorem input_ae (hG : Ok3 G) (h2 : ∀ᵐ h ∂D2, h ∈ G) {A : Set HField} (mA : MeasurableSet A) (hA : ∀ᵐ h ∂D2, h ∈ A)
    (dA : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart (a : ℂ)) h ∈ A ↔ h ∈ A) (sA : ∀ h ∈ A, h ∈ G) :
    ∀ᵐ p ∂Nk, ∃ a : ℝ, 0 < a ∧ chg 2 hWin (mulChart (a : ℂ)) p.1 ∈ A ∧ moveEnd 2 .left p.2 p.1 ∈ A ∧
      chg 2 hWin (localCoord mv) (chg 2 hWin (mulChart (a : ℂ)) p.1) = chg 2 hWin (mulChart (a : ℂ)) (moveEnd 2 .left p.2 p.1) ∧
      (bank 2 (chg 2 hWin (mulChart (a : ℂ)) p.1) .left (Ioc 0 1)).toReal = p.2 := by
  have hN : MeasurableSet {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1} :=
    mand (measurableSet_lt measurable_const measurable_snd) (measurableSet_lt measurable_snd ((measurable_rl .left).comp measurable_fst))
  have low : ∀ {q : HField → Prop}, (∀ᵐ h ∂D2, q h) → ∀ᵐ p ∂Nk, q p.1 := fun {q} h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  filter_upwards [low hA, low P430.D2_fine, low P430.D2_fine_turn, low (turn_ae hG.inv.meas h2), end_ae mA hA dA, ae_restrict_mem hN] with p k1 k2 k3 k4 k5 k6
  obtain ⟨k, b⟩ := p
  have k1 : k ∈ A := k1
  have hk := sA k k1
  have nk := hG.inv.nice k hk
  have fk := hG.fin k hk .left
  have hb : 0 < b := k6.1
  have hb' : b < rl .left k := k6.2
  have h0 := point_neg fk hb hb'
  set a := -pointAt 2 .left b k with ha
  have a0 : 0 < a := by linarith
  have : IsFiniteMeasure (bank 2 k .left) := ⟨by rw [← P291.len_bank]; exact fk⟩
  have hm : ENNReal.ofReal b < bank 2 k .left (Ioi 0) := by
    rw [bank_Ioi, ← ENNReal.ofReal_toReal fk.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (hb.trans hb')).2 hb'
  have ea : a = P430.q (bank 2 k .left) b := by
    rw [ha, P430.pointAt_eq]; simp [Side.sign]
  have e1 : bank 2 k .left (Ioc 0 a) = ENNReal.ofReal b := by rw [ea]; exact P430.q_len (fun x => bank_atom nk .left x) hm hb
  have e2 : (bank 2 k .left (Ioc 0 a)).toReal = b := by rw [e1, ENNReal.toReal_ofReal hb.le]
  refine ⟨a, a0, (dA a a0 k).2 k1, k5, ?_, ?_⟩
  · have := end_eq k2 k3 nk (hG.inv.nice _ k4) fk (hG.fin _ k4 .right) a0
    rw [e2] at this; exact this
  · rw [bank_dil nk .left a0 (fun y hy => hy.1) measurableSet_Ioc, image_mul_left_Ioc a0, mul_zero, mul_one]; exact e2

/-- The left integral over the coupled trunks. -/
def Lx (hG : Ok3 G) (M : ℝ) (F : ℝ × Cn × Cn → ℝ≥0∞) (S : HField × Curve → Cn × Cn) (b : ℝ) (q : Cn × Cn) : ℝ≥0∞ :=
  ∫⁻ Z, pal (Eb hG M F S) (((tl hG .right q.2, b), Z), q.1) ∂viewLaw

theorem measurable_Lx (hG : Ok3 G) (M : ℝ) (hF : Measurable F) (mS : Measurable S) : Measurable fun q : ℝ × Cn × Cn => Lx hG M F S q.1 q.2 := by
  have m1 : Measurable fun q : (ℝ × Cn × Cn) × Curve => (((tl hG .right q.1.2.2, q.1.1), q.2), q.1.2.1) :=
    ((((measurable_tl hG .right).comp measurable_fst.snd.snd).prodMk measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd.fst
  exact Measurable.lintegral_prod_right' (f := fun q : (ℝ × Cn × Cn) × Curve => pal (Eb hG M F S) (((tl hG .right q.1.2.2, q.1.1), q.2), q.1.2.1))
    ((measurable_pal (measurable_Eb hG M hF mS)).comp m1)

/-- **The two integrals with the trunk are equal.** -/
theorem marks_eq (h1 : S41.Q6_law) (hG : Ok3 G) (h2 : ∀ᵐ h ∂D2, h ∈ G) (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) (mS : Measurable S)
    (M : ℝ) (hF : Measurable F) :
    ∫⁻ p, ∫⁻ c, Lx hG M F S p.2 (S (p.1, c)) ∂trunkLaw 2 ∂Nk = ∫⁻ p, ∫⁻ c, Uc hG M F (S (moveEnd 2 .left p.2 p.1, c), rl .right p.1) ∂trunkLaw 2 ∂Nk := by
  obtain ⟨A, mA, hA, dA, sA⟩ := exists_full h1 hG h2
  obtain ⟨Ω, mΩ, P, X, c, Z, hP, L1, L2, H⟩ := target
  refine lintegral_congr_ae ?_
  filter_upwards [input_ae hG h2 mA hA dA fun h hh => (sA h hh).1] with p ⟨a, a0, k1, k2, e1, e2⟩
  obtain ⟨k, b⟩ := p
  dsimp only at k1 k2 e1 e2 ⊢
  set k₁ := chg 2 hWin (mulChart (a : ℂ)) k with hk₁
  have k3 : chg 2 hWin (localCoord mv) k₁ ∈ A := by rw [e1]; exact (dA a a0 _).2 k2
  have mL : Measurable (Lx hG M F S b) := Measurable.comp (g := fun q : ℝ × Cn × Cn => Lx hG M F S q.1 q.2) (f := fun q => (b, q))
    (measurable_Lx hG M hF mS) (measurable_const.prodMk measurable_id)
  have mU : Measurable fun q : Cn × Cn => Uc hG M F (q, rl .right k) := (measurable_Uc hG M hF).comp (measurable_id.prodMk measurable_const)
  rw [← trunk_int hS mS mL a0 k, ← trunk_int hS mS mU a0 (moveEnd 2 .left b k), ← e1, ← hk₁]
  -- both sides on the space of the coupling
  have mE := measurable_Eb hG M hF mS
  have m1 : Measurable fun q : Curve × Curve => pal (Eb hG M F S) (((tl hG .right (S (k₁, q.1)).2, b), q.2), (S (k₁, q.1)).1) := by
    have m2 : Measurable fun q : Curve × Curve => S (k₁, q.1) := mS.comp (measurable_const.prodMk measurable_fst)
    exact (measurable_pal mE).comp (((((measurable_tl hG .right).comp m2.snd).prodMk measurable_const).prodMk measurable_snd).prodMk m2.fst)
  have m3 : Measurable fun q : Curve => Uc hG M F (S (chg 2 hWin (localCoord mv) k₁, q), rl .right k) := mU.comp (mS.comp (measurable_const.prodMk measurable_id))
  have s1 : ∫⁻ q, Lx hG M F S b (S (k₁, q)) ∂trunkLaw 2 =
      ∫⁻ ω, pal (Eb hG M F S) (((tl hG .right (S (k₁, X ω)).2, b), Z ω), (S (k₁, X ω)).1) ∂P := by
    have h := lintegral_map' (μ := P) (f := fun q : Curve × Curve => pal (Eb hG M F S) (((tl hG .right (S (k₁, q.1)).2, b), q.2), (S (k₁, q.1)).1))
      m1.aemeasurable L1.1
    rw [L1.2, lintegral_prod _ m1.aemeasurable] at h
    exact h
  have s2 : ∫⁻ q, Uc hG M F (S (chg 2 hWin (localCoord mv) k₁, q), rl .right k) ∂trunkLaw 2 =
      ∫⁻ ω, Uc hG M F (S (chg 2 hWin (localCoord mv) k₁, c ω), rl .right k) ∂P := by
    have h := lintegral_map' (μ := P) m3.aemeasurable L2.1
    rw [L2.2] at h
    exact h
  rw [s1, s2]
  have f1 : ∀ᵐ ω ∂P, Full G k₁ (X ω) := by
    have h : ∀ᵐ q ∂(trunkLaw 2).prod viewLaw, Full G k₁ q.1 := Measure.quasiMeasurePreserving_fst.ae (sA _ k1).2
    rw [← L1.2] at h; exact ae_of_ae_map L1.1 h
  have f2 : ∀ᵐ ω ∂P, Full G (chg 2 hWin (localCoord mv) k₁) (c ω) := by
    have h := (sA _ k3).2
    rw [← L2.2] at h; exact ae_of_ae_map L2.1 h
  refine lintegral_congr_ae ?_
  have hk : k ∈ G := (hG.inv.dil a a0 k).1 (sA _ k1).1
  filter_upwards [f1, f2, H] with ω q1 q2 ⟨q3, q4, p, v, t, t₂, T⟩
  have := point hG hS M (F := F) T q1 q2 q4 (fun h => (q3.2.2.2.2 h).1) e2
  rw [show rl .right k₁ = rl .right k from rl_dil hG .right hk a0] at this
  exact this

end CriticalFK.P432
