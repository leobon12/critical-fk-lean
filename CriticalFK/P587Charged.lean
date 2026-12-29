import CriticalFK.P587Charges
import CriticalFK.P587RawPath
import CriticalFK.P587Extraction
import CriticalFK.P510

/-! L11.7 for the actual helpers (pp.202--204). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P587
open CriticalFK.I01 CriticalFK.S21

variable {d : ℕ}

lemma law_cast {n m : ℕ} (h : n = m) (S : Set (Fin n → S08.RawMove)) :
    S08.rawWordLaw S03.cStar S03.f S03.gTilde m {x | (fun k : Fin n => x (Fin.cast h k)) ∈ S} =
      S08.rawWordLaw S03.cStar S03.f S03.gTilde n S := by
  subst h; rfl

/-- One exact choice at one size. -/
theorem charged_frame {f : AddressFrame d} (h : Regime f) {C c α M A Mlog b κ : ℝ} {p₀ p : ℕ}
    {C' C₁ : ℝ≥0∞} (hd : 0 < d) (hF : P574.Fresh C' p₀) (hC' : C' < ∞) (hp : 0 < p)
    (h3 : HelperProbability) (hH : f.horizon = F14.segmentBudget p)
    (hdom : (finiteBalancedLaw p).map (fun z => fun i : Fin (F14.segmentBudget p) =>
      z.increment i) ≤ C₁ • S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p))
    (hl : Large f C c α M A Mlog p₀) (hC : 0 < C) (hc : 0 < c) (hα : 0 ≤ α) (hM : 0 < M)
    (hA : 0 < A) (hMl : 1 ≤ Mlog) (hb0 : 0 ≤ b)
    (hb : ∀ (q : PathRequests) (m Ko Ki : ℕ), q.Placed f.scales d 0 Ko Ki C c f.L M A →
      Inside q f.scales m → rawIntegral m (fun z => if q.Tests f.scales C c z then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (b - κ * (Ko+Ki : ℕ))))
    (o : HelperSample × (Fin d → ℤ) → WitnessObservation d)
    (ho : ∀ x t, o (x,t) = witness f.scales t x)
    (w : TagTable d f.scales.J) (A₂ a₂ : ℝ) (δ : ℕ × ℕ × ℕ) (q : (f.family w δ).Code 0)
    (i : Fin ((f.family w δ).assignments 0 q)) :
    ((helperLaw d p).prod Measure.count) (f.chargedEvent w o C c α A₂ a₂ δ q i) ≤
      C₁ * (shiftedMass ((f.family w δ).plan 0 q i) f.offset A₂ a₂ *
        ENNReal.ofReal (Real.exp ((b + Real.log (max 1 C'.toReal)) *
          ((f.family w δ).auxiliary 0 q i).entries -
          κ * ((f.family w δ).auxiliary 0 q i).K))) := by
  have := (h3 d p).1
  have : IsProbabilityMeasure (finiteBalancedLaw p) := by
    rw [← (h3 d p).2]
    exact ⟨by rw [Measure.map_apply (measurable_of_countable _) .univ, preimage_univ, measure_univ]⟩
  obtain ⟨u,hu⟩ : ∃ u, u = ((f.admissible w δ q).equivFin.symm i).1 := ⟨_,rfl⟩
  have hY0 : ((f.family w δ).auxiliary 0 q i).charges =
      AddressFrame.chargesOf (f := f) (AddressFrame.graphOf u) := by rw [hu]; rfl
  have hdep : ∀ a, (AddressFrame.graphOf u).leaves.depth (Fin.castAdd w.links a) = f.scales.J :=
    fun a => depth_base w a
  set t := f.baseTime w q with ht
  set Y := (AddressFrame.chargesOf (f := f) (AddressFrame.graphOf u)).toFinset with hYdef
  have hY : ∀ y ∈ Y, ∃ z, ChargeFacts w (AddressFrame.graphOf u) y z := fun y hy =>
    charges_mem hdep (List.mem_toFinset.1 hy)
  have hK : ((f.family w δ).auxiliary 0 q i).K = Y.card := by
    unfold AuxiliarySpecification.K
    rw [hY0, hYdef, List.toFinset_card_of_nodup (charges_nodup hdep)]
    rfl
  have hplan := plan_facts h hl hC hc hα hM hA hMl (D := AddressFrame.graphOf u) (t := t)
    (fun a => leaves_base u a) hY
  have hN : (Y.image fun y => (y.probe,y.base)).card ≤ ((f.family w δ).auxiliary 0 q i).entries :=
    charges_entries hY
  set S : Set (Fin f.horizon → S08.RawMove) := shiftedEvent ((f.family w δ).plan 0 q i) f.offset A₂ a₂ with hS
  set E : Set (Fin (F14.segmentBudget p) → S08.RawMove) :=
    {x | (fun k : Fin f.horizon => x (Fin.cast hH k)) ∈ S} with hE
  have hsub : f.chargedEvent w o C c α A₂ a₂ δ q i ⊆
      {x : HelperSample | (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E ∧
        x ∈ allCharges f.scales t f.L C c α Y} ×ˢ {t} := by
    rintro ⟨x,t'⟩ ⟨h1,h2,h4,h5⟩
    obtain rfl : t = t' := h1
    refine ⟨⟨h2,fun y hy => ⟨?_,fun y' hy' hpr hfar hfill => ?_⟩⟩,rfl⟩
    · have h6 := h4 y (by rw [hY0]; exact List.mem_toFinset.1 hy)
      rw [ho] at h6; exact h6
    · obtain ⟨z,hz⟩ := hY y hy
      obtain ⟨z',hz'⟩ := hY y' hy'
      obtain ⟨j,j1,j2,β,j3⟩ := hz.probe
      obtain ⟨j',j1',j2',β',j3'⟩ := hz'.probe
      obtain rfl : j = j' := Fin.ext (j2.symm.trans (hpr.trans j2'))
      obtain ⟨g1,g2,-⟩ := probeAt_some j1
      have h6 := h5 j g1 g2 y.base y'.base β β' y.tag y'.tag j3 j3'
      rw [ho] at h6
      unfold reading at hfill ⊢
      rw [← hpr] at hfill ⊢
      rw [j2] at hfar hfill ⊢
      exact h6 hfar hfill
  refine (measure_mono hsub).trans ?_
  rw [Measure.prod_prod, Measure.count_singleton, mul_one, hK]
  refine (charged_mass hd hF hC' hp hC hplan hb0 hb hN (fun y hy y' hy' h1 h2 => ?_) E).trans ?_
  · obtain ⟨z,hz⟩ := hY y hy
    obtain ⟨z',hz'⟩ := hY y' hy'
    exact charges_tag hz hz' h1 h2
  have h4 := hdom E
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, Measure.smul_apply,
    smul_eq_mul, hE, law_cast hH S] at h4
  rw [mul_comm (shiftedMass _ _ _ _), ← mul_assoc, mul_comm C₁, mul_assoc]
  exact mul_le_mul_right h4 _

theorem ChargedCode_actual_of (h1 : CriticalFK.I01.U10_3_helpers_actual)
    (h2 : CriticalFK.I01.MainRawDomination) (h3 : CriticalFK.I01.HelperProbability)
    (h4 : CriticalFK.I01.AddressScaleBounds) : CriticalFK.I01.ChargedCode_actual := by
  intro C c₀ A a hC hc₀ _ _ ξ e B Cb aPlus bMinus _ he _ _ _ _ lambda θ β hsh
  obtain ⟨C',pF,hC',hfresh⟩ := h1
  have hF : P574.Fresh C' pF := fun d p t u hp k => (hfresh d p t u hp k).2.2
  obtain ⟨pD,C₁,hC₁,hdom⟩ := h2
  have hδ : 0 < e.delta := he.2.2.2.2.2.1
  set Mlog := max 1 (2/e.delta) with hMlog
  have hM1 : 1 ≤ Mlog := le_max_left _ _
  obtain ⟨Cshell,hCs,R₁,hR₁,H⟩ := raw_path (lambda := lambda) (theta := θ) (C := C) (c := c₀)
    (Mlog := Mlog) hsh.1 hsh.2.1 (by linarith [hsh.1,hsh.2.2.1])
    (by linarith [hsh.2.2.2.1,hsh.2.2.2.2]) hC hc₀ hM1
  refine ⟨Cshell,hCs,fun d hd => ⟨max 64 (max R₁ ⌈C⌉₊),le_max_left _ _,fun R hR => ?_⟩⟩
  have hR64 : 64 ≤ R := (le_max_left _ _).trans hR
  have hRR : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRC : C ≤ R := (Nat.le_ceil C).trans (by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  obtain ⟨b,t₀,M,A₁,hb0,hM,hA₁,Hraw⟩ := H d R hRR
  refine ⟨b + Real.log (max 1 C'.toReal),C₁,hC₁,?_⟩
  intro c tolerance base slope htol h s K η α hs hK hη hα
  have hadm := P510.AddressScaleAdmissible_of c s hs
  have hrat : ∀ᶠ n in atTop, (A₁*Mlog + M*C + 2 + 10*pF + 1)/c₀ ≤ (R:ℝ)^K n :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < R) : (1:ℝ) < R)).comp
      hK.2.1).eventually_ge_atTop _
  filter_upwards [regime_eventually h4 c hR64 s hs, P666.sequence_logs hadm (by omega : 2 ≤ R) 1,
    P666.sequence_logs_large hadm (by omega : 2 ≤ R) 1 (max 1 (Real.log (max 1 t₀))),
    hs.2.2.1.eventually_ge_atTop (max 1 pD), hrat,
    hα.2.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with n hreg hlog hlarge hp hbig hα1
  intro interval φ hφ U hU
  set f := addressFrame c (s n) interval (K n) h φ U tolerance base slope (η n) with hf
  have hr := hreg interval (K n) h φ U tolerance base slope (η n) hφ hU
  have hl : Large f C c₀ (α n) M A₁ Mlog pF := by
    refine ⟨fun j hj => (le_max_left _ _).trans (hlarge j hj).2,fun j hj => ?_,hRC,?_⟩
    · have g1 := (hlog 0 (Nat.zero_le _)).2.2
      have g2 := (hlog j hj).2.1
      have g3 : 1 ≤ Real.log (f.scales.r j) := (le_max_left _ _).trans (hlarge j hj).2
      calc Real.log (f.scales.r 0) ≤ Real.log (s n).pStar := g1
        _ = 2/e.delta * (e.delta/2 * Real.log (s n).pStar) := by field_simp
        _ ≤ 2/e.delta * Real.log (f.scales.r j) :=
            mul_le_mul_of_nonneg_left g2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    · rw [div_le_iff₀ hc₀, mul_comm] at hbig
      change _ ≤ c₀ * (R:ℝ)^K n
      linarith
  have ht0 : t₀ ≤ f.scales.r (f.scales.J+1) := by
    have g1 := hlarge (f.scales.J+1) le_rfl
    have g2 := (le_max_right _ _).trans g1.2
    exact (le_max_right 1 t₀).trans ((Real.log_le_log_iff
      (lt_of_lt_of_le one_pos (le_max_left _ _)) g1.1).1 g2)
  intro w _ δ q _ i
  exact charged_frame hr hd hF hC' (by omega) h3 rfl (hdom _ (by omega)) hl hC hc₀ (hα.1 n) hM hA₁
    hM1 hb0 (fun q m Ko Ki hq hi => Hraw f.scales q m 0 Ko Ki f.L rfl ht0
      (hl.log_top _ le_rfl) hq hi) (actualWitness c (s n)) (fun _ _ => rfl) w A a δ q i

end CriticalFK.P587
