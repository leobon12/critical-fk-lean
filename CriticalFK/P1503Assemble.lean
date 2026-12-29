import CriticalFK.P1503
import CriticalFK.P578Plan

/-! The assembly of `P578` for the repaired reading: `P578.recipe` and `P578.gain_case`, copied
with one change, the records with two equal chunks are left out (their reference mass is zero).
Result: `I01.L10_15_actual` from the six OTHER pieces of the plan. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1503
open CriticalFK.I01 CriticalFK.P578

/-- `P578.recipe` for the positive kind, without the records with two equal chunks. -/
theorem recipe (hL : PrefixLaw) (hO : OffsetMass) {e : PassageCase} {d : ℕ} (he : e.Valid d)
    (hk : e.kind = .positive)
    (hrec : ∃ (c : ℝ≥0∞) (r₀ : ℝ), 0 < c ∧ ∀ r ≥ r₀, let P := unitPerimeter r
      ∀ R, RegularRecord e r P R → PlainRecord R → (∀ X Y, R.seam = some (X,Y) → X ≠ Y) →
        ∃ Ψ : List Move → List Move → ℝ≥0∞,
          (∀ A Gm Gp Z, Windows e r P R A Gm Gp Z → Ψ A Z ≠ 0 →
            Wide e P (mainWord R A Gm Gp Z) ∧ ∀ y, MainSeen e r P y (mainWord R A Gm Gp Z) →
              Ψ A Z ≤ targetedInner e r y {y | Shows e r P R y}) ∧
          c * (helperPart R * seamPart R * ENNReal.ofReal (1/P^2) ^
              (if e.hasHelper = true then 1 else 0)) ≤
            ∑' A : List Move, ∑' Z : List Move,
              (if A.length = leadLength e r then wordMass A else 0) *
                (if Z.length = tailLength r then wordMass Z else 0) * Ψ A Z) :
    ∃ δ : TargetedDesign, δ.Valid ∧ ∃ (κ : ℝ≥0∞) (r₀ : ℝ), 0 < κ ∧ κ < ∞ ∧ ∀ r ≥ r₀,
      IsProbabilityMeasure (targetedLaw e δ r (unitPerimeter r)) ∧
      κ • (referenceRecord e r (unitPerimeter r)).restrict
          {R | RegularRecord e r (unitPerimeter r) R} ≤
        targetedRecords e δ r (unitPerimeter r) := by
  have hb : (0 : ℝ) < e.bound := by exact_mod_cast he.2.1
  have hv : (0 : ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  obtain ⟨c₁,hc₁,-,hmain⟩ := main_lower hL
  obtain ⟨c₂,r₂,hc₂,hgap⟩ := gaps_mass hO he
  obtain ⟨c₃,r₃,hc₃,hrec⟩ := hrec
  obtain ⟨r₁,-,hr₁⟩ := unit_large 1
  set B := ENNReal.ofReal (1/e.bound)
  have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  set k := if e.hasHelper = true then 6 else 4
  have hBk : B ^ k ≠ 0 := pow_ne_zero _ hB0
  have hBk' : B ^ k ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ⟨design e, ?_, min 1 (c₁*c₂*c₃/B^k), max r₁ (max r₂ r₃), ?_, ?_, ?_⟩
  · have hj : (20 : ℚ) ≤ jump e := by exact_mod_cast jump_pos he
    have ho : 0 < e.regime.outerBefore := he.1.1.trans (he.1.2.1.trans_le (min_le_left _ _))
    refine ⟨?_, ?_, ?_⟩ <;> simp only [design] <;> linarith
  · exact lt_min one_pos (ENNReal.div_pos (mul_ne_zero (mul_ne_zero hc₁.ne' hc₂.ne') hc₃.ne') hBk')
  · exact (min_le_left _ _).trans_lt ENNReal.one_lt_top
  intro r hr
  set P := unitPerimeter r with hPdef
  have hP : 1 ≤ P := hr₁ r ((le_max_left _ _).trans hr)
  have hP0 : 0 < P := by linarith
  have hr2 : r₂ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr3 : r₃ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  refine ⟨law_probability he hP, measure_le_atoms fun R => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.of_discrete]
  by_cases hR : RegularRecord e r P R
  swap
  · rw [show ({R} : Set PassageRecord) ∩ {R | RegularRecord e r P R} = ∅ by
      ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false]; rintro ⟨rfl,h⟩; exact hR h]
    simp
  by_cases hne : ∀ X Y, R.seam = some (X,Y) → X ≠ Y
  swap
  · push Not at hne
    obtain ⟨X,Y,hXY,rfl⟩ := hne
    rw [measure_mono_null inter_subset_left (reference_eq hk (Nat.ceil_pos.2 (by positivity)) hXY)]
    simp
  refine (mul_le_mul_right ((measure_mono inter_subset_left).trans (reference_le he hP0 hR)) _).trans ?_
  by_cases hpl : PlainRecord R
  swap
  · rw [ite_eq_right hpl]; simp
  rw [ite_eq_left hpl]
  obtain ⟨Ψ,hΨ,hprep⟩ := hrec r hr3 R hR hpl hne
  set Φ : List Move → ℝ≥0∞ := fun W => ⨆ (A : List Move) (Gm : List Move) (Gp : List Move)
    (Z : List Move) (_ : W = mainWord R A Gm Gp Z ∧ Windows e r P R A Gm Gp Z), Ψ A Z with hΦd
  have hg := hgap r hr2 hP0 R hR
  set q := ENNReal.ofReal (1/P^2)
  have hsq : ENNReal.ofReal (1/(e.bound*P)) ^ 2 = B ^ 2 * q := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hpow : ENNReal.ofReal (1/(e.bound*P)) ^ k =
      B ^ k * (q ^ 2 * q ^ (if e.hasHelper = true then 1 else 0)) := by
    simp only [k]
    split_ifs
    · rw [show 6 = 2*3 by norm_num, pow_mul, hsq, pow_mul]; ring
    · rw [show 4 = 2*2 by norm_num, pow_mul, hsq, pow_mul]; ring
  have hsum := words_lower (e := e) (r := r) (P := P) (R := R) rfl Φ Ψ
    (fun A Gm Gp Z hw h0 => ⟨le_iSup_of_le A (le_iSup_of_le Gm (le_iSup_of_le Gp
      (le_iSup_of_le Z (le_iSup_of_le ⟨rfl,hw⟩ le_rfl)))), (hΨ A Gm Gp Z hw h0).1⟩)
  have hint := hmain e d he r P hP (leadLength e r + ((blockWord R.before).length +
    (innerCut e r + (innerCut e r + ((blockWord R.after).length + tailLength r)))))
    (fun y => targetedInner e r y {y | Shows e r P R y}) Φ (fun W y _ _ h2 => by
      refine iSup_le fun A => iSup_le fun Gm => iSup_le fun Gp => iSup_le fun Z => iSup_le ?_
      rintro ⟨rfl,hw⟩
      by_cases h0 : Ψ A Z = 0
      · rw [h0]; exact zero_le
      · exact (hΨ A Gm Gp Z hw h0).2 y h2)
  rw [records_eq]
  set bb := wordMass (blockWord R.before) * wordMass (blockWord R.after)
  set hh := helperPart R
  set ss := seamPart R
  set u := q ^ (if e.hasHelper = true then 1 else 0)
  calc min 1 (c₁*c₂*c₃/B^k) * (bb * hh * ENNReal.ofReal (1/(e.bound*P)) ^ k * ss)
      ≤ (c₁*c₂*c₃/B^k) * (bb * hh * (B ^ k * (q ^ 2 * u)) * ss) := by
        rw [hpow]; gcongr; exact min_le_right _ _
    _ = (c₁*c₂*c₃/B^k * B^k) * (bb * hh * (q ^ 2 * u) * ss) := by ring
    _ = c₁ * (bb * (c₂ * q ^ 2) * (c₃ * (hh * ss * u))) := by
        rw [ENNReal.div_mul_cancel hBk hBk']; ring
    _ ≤ _ := by
        refine (mul_le_mul_right (mul_le_mul' (mul_le_mul_right hg _) hprep) _).trans ?_
        exact ((mul_le_mul_right hsum _).trans hint)

/-- `P578.gain_case` from the repaired reading. -/
theorem gain_case (hL : PrefixLaw) (hO : OffsetMass) (hS : SmallMass) (hJ : RingMass)
    (hQ : P1503.GainReading) {e : PassageCase} {d : ℕ} (he : e.Valid d) (hk : e.kind = .positive) :
    ∃ δ : TargetedDesign, δ.Valid ∧ ∃ (κ : ℝ≥0∞) (r₀ : ℝ), 0 < κ ∧ κ < ∞ ∧ ∀ r ≥ r₀,
      IsProbabilityMeasure (targetedLaw e δ r (unitPerimeter r)) ∧
      κ • (referenceRecord e r (unitPerimeter r)).restrict
          {R | RegularRecord e r (unitPerimeter r) R} ≤
        targetedRecords e δ r (unitPerimeter r) := by
  refine P1503.recipe hL hO he hk ?_
  have hh : e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
  have hj := jump_pos he
  obtain ⟨s,r₁,hs,hr12,hsm⟩ := small_mass hS he
  obtain ⟨r₂,hQ⟩ := hQ e d he hk
  obtain ⟨c,r₃,hc,hinner⟩ := inner_lower hL hO e d he hh
  obtain ⟨a,r₄,ha,hring⟩ := hJ e he.1 he.2.1
  have hv : (0 : ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  obtain ⟨r₅,hr5,hunit⟩ := unit_large (max 1 (2/e.regime.v))
  refine ⟨ENNReal.ofReal (a/2) * (s*s) * c * s, max r₁ (max r₂ (max r₃ (max r₄ r₅))),
    ENNReal.mul_pos (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (mul_ne_zero hs.ne' hs.ne')) hc.ne') hs.ne', ?_⟩
  intro r hr P R hR hpl hne
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨hr1,hr2,hr3,hr4,hr5⟩ := hr
  have hP : 1 ≤ P := (le_max_left _ _).trans (hunit r hr5)
  have hvP : 2 ≤ (e.regime.v : ℝ) * P := by
    have := (le_max_right _ _).trans (hunit r hr5)
    rwa [div_le_iff₀ hv, mul_comm] at this
  have hP0 : 0 < P := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := parameters he hP0 hR (by simp [hk])
  have hR' := hR
  obtain ⟨-,-,-,-,-,-,-,-,-,-,hseam,hhelp⟩ := hR'
  rw [ite_eq_left hk] at hseam
  obtain ⟨X,Y,hXY,hch⟩ := hseam
  rw [ite_eq_left hh] at hhelp
  obtain ⟨B,hB,-⟩ := hhelp
  have e1 : helperPart R = wordMass (blockWord B) := by rw [helperPart, hB]
  have e2 : seamPart R = chunkMass X.runs * chunkMass Y.runs := by rw [seamPart, hXY]
  have hX : ChunkFits e P X.runs := (hch X (by simp)).2
  have hY : ChunkFits e P Y.runs := (hch Y (by simp)).2
  set ρ := (slack e : ℝ) * P with hρ
  set a₀ := e.half.coordinate
  set ix : List Move → ℕ → ℕ := fun v k => ringIndex e r R (wsum v a₀) k with hix
  set T : List Move → List Move → Move → Prop := fun _ v m => ∃ runs J,
    m = (ringStep (sideOf a₀) runs, J) ∧ RingFits e P X.runs Y.runs runs (ix v runs.length) ∧
      J.1 = runs.sum with hT
  set slot : List Move → List ℕ → ℤ := fun v runs =>
    runs.sum - partialSum runs (ix v runs.length) with hslot
  set after : List Move → List ℕ → ℤ := fun v runs => partialSum runs (ix v runs.length) -
    partialSum runs (ix v runs.length - seamNear e P) with hafter
  set before : List Move → List ℕ → ℤ := fun v runs =>
    partialSum runs (ix v runs.length + seamNear e P) - partialSum runs (ix v runs.length)
    with hbefore
  set I : List Move → List Move → Move → ℝ≥0∞ := fun _ v m =>
    innerProb e r P R (slot v (ringRuns m.1)) (after v (ringRuns m.1)) (before v (ringRuns m.1)) m.2
    with hI
  refine ⟨fun A Z => jumpSup ρ T I A * (if Stays Z ρ then 1 else 0), ?_, ?_⟩
  · intro A Gm Gp Z hw h0
    have hZ : Stays Z ρ := by by_contra h; simp [h] at h0
    have hA : jumpSup ρ T I A ≠ 0 := fun h => by simp [h] at h0
    obtain ⟨u,v,m,rfl,hu,hv',runs,J,rfl,h1,h2⟩ := jumpSup_ne hA
    refine ⟨(hQ r hr2 R X Y hR hpl hXY (hne X Y hXY) u v Gm Gp Z runs J hw hu hv' hZ h1 h2).1, fun y hy => ?_⟩
    dsimp only
    rw [ite_eq_left hZ, mul_one]
    refine jumpSup_le ?_
    rintro u' v' m' hA' hu' hv' ⟨runs',J',rfl,h1',h2'⟩
    rw [hA'] at hw hy
    obtain ⟨-,hread⟩ := hQ r hr2 R X Y hR hpl hXY (hne X Y hXY) u' v' Gm Gp Z runs' J' hw hu' hv' hZ h1' h2'
    obtain ⟨hoff,-⟩ := hread y hy
    simp only [hI, ringRuns_step]
    rw [← hoff]
    refine inner_ge fun y' b1 b2 b3 b4 hin => ?_
    have ht : y'.trace = y.trace := by unfold TargetedSample.trace; rw [b1, b2, b3]
    have hy' : MainSeen e r P y' (mainWord R
        (u' ++ (ringStep (sideOf a₀) runs', J') :: v') Gm Gp Z) :=
      ⟨b1 ▸ hy.1, b1 ▸ hy.2.1, b4 ▸ hy.2.2.1, by rw [ht]; exact hy.2.2.2⟩
    exact (hread y' hy').2 (by rw [hoff] at hin; exact hin)
  · rw [e1, e2, ite_eq_left hh, tsum_pair, massOf_eq]
    have hwin := jump_window (ρ := ρ) (r := r) (a := a) hr0 ha.le
      (N := leadLength e r) (lengths he (hr12.trans hr1)).1 T I ?_
      (s := s) (h := chunkMass X.runs * chunkMass Y.runs *
        (c * (wordMass (blockWord B) * ENNReal.ofReal (1/P^2))))
      (fun k hk => hsm r hr1 k (Or.inl hk)) ?_
    · refine le_trans (le_of_eq ?_) (mul_le_mul' hwin (hsm r hr1 _ (Or.inr le_rfl)))
      rw [pow_one]; ring
    · rintro u v m ⟨runs,J,rfl,h1,-⟩
      dsimp only
      rw [forget_ring]
      have h2 := h1.1
      push_cast
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · intro u v hu hv'
      have hz : |(wsum v a₀ : ℝ)| ≤ ρ := by simpa using hv' v.length le_rfl a₀
      have e3 : ∑' m : Move, (if T u v m then moveMass m * I u v m else 0) =
          ∑' m, moveMass m * (if T u v m then I u v m else 0) :=
        tsum_congr fun m => by split_ifs <;> simp
      rw [e3, tsum_moves, ← mul_assoc]
      refine le_trans (mul_le_mul_left (hring r hr4 (sideOf a₀) (ix v)
        (fun k hk1 _ => index_room he hP hR (by simp [hk]) hz k hk1) X.runs Y.runs hX hY) _) ?_
      rw [← ENNReal.tsum_mul_right]
      refine le_trans (ENNReal.tsum_le_tsum fun runs => ?_)
        (ENNReal.tsum_comp_le_tsum_of_injective (f := fun runs => ringStep (sideOf a₀) runs)
          (fun i j h => by simpa only [ringRuns_step] using congrArg ringRuns h) _)
      split_ifs with hfit
      · gcongr
        have hTj : ∀ D : S03.Disk (ringStep (sideOf a₀) runs).child,
            T u v (ringStep (sideOf a₀) runs, ⟨_,D⟩) :=
          fun D => ⟨runs,⟨_,D⟩,rfl,hfit,ringStep_child _ _⟩
        obtain ⟨f1,f2,f3,f4,-,-,f7,f8⟩ := hfit
        change (jump e : ℝ) * P ≤ _ at f1
        change _ ≤ 2 * (jump e : ℝ) * P at f2
        have hc' : ((ringStep (sideOf a₀) runs).child : ℝ) = runs.sum := by rw [ringStep_child]
        have hnear : (e.regime.v : ℝ) * P ≤ seamNear e P := Nat.le_ceil _
        have g1 : |(after v runs : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P := by
          simp only [hafter, partialSum, Int.cast_sub, Int.cast_natCast]; exact f7
        have g2 : |(before v runs : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P := by
          simp only [hbefore, partialSum, Int.cast_sub, Int.cast_natCast]; exact f8
        have g1' := abs_le.1 g1
        have g2' := abs_le.1 g2
        have k1 : (before v runs : ℝ) ≤ slot v runs := by
          have := partialSum_le runs (ix v runs.length + seamNear e P)
          exact_mod_cast (by simp only [hbefore, hslot]; omega : before v runs ≤ slot v runs)
        have k2 : (slot v runs : ℝ) + after v runs ≤ runs.sum := by
          have : 0 ≤ partialSum runs (ix v runs.length - seamNear e P) := by
            unfold partialSum; positivity
          have h3 : slot v runs + after v runs ≤ (runs.sum : ℤ) := by
            simp only [hafter, hslot]; omega
          have h4 := (Int.cast_le (R := ℝ)).2 h3
          simpa only [Int.cast_add, Int.cast_natCast] using h4
        have hin := hinner r hr3 hP R B hR hB (ringStep (sideOf a₀) runs).child (slot v runs)
          (after v runs) (before v runs) (by rw [hc']; linarith) (by rw [hc']; linarith)
          (by linarith) (by rw [hc']; linarith) g1 g2
        refine hin.trans (lintegral_mono fun D => ?_)
        refine le_trans (le_of_eq ?_) (ite_eq_left (hTj D)).ge
        simp only [hI, ringRuns_step]
        rfl
      · simp

/-- The target of the plan from its other six pieces; piece 6 is not needed any more. -/
theorem L10_15_actual_plan (h1 : CriticalFK.P578.Gap1) (h2 : CriticalFK.P578.Gap2)
    (h3 : CriticalFK.P578.Gap3) (h4 : CriticalFK.P578.Gap4) (h5 : CriticalFK.P578.Gap5)
    (h7 : CriticalFK.P578.Gap7) : CriticalFK.I01.L10_15_actual := by
  intro d e he
  rcases hkind : e.kind with _ | _ | _ | _ | _
  · exact quiet_case h1 h2 h3.1 h5 he (Or.inl hkind)
  · exact gain_case h1 h2 h3.1 h4 GainReading_of he hkind
  · exact loss_case h1 h2 h3.1 h3.2 h7 he hkind
  · exact quiet_case h1 h2 h3.1 h5 he (Or.inr hkind)
  · exact (he.2.2.1 hkind).elim

end CriticalFK.P1503
