import CriticalFK.P578Cases

/-! The recipe with a large loss after the windows. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

/-- Real inequalities between the parameters which both recipes use. -/
theorem parameters {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hP : 0 < P)
    {R : PassageRecord} (hR : RegularRecord e r P R) (hk : e.kind ≠ .none) :
    0 < (e.regime.v : ℝ) * P ∧ 0 < (sourceWidth e : ℝ) * P ∧
    (sourceWidth e : ℝ) * P ≤ (e.regime.v : ℝ) * P / 1000 ∧
    20 * ((e.regime.v : ℝ) * P) < (e.regime.D : ℝ) * P ∧
    10 * ((e.regime.D : ℝ) * P) + 7 * ((slack e : ℝ) * P) < protectedCut e r R ∧
    (protectedCut e r R : ℝ) < e.bound * P ∧ 0 < (slack e : ℝ) * P ∧
    20 * ((e.bound : ℝ) * P + 10 * (e.regime.D * P) + 4 * (slack e * P) + P) ≤ jump e * P ∧
    0 < (e.bound : ℝ) * P := by
  have hs := slack_pos he
  obtain ⟨⟨-,-,-,-,hv,hD,hE,hS,hi,hiv⟩,hb,-⟩ := he
  have e1 : (slack e : ℝ) = e.regime.inset / 4 := by simp [slack]
  have e2 : (sourceWidth e : ℝ) = ((e.regime.v : ℝ)/10 - e.regime.inset)/100 := by
    simp [sourceWidth]
  have e3 : (jump e : ℝ) = 20 * (e.bound + e.regime.exterior + e.regime.separation + e.regime.D +
    e.regime.inset + 1) := by simp [jump]
  have hv' : (0 : ℝ) < e.regime.v := by exact_mod_cast hv
  have hD' : 20 * (e.regime.v : ℝ) < e.regime.D := by exact_mod_cast hD
  have hE' : 10 * (e.regime.D : ℝ) < e.regime.exterior := by exact_mod_cast hE
  have hS' : 2 * (e.regime.D : ℝ) < e.regime.separation := by exact_mod_cast hS
  have hi' : (0 : ℝ) < e.regime.inset := by exact_mod_cast hi
  have hiv' : 10 * (e.regime.inset : ℝ) < e.regime.v := by exact_mod_cast hiv
  have hb' : (0 : ℝ) < e.bound := by exact_mod_cast hb
  obtain ⟨-,-,-,-,-,-,-,hbox,-,hcut,-⟩ := hR
  have c1 := hcut hk
  have c2 := (abs_lt.1 (hbox e.half (cutLength e r e.half.forward) le_rfl)).2
  change _ < (protectedCut e r R : ℝ) at c1
  change (protectedCut e r R : ℝ) < _ at c2
  refine ⟨by positivity, ?_, ?_, ?_, ?_, c2, by positivity, ?_, by positivity⟩
  · rw [e2]; exact mul_pos (by linarith) hP
  · rw [e2]; nlinarith
  · nlinarith
  · rw [e1]; nlinarith
  · rw [e1, e3]; nlinarith

def lossSize : F14.Step → ℕ | .bridge _ j => j | .face _ _ => 0

theorem loss_case (hL : PrefixLaw) (hO : OffsetMass) (hS : SmallMass) (hJ : LossMass)
    (hQ : LossReading) {e : PassageCase} {d : ℕ} (he : e.Valid d) (hk : e.kind = .negative) :
    ∃ δ : TargetedDesign, δ.Valid ∧ ∃ (κ : ℝ≥0∞) (r₀ : ℝ), 0 < κ ∧ κ < ∞ ∧ ∀ r ≥ r₀,
      IsProbabilityMeasure (targetedLaw e δ r (unitPerimeter r)) ∧
      κ • (referenceRecord e r (unitPerimeter r)).restrict
          {R | RegularRecord e r (unitPerimeter r) R} ≤
        targetedRecords e δ r (unitPerimeter r) := by
  refine recipe hL hO he ?_
  have hh : e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
  have hp : e.kind ≠ .positive := by simp [hk]
  have hj := jump_pos he
  obtain ⟨s,r₁,hs,hr12,hsm⟩ := small_mass hS he
  obtain ⟨r₂,hQ⟩ := hQ e d he hk
  obtain ⟨c,r₃,hc,hinner⟩ := inner_lower hL hO e d he hh
  obtain ⟨a,r₄,ha,hloss⟩ := hJ (jump e) (2 * jump e) (by linarith) (by linarith)
  have hv : (0 : ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  obtain ⟨r₅,hr5,hunit⟩ := unit_large (max 1 (2/e.regime.v))
  refine ⟨s * (ENNReal.ofReal (a/2) * (s*s) * c), max r₁ (max r₂ (max r₃ (max r₄ r₅))),
    ENNReal.mul_pos hs.ne' (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (mul_ne_zero hs.ne' hs.ne')) hc.ne'), ?_⟩
  intro r hr P R hR hpl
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
  rw [ite_eq_right hp] at hseam
  rw [ite_eq_left hh] at hhelp
  obtain ⟨B,hB,-⟩ := hhelp
  have e1 : helperPart R = wordMass (blockWord B) := by rw [helperPart, hB]
  have e2 : seamPart R = 1 := by rw [seamPart, hseam]
  set ρ := (slack e : ℝ) * P with hρ
  set a₀ := e.half.coordinate
  set T : List Move → List Move → Move → Prop := fun _ _ m => ∃ j J,
    m = (F14.Step.bridge (sideOf a₀) j, J) ∧ (jump e : ℝ) * P ≤ j ∧ (j : ℝ) ≤ 2 * jump e * P ∧
      J.1 = j with hT
  set I : List Move → List Move → Move → ℝ≥0∞ := fun u _ m =>
    innerProb e r P R (lossSlot e r R (wsum u a₀) (lossSize m.1)) (seamNear e P) (seamNear e P) m.2
    with hI
  refine ⟨fun A Z => (if Stays A ρ then 1 else 0) * jumpSup ρ T I Z, ?_, ?_⟩
  · intro A Gm Gp Z hw h0
    have hA : Stays A ρ := by by_contra h; simp [h] at h0
    have hZ : jumpSup ρ T I Z ≠ 0 := fun h => by simp [h] at h0
    obtain ⟨u,v,m,rfl,hu,hv,j,J,rfl,h1,h2,h3⟩ := jumpSup_ne hZ
    refine ⟨(hQ r hr2 R hR hpl A Gm Gp u v j J hw hA hu hv h1 h2 h3).1, fun y hy => ?_⟩
    dsimp only
    rw [ite_eq_left hA, one_mul]
    refine jumpSup_le ?_
    rintro u' v' m' hZ' hu' hv' ⟨j',J',rfl,h1',h2',h3'⟩
    rw [hZ'] at hw hy
    obtain ⟨-,hread⟩ := hQ r hr2 R hR hpl A Gm Gp u' v' j' J' hw hA hu' hv' h1' h2' h3'
    obtain ⟨hoff,-⟩ := hread y hy
    simp only [hI, lossSize]
    rw [← hoff]
    refine inner_ge fun y' b1 b2 b3 b4 hin => ?_
    have ht : y'.trace = y.trace := by unfold TargetedSample.trace; rw [b1, b2, b3]
    have hy' : MainSeen e r P y' (mainWord R A Gm Gp
        (u' ++ (F14.Step.bridge (sideOf a₀) j', J') :: v')) :=
      ⟨b1 ▸ hy.1, b1 ▸ hy.2.1, b4 ▸ hy.2.2.1, by rw [ht]; exact hy.2.2.2⟩
    exact (hread y' hy').2 (by rw [hoff] at hin; exact hin)
  · rw [e1, e2, ite_eq_left hh, tsum_pair, massOf_eq, mul_assoc s]
    refine mul_le_mul' (hsm r hr1 _ (Or.inl le_rfl)) ?_
    have hwin := jump_window (ρ := ρ) (r := r) (a := a) hr0 ha.le
      (N := tailLength r) (lengths he (hr12.trans hr1)).2.2.1 T I ?_
      (s := s) (h := c * (wordMass (blockWord B) * ENNReal.ofReal (1/P^2)))
      (fun k hk => hsm r hr1 k (Or.inr hk)) ?_
    · refine le_trans (le_of_eq ?_) hwin
      rw [pow_one]; ring
    · rintro u v m ⟨j,J,rfl,h1,-,-⟩
      have : ((S08.forgetStep (F14.Step.bridge (sideOf a₀) j)).2 : ℝ) = -(j : ℝ) - 2 := by
        simp [S08.forgetStep, F14.Step.increment]
      dsimp only
      rw [this, abs_of_nonpos (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])]
      linarith
    · intro u v hu hv
      have hz := abs_le.1 (by simpa using hu u.length le_rfl a₀ : |(wsum u a₀ : ℝ)| ≤ ρ)
      have e3 : ∑' m : Move, (if T u v m then moveMass m * I u v m else 0) =
          ∑' m, moveMass m * (if T u v m then I u v m else 0) :=
        tsum_congr fun m => by split_ifs <;> simp
      rw [e3, tsum_moves]
      refine le_trans (mul_le_mul_left (hloss r hr4 (sideOf a₀)) _) ?_
      rw [← ENNReal.tsum_mul_right]
      refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
        (ENNReal.tsum_comp_le_tsum_of_injective (f := fun j => F14.Step.bridge (sideOf a₀) j)
          (fun i j h => by simpa using h) _)
      split_ifs with hjb
      · obtain ⟨h1,h2⟩ := hjb
        change (jump e : ℝ) * P ≤ j at h1
        change (j : ℝ) ≤ 2 * jump e * P at h2
        gcongr
        have hTj : ∀ D : S03.Disk j, T u v (F14.Step.bridge (sideOf a₀) j, ⟨j,D⟩) :=
          fun D => ⟨j,⟨j,D⟩,rfl,h1,h2,rfl⟩
        have hin := hinner r hr3 hP R B hR hB j (lossSlot e r R (wsum u a₀) j)
          (seamNear e P) (seamNear e P) (by linarith) (by linarith) ?_ ?_
          (by rw [Int.cast_natCast, sub_self, abs_zero]; linarith)
          (by rw [Int.cast_natCast, sub_self, abs_zero]; linarith)
        · refine hin.trans (lintegral_mono fun D => (ite_eq_left (hTj D)).ge)
        · unfold lossSlot
          split_ifs <;> push_cast <;> linarith [hz.1, hz.2]
        · unfold lossSlot
          split_ifs <;> push_cast <;> linarith [hz.1, hz.2]
      · simp

end CriticalFK.P578
