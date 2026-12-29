import CriticalFK.P578Loss

/-! The recipe with a large ring in the preparation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

/-- The runs of a ring step, read from the first outer corner. -/
def ringRuns : F14.Step → List ℕ
  | .bridge _ _ => []
  | .face side runs => if side = .left then runs else runs.reverse

theorem ringRuns_step (side : F14.Side) (runs : List ℕ) : ringRuns (ringStep side runs) = runs := by
  by_cases h : side = .left <;> simp [ringRuns, ringStep, h]

theorem ringStep_child (side : F14.Side) (runs : List ℕ) :
    (ringStep side runs).child = runs.sum := by
  unfold ringStep F14.Step.child
  split_ifs <;> simp

def partialSum (runs : List ℕ) (i : ℕ) : ℤ := ((runs.take i).sum : ℤ)

theorem partialSum_mono (runs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    partialSum runs i ≤ partialSum runs j := by
  unfold partialSum
  exact_mod_cast (List.take_sublist_take_left h).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem partialSum_le (runs : List ℕ) (i : ℕ) : partialSum runs i ≤ runs.sum := by
  unfold partialSum
  exact_mod_cast (List.take_sublist i runs).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- The place of the label in the ring leaves room for both chunks. -/
theorem index_room {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hP : 1 ≤ P)
    {R : PassageRecord} (hR : RegularRecord e r P R) (hk : e.kind ≠ .none) {a₁ : ℤ}
    (ha : |(a₁ : ℝ)| ≤ (slack e : ℝ) * P) (k : ℕ) (hk1 : (jump e : ℝ) * P ≤ k) :
    seamFar e P ≤ ringIndex e r R a₁ k ∧ ringIndex e r R a₁ k + seamFar e P + 1 ≤ k := by
  have hP0 : 0 < P := by linarith
  obtain ⟨p1,-,-,p4,p5,p6,p7,p8,p9⟩ := parameters he hP0 hR hk
  have hf : (seamFar e P : ℝ) ≤ e.regime.D * P := Nat.floor_le (by linarith)
  have ha' := abs_le.1 ha
  unfold ringIndex
  split_ifs
  · have h1 : (seamFar e P : ℝ) ≤ ((1 + protectedCut e r R - a₁ : ℤ) : ℝ) := by
      push_cast; linarith
    have h2 : ((1 + protectedCut e r R - a₁ + seamFar e P + 1 : ℤ) : ℝ) ≤ (k : ℤ) := by
      push_cast; linarith
    have h1' : (seamFar e P : ℤ) ≤ 1 + protectedCut e r R - a₁ := by exact_mod_cast h1
    have h2' := Int.cast_le.1 h2
    omega
  · have h1 : (seamFar e P : ℝ) ≤ (((k : ℤ) - 2 + a₁ - protectedCut e r R : ℤ) : ℝ) := by
      push_cast; linarith
    have h2 : (((k : ℤ) - 2 + a₁ - protectedCut e r R + seamFar e P + 1 : ℤ) : ℝ) ≤ (k : ℤ) := by
      push_cast; linarith
    have h1' : (seamFar e P : ℤ) ≤ (k : ℤ) - 2 + a₁ - protectedCut e r R := by exact_mod_cast h1
    have h2' := Int.cast_le.1 h2
    omega

theorem gain_case (hL : PrefixLaw) (hO : OffsetMass) (hS : SmallMass) (hJ : RingMass)
    (hQ : GainReading) {e : PassageCase} {d : ℕ} (he : e.Valid d) (hk : e.kind = .positive) :
    ∃ δ : TargetedDesign, δ.Valid ∧ ∃ (κ : ℝ≥0∞) (r₀ : ℝ), 0 < κ ∧ κ < ∞ ∧ ∀ r ≥ r₀,
      IsProbabilityMeasure (targetedLaw e δ r (unitPerimeter r)) ∧
      κ • (referenceRecord e r (unitPerimeter r)).restrict
          {R | RegularRecord e r (unitPerimeter r) R} ≤
        targetedRecords e δ r (unitPerimeter r) := by
  refine recipe hL hO he ?_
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
    refine ⟨(hQ r hr2 R X Y hR hpl hXY u v Gm Gp Z runs J hw hu hv' hZ h1 h2).1, fun y hy => ?_⟩
    dsimp only
    rw [ite_eq_left hZ, mul_one]
    refine jumpSup_le ?_
    rintro u' v' m' hA' hu' hv' ⟨runs',J',rfl,h1',h2'⟩
    rw [hA'] at hw hy
    obtain ⟨-,hread⟩ := hQ r hr2 R X Y hR hpl hXY u' v' Gm Gp Z runs' J' hw hu' hv' hZ h1' h2'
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

end CriticalFK.P578
