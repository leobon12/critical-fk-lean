import CriticalFK.P1498

/-! P1491, law of the disk in use, first part: one step of the targeted exploration from above. `P1498` bounds the law of a prefix from below;
here the glued disk is determined by its parts, and the mass inequality is reversed. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1491
open CriticalFK.I01 F14 S03 P503 P578 P1498

theorem bridge_same {p q : ℕ} {D : Disk p} {E : Disk q} {T T' : Disk (p+q+2)} (h : BridgeAssembly D E T) (h' : BridgeAssembly D E T') :
    T = T' := by
  obtain ⟨D', hr⟩ := isReroot_exists D (if p ≤ q then 0 else p-1)
  obtain ⟨a, ha⟩ := encodes_exists D' fun _ => false
  obtain ⟨b, hb⟩ := encodes_exists E fun _ => false
  have := represents_unique _ (encodes_bridge ha hb hr h).2.1 (encodes_bridge ha hb hr h').2.1
  cases this; rfl

theorem face_same {l q p : ℕ} {side : Side} {runs : List ℕ} {D : Disk l} {E : Disk q} {T T' : Disk p} (hp : 0 < p)
    (h : FaceAssembly side runs D E T) (h' : FaceAssembly side runs D E T') : T = T' := by
  have hs : side = if (side = .right : Bool) then .right else .left := by cases side <;> simp
  obtain ⟨E', hr⟩ := isReroot_exists E (ringRoot side runs.length q)
  obtain ⟨a, ha⟩ := encodes_exists D fun _ => (side = .right : Bool)
  obtain ⟨b, hb⟩ := encodes_exists E' fun _ => (side = .right : Bool)
  have := represents_unique _ (encodes_ring (coins := fun _ => (side = .right : Bool)) hp hs ha hb hr h).2.1
    (encodes_ring (coins := fun _ => (side = .right : Bool)) hp hs ha hb hr h').2.1
  cases this; rfl

/-- The glued disk is determined by the step, the child and the next polygon. -/
theorem split_same {p : ℕ} {T T' : Disk p} {b b' : Bool} {x : ℕ} {g : Step} {C N : S08.Filling}
    (h : TargetSplit ⟨p,T⟩ b x g C N) (h' : TargetSplit ⟨p,T'⟩ b' x g C N) : T = T' := by
  obtain ⟨c, C⟩ := C
  obtain ⟨n, N⟩ := N
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩ <;> dsimp only [TargetSplit] at h h'
  · obtain ⟨rfl, h1, -⟩ := h
    obtain ⟨e, h1', -⟩ := h'
    exact bridge_same h1 h1'
  · obtain ⟨D, rfl, h1, hr, -⟩ := h
    obtain ⟨D', e, h1', hr', -⟩ := h'
    obtain rfl := reroot_source_unique hr hr'
    exact bridge_same h1 h1'
  · obtain ⟨-, hx, hx', E, h1, hr⟩ := h
    obtain ⟨-, -, -, E', h1', hr'⟩ := h'
    obtain rfl := reroot_source_unique hr hr'
    exact face_same (by omega) h1 h1'

local notation "Z" => fun p => S03.diskPartition p S03.X
local notation "x₀" => ENNReal.ofReal S03.X

theorem ring_ratio (k l q p : ℕ) (hq' : q + 2 = p + k) : ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * (1 / 2 : ℝ) ^ (k + l) * S03.f l * S03.f q / S03.f p) =
    x₀ ^ (k + l) * (Z l * Z q) / Z p := by
  have hc := P75.cStar_pos
  have hX : 0 < S03.X := P75.X_pos
  have e : S03.cStar⁻¹ ^ 2 * (1 / 2 : ℝ) ^ (k + l) * S03.f l * S03.f q / S03.f p =
      S03.X ^ (k + l) * (S03.F l S03.X * S03.F q S03.X / S03.F p S03.X) := by
    have hcp : S03.cStar ^ (-(p:ℤ)) = S03.cStar ^ (-2 : ℤ) * S03.cStar ^ (k + l) * S03.cStar ^ (-(l:ℤ)) * S03.cStar ^ (-(q:ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hc.ne', ← zpow_add₀ hc.ne', ← zpow_add₀ hc.ne']
      congr 1; push_cast; omega
    have e2 : S03.cStar⁻¹ ^ 2 = S03.cStar ^ (-2 : ℤ) := by
      rw [zpow_neg, inv_pow]; norm_cast
    unfold S03.f
    rw [hcp, P160.half_eq, mul_pow, e2]
    set c1 := S03.cStar ^ (-2 : ℤ)
    set c2 := S03.cStar ^ (k + l)
    set c3 := S03.cStar ^ (-(l:ℤ))
    set c4 := S03.cStar ^ (-(q:ℤ))
    have hne : c1 * c2 * c3 * c4 ≠ 0 := by positivity
    rw [show c1 * (c2 * S03.X ^ (k + l)) * (c3 * S03.F l S03.X) * (c4 * S03.F q S03.X) =
      (c1 * c2 * c3 * c4) * (S03.X ^ (k + l) * (S03.F l S03.X * S03.F q S03.X)) by ring,
      mul_div_mul_left _ _ hne, mul_div_assoc]
  rw [e, ENNReal.ofReal_mul (by positivity), P160.ofReal_ratio P73.E3_3_of, ENNReal.ofReal_pow hX.le]
  exact (mul_div_assoc _ _ _).symm

/-- `P1498.step_mass` as an equality. -/
theorem step_mass_eq {p x p' x' : ℕ} {g : Step} (h : Moves p x g p' x') :
    S20.markedMass g * ENNReal.ofReal (S03.f p' / S03.f p) = x₀ ^ ringVol g * (Z g.child * Z p') / Z p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases g with ⟨s, j⟩ | ⟨s, runs⟩
  · have hq : j + p' + 2 = p := by
      cases s <;> simp [inc, Step.side, Step.increment] at h3 h4 <;> omega
    have := P160.f_ratio P73.E3_3_of j p' p hq 1 zero_le_one
    have hw : (0:ℝ) ≤ S08.markedWeight (.bridge s j) := by
      have := (f_pos j).le; simp only [S08.markedWeight]; positivity
    rw [S20.markedMass, ← ENNReal.ofReal_mul hw, ← mul_div_assoc]
    simp only [S08.markedWeight, ringVol, pow_zero, one_mul]
    simp only [mul_one, ENNReal.ofReal_one, one_mul] at this
    exact this
  · have hk := h7 s runs rfl
    have hq : p' + 2 = p + runs.length := by
      cases s <;> simp [inc, Step.side, Step.increment] at h3 h4 <;> omega
    have hw : (0:ℝ) ≤ S08.markedWeight (.face s runs) := by
      have := (f_pos runs.sum).le; simp only [S08.markedWeight]; split_ifs <;> positivity
    rw [S20.markedMass, ← ENNReal.ofReal_mul hw, ← mul_div_assoc]
    simp only [S08.markedWeight, hk, ite_true, ringVol]
    exact ring_ratio _ _ _ _ hq

/-- `P1498.split_mass`, reversed. -/
theorem split_mass_ge {p x p' x' : ℕ} {g : Step} (hm : Moves p x g p' x') {T : Disk p} {b : Bool} {C : S08.Filling} (hC : C.1 = g.child)
    {N : Disk p'} (h : TargetSplit ⟨p,T⟩ b x g C ⟨p',N⟩) :
    S03.criticalDisk p {T} * (1/2) ^ uses g ≤ moveMass (g,C) * ENNReal.ofReal (S03.f p' / S03.f p) * S03.criticalDisk p' {N} := by
  obtain ⟨s1, s2, -⟩ := split_stats h
  have h2 : (2 : ℝ≥0∞) ^ uses g * (1/2) ^ uses g = 1 := by
    rw [← mul_pow, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  obtain ⟨z1, z2, -⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of g.child
  obtain ⟨y1, y2, -⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of p'
  rw [moveMass_eq, dite_eq_left hC]
  simp only [S03.criticalDisk, P71.boltzmann_atom, S03.diskWeight, s1, s2, hC]
  refine le_of_eq (Eq.symm ?_)
  calc _ = S20.markedMass g * ENNReal.ofReal (S03.f p' / S03.f p) *
        (2 ^ diskLoops C.2 * x₀ ^ diskVolume C.2 / Z g.child * (2 ^ diskLoops N * x₀ ^ diskVolume N / Z p')) := by ring
    _ = x₀ ^ ringVol g * (Z g.child * Z p') / Z p *
        (2 ^ diskLoops C.2 * x₀ ^ diskVolume C.2 / Z g.child * (2 ^ diskLoops N * x₀ ^ diskVolume N / Z p')) := by rw [step_mass_eq hm]
    _ = (Z g.child * (Z g.child)⁻¹) * (Z p' * (Z p')⁻¹) * (x₀ ^ ringVol g * (Z p)⁻¹ *
        (2 ^ diskLoops C.2 * x₀ ^ diskVolume C.2 * (2 ^ diskLoops N * x₀ ^ diskVolume N))) := by simp only [div_eq_mul_inv]; ring
    _ = (2 ^ uses g * (1/2) ^ uses g) * (x₀ ^ ringVol g * (Z p)⁻¹ *
        (2 ^ diskLoops C.2 * x₀ ^ diskVolume C.2 * (2 ^ diskLoops N * x₀ ^ diskVolume N))) := by
      rw [ENNReal.mul_inv_cancel z1.ne' z2, ENNReal.mul_inv_cancel y1.ne' y2, h2]; simp
    _ = _ := by simp only [div_eq_mul_inv, pow_add]; ring

theorem coin_integral (F : Bool → ℝ≥0∞) : ∫⁻ b, F b ∂I01.coinLaw = 1/2 * F false + 1/2 * F true := by
  rw [I01.coinLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]; rfl

/-- The first coin and the others. -/
theorem tape_head (m : ℕ) (G : Bool → List Bool → ℝ≥0∞) :
    ∫⁻ c, G (c.headD false) (c.drop 1) ∂tape (m+1) = 1/2 * ∫⁻ c, G false c ∂tape m + 1/2 * ∫⁻ c, G true c ∂tape m := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => I01.coinLaw) 0
  rw [tape, tape, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  have e : (fun u : Fin (m+1) → Bool => G ((List.ofFn u).headD false) ((List.ofFn u).drop 1)) =
      fun u => (fun z : Bool × (Fin m → Bool) => G z.1 (List.ofFn z.2)) (MeasurableEquiv.piFinSuccAbove (fun _ => Bool) 0 u) := by
    funext u
    simp only [List.ofFn_succ, List.headD_cons, List.drop_succ_cons, List.drop_zero]
    rfl
  rw [e]
  refine (h.lintegral_comp (measurable_of_countable fun z : Bool × (Fin m → Bool) => G z.1 (List.ofFn z.2))).trans ?_
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable, coin_integral]

/-- Every executed step is a splitting which keeps the target. -/
theorem moves_of_split {T C N : S08.Filling} {b : Bool} {x y : ℕ} {g : Step} (h : TargetSplit T b x g C N)
    (hs : slotDestination T.1 x [g] = some (1,y)) : Moves T.1 x g N.1 y ∧ C.1 = g.child ∧ (uses g = 1 → b = coinOf g) := by
  obtain ⟨t, T⟩ := T
  obtain ⟨c, C⟩ := C
  obtain ⟨n, N⟩ := N
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩ <;> dsimp only [TargetSplit] at h hs ⊢
  · obtain ⟨rfl, -, h2, h3, h4⟩ := h
    cases h2
    obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x-1, by omega⟩
    simp only [slotDestination] at hs
    rw [ite_eq_right (by omega)] at hs
    obtain ⟨k, hk⟩ : ∃ k, i + 1 - (c + 2) = k := ⟨_, rfl⟩
    rw [hk] at hs
    cases k with
    | zero => simp [slotDestination] at hs
    | succ k =>
      simp [slotDestination] at hs
      refine ⟨⟨by omega, by omega, ?_, ?_, by omega, by omega, by rintro s r ⟨⟩⟩, rfl, by simp [uses]⟩ <;>
        simp [inc, Step.side, Step.increment] <;> omega
  · obtain ⟨D, rfl, -, -, h2, h3, h4⟩ := h
    cases h2
    obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x-1, by omega⟩
    simp only [slotDestination] at hs
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show n + c + 2 - (c + 2) = n by omega] at hs
    rcases h4.eq_or_lt with h5 | h5
    · rw [h5, Nat.mod_self] at hs; simp [slotDestination] at hs
    · rw [Nat.mod_eq_of_lt h5] at hs
      simp [slotDestination] at hs
      refine ⟨⟨by omega, by omega, ?_, ?_, by omega, by omega, by rintro s r ⟨⟩⟩, rfl, by simp [uses]⟩ <;>
        simp [inc, Step.side, Step.increment] <;> omega
  · obtain ⟨h0, h1, h2, E, ⟨h3, h4, h5, -⟩, -⟩ := h
    obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x-1, by omega⟩
    refine ⟨?_, h4.symm, fun _ => by rw [h0]; cases b <;> simp [coinOf]⟩
    cases s with
    | left =>
      simp only [slotDestination] at hs
      obtain ⟨k, hk⟩ : ∃ k, i + 1 + runs.length - 2 = k := ⟨_, rfl⟩
      rw [hk] at hs
      cases k with
      | zero => simp [slotDestination] at hs
      | succ k =>
        simp [slotDestination] at hs
        refine ⟨by omega, by omega, ?_, ?_, by omega, by omega, by rintro s r ⟨⟩; exact h3⟩ <;>
          simp [inc, Step.side, Step.increment] <;> omega
    | right =>
      simp only [slotDestination] at hs
      rw [show t + runs.length - 2 = n by omega] at hs
      rcases (show i + 1 ≤ n by omega).eq_or_lt with h6 | h6
      · rw [h6, Nat.mod_self] at hs; simp [slotDestination] at hs
      · rw [Nat.mod_eq_of_lt h6] at hs
        simp [slotDestination] at hs
        refine ⟨by omega, by omega, ?_, ?_, by omega, by omega, by rintro s r ⟨⟩; exact h3⟩ <;>
          simp [inc, Step.side, Step.increment] <;> omega

end CriticalFK.P1491
