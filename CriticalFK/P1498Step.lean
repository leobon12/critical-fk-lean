import CriticalFK.P1498Unique
import CriticalFK.P578Laws
import CriticalFK.P160StepMass

/-! Every next polygon comes from exactly one disk, with the mass of the marked step. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1498
open CriticalFK.I01 F14 S03 P503 P578

/-- The increments of the two sides made by one step. -/
def inc (g : Step) (a : Fin 2) : ℤ := if g.side = (if a = 0 then .left else .right)
  then g.increment else 0

theorem wsum_cons (m : Move) (w : List Move) (a : Fin 2) :
    wsum (m :: w) a = inc m.1 a + wsum w a := by
  simp only [wsum, inc, S08.forgetStep, List.map_cons, List.sum_cons]
  congr!

/-- One step is possible from `(p,x)` and ends in `(p',x')`. -/
structure Moves (p x : ℕ) (g : Step) (p' x' : ℕ) : Prop where
  low : 1 ≤ x
  high : x < p
  left : (x' : ℤ) = x + inc g 0
  right : (p' : ℤ) - x' = p - x + inc g 1
  low' : 1 ≤ x'
  high' : x' < p'
  runs : ∀ s r, g = .face s r → 0 < r.length

/-- The coin which the step needs. -/
def coinOf : Step → Bool | .bridge _ _ => false | .face s _ => s = .right

def uses : Step → ℕ | .bridge _ _ => 0 | .face _ _ => 1

def ringVol : Step → ℕ | .bridge _ _ => 0 | .face _ r => r.length + r.sum

theorem split_exists {p x p' x' : ℕ} {g : Step} (h : Moves p x g p' x')
    (C : S08.Filling) (hC : C.1 = g.child) (N : Disk p') :
    ∃ T : Disk p, ∀ b, (uses g = 1 → b = coinOf g) → TargetSplit ⟨p,T⟩ b x g C ⟨p',N⟩ := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  obtain ⟨c,C⟩ := C
  dsimp only at hC
  subst hC
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · simp [inc, Step.side, Step.increment] at h3 h4
    obtain rfl : p = j + p' + 2 := by omega
    obtain ⟨T,hT⟩ := bridgeAssembly_exists C N
    exact ⟨T, fun b _ => ⟨rfl,hT,rfl,(by change j+2 ≤ x; omega),h2⟩⟩
  · simp [inc, Step.side, Step.increment] at h3 h4
    obtain rfl : p = p' + j + 2 := by omega
    obtain ⟨D,hD⟩ := reroot_preimage N (p'-1) (by omega)
    obtain ⟨T,hT⟩ := bridgeAssembly_exists D C
    exact ⟨T, fun b _ => ⟨D,rfl,hT,hD,rfl,h1,(by change x ≤ p'; omega)⟩⟩
  · have hk := h7 s runs rfl
    have hq : p' + 2 = p + runs.length := by
      cases s <;> simp [inc, Step.side, Step.increment] at h3 h4 <;> omega
    obtain ⟨E,hE⟩ := reroot_preimage N (ringRoot s runs.length p') (ringRoot_le s (by omega))
    obtain ⟨T,hT⟩ := faceAssembly_exists s runs C E (by omega) hk rfl hq
    refine ⟨T, fun b hb => ⟨?_,h1,h2,E,hT,hE⟩⟩
    rw [hb rfl]; cases s <;> simp [coinOf]

theorem split_stats {p x p' : ℕ} {g : Step} {T : Disk p} {b : Bool} {C : S08.Filling}
    {N : Disk p'} (h : TargetSplit ⟨p,T⟩ b x g C ⟨p',N⟩) :
    diskLoops T = uses g + diskLoops C.2 + diskLoops N ∧
    diskVolume T = ringVol g +
      diskVolume C.2 + diskVolume N ∧
    P73.diskEdges N < P73.diskEdges T := by
  obtain ⟨c,C⟩ := C
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩ <;> dsimp only [TargetSplit] at h
  · obtain ⟨rfl,h1,-⟩ := h
    change BridgeAssembly C N T at h1
    obtain ⟨a1,a2⟩ := bridgeAssembly_stats h1
    have a3 := (bridge_children_smaller h1).2
    simp only [uses, ringVol]
    omega
  · obtain ⟨D,rfl,h1,hr,-⟩ := h
    change BridgeAssembly D C T at h1
    obtain ⟨a1,a2⟩ := bridgeAssembly_stats h1
    have a3 := (bridge_children_smaller h1).1
    obtain ⟨b1,b2,b3⟩ := reroot_stats hr
    simp only [uses, ringVol]
    omega
  · obtain ⟨-,-,-,E,h1,hr⟩ := h
    obtain ⟨a1,a2⟩ := faceAssembly_stats h1
    have a3 := (face_children_smaller h1).2
    obtain ⟨b1,b2,b3⟩ := reroot_stats hr
    have := h1.2.1
    simp only [uses, ringVol]
    omega

local notation "Z" => fun p => S03.diskPartition p S03.X
local notation "x₀" => ENNReal.ofReal S03.X

/-- Marked weight times the ratio of the sizes, in the partition functions. -/
theorem step_mass {p x p' x' : ℕ} {g : Step} (h : Moves p x g p' x') :
    S20.markedMass g * ENNReal.ofReal (S03.f p' / S03.f p) ≤
      x₀ ^ ringVol g *
        (Z g.child * Z p') / Z p := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  let b : S08.SideLengths := ⟨x-1, p-x-1⟩
  have hb : b.perimeter = p := by simp only [b, S08.SideLengths.perimeter]; omega
  have hw : 0 ≤ S08.markedWeight g := by
    rcases g with ⟨s, j⟩ | ⟨s, runs⟩ <;> simp only [S08.markedWeight]
    · have := (f_pos j).le; positivity
    · have := (f_pos runs.sum).le; split_ifs <;> positivity
  have hl : S20.markedMass g * ENNReal.ofReal (S03.f p' / S03.f p) = S08.peelStepMass b g := by
    rw [S20.markedMass, ← ENNReal.ofReal_mul hw, ← mul_div_assoc]
    obtain ⟨c,hc,hc'⟩ : ∃ c, S08.lengthStep b g = some c ∧ c.perimeter = p' := by
      rcases g with ⟨_ | _, j⟩ | ⟨_ | _, runs⟩ <;>
        simp [inc, Step.side, Step.increment] at h3 h4 <;>
        [skip; skip; have hk := h7 _ _ rfl; have hk := h7 _ _ rfl] <;>
        refine ⟨_, ite_eq_left ?_, ?_⟩ <;>
        simp only [b, S08.SideLengths.get, S08.SideLengths.set, S08.SideLengths.perimeter] <;> omega
    simp only [S08.peelStepMass, hc, hc', hb]
  rw [hl]
  rcases g with ⟨s, j⟩ | ⟨s, runs⟩
  · simp only [ringVol]
    rw [P160.bridge_mass P73.E3_3_of, hb]
    have hq : p - 2 - j = p' := by
      cases s <;> simp [inc, Step.side, Step.increment] at h3 h4 <;> omega
    rw [hq, pow_zero, one_mul]
    gcongr
    split_ifs
    · exact le_rfl
    · exact zero_le
  · refine (P160.face_mass P73.E3_3_of b s runs).trans ?_
    have hq : p + runs.length - 2 = p' := by
      cases s <;> simp [inc, Step.side, Step.increment] at h3 h4 <;> omega
    rw [hb, hq]
    gcongr
    split_ifs
    · exact le_rfl
    · exact zero_le

/-- Masses of the disk and its two parts; a ring pays for one coin. -/
theorem split_mass {p x p' x' : ℕ} {g : Step} (hm : Moves p x g p' x') {T : Disk p} {b : Bool}
    {C : S08.Filling} (hC : C.1 = g.child) {N : Disk p'}
    (h : TargetSplit ⟨p,T⟩ b x g C ⟨p',N⟩) :
    moveMass (g,C) * ENNReal.ofReal (S03.f p' / S03.f p) * S03.criticalDisk p' {N} ≤
      S03.criticalDisk p {T} * (1/2) ^ uses g := by
  obtain ⟨s1,s2,-⟩ := split_stats h
  have h2 : (2 : ℝ≥0∞) ^ uses g * (1/2) ^ uses g = 1 := by
    rw [← mul_pow, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  obtain ⟨z1,z2,-⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of g.child
  obtain ⟨y1,y2,-⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of p'
  rw [moveMass_eq, dite_eq_left hC]
  simp only [S03.criticalDisk, P71.boltzmann_atom, S03.diskWeight, s1, s2, hC]
  have hs := step_mass hm
  calc _ = S20.markedMass g * ENNReal.ofReal (S03.f p' / S03.f p) *
        (2 ^ diskLoops C.2 * x₀ ^ diskVolume C.2 / Z g.child *
          (2 ^ diskLoops N * x₀ ^ diskVolume N / Z p')) := by ring
    _ ≤ x₀ ^ ringVol g * (Z g.child * Z p') / Z p *
        (2 ^ diskLoops C.2 * x₀ ^ diskVolume C.2 / Z g.child *
          (2 ^ diskLoops N * x₀ ^ diskVolume N / Z p')) := by gcongr
    _ = (Z g.child * (Z g.child)⁻¹) * (Z p' * (Z p')⁻¹) * (x₀ ^ ringVol g * (Z p)⁻¹ *
        (2 ^ diskLoops C.2 * x₀ ^ diskVolume C.2 * (2 ^ diskLoops N * x₀ ^ diskVolume N))) := by
      simp only [div_eq_mul_inv]; ring
    _ = (2 ^ uses g * (1/2) ^ uses g) * (x₀ ^ ringVol g * (Z p)⁻¹ *
        (2 ^ diskLoops C.2 * x₀ ^ diskVolume C.2 * (2 ^ diskLoops N * x₀ ^ diskVolume N))) := by
      rw [ENNReal.mul_inv_cancel z1.ne' z2, ENNReal.mul_inv_cancel y1.ne' y2, h2]; simp
    _ = _ := by simp only [div_eq_mul_inv, pow_add]; ring

end CriticalFK.P1498
