import CriticalFK.P1253
import CriticalFK.P1285
import CriticalFK.P1286
import CriticalFK.P1287Gluing
import CriticalFK.P1288
import CriticalFK.P487Disk
import CriticalFK.P508Plan

/-! P1254: chronological geometry in the original sphere (`CriticalFK.P508.Gap2`).
The drawing predicate reads only the sample of a joined disk. A tree disk with the
right number of darts therefore turns every sample into a joined disk (not an exact
one), and the drawing theorems of P506 apply to the original sphere. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1254
open I01

/-- The code of a tree with m edges. -/
def treeCode : ℕ → F14.DiskCode
  | 0 => .point
  | m+1 => .bridge (treeCode m) .point

theorem treeCode_spec (m : ℕ) : (treeCode m).WellFormed ∧
    (treeCode m).perimeter = 2*m ∧ (treeCode m).volume = 0 := by
  induction m with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | succ m ih =>
    refine ⟨⟨ih.1, trivial⟩, ?_, ?_⟩
    · simp only [treeCode, F14.DiskCode.perimeter, ih.2.1]; omega
    · simp only [treeCode, F14.DiskCode.volume, ih.2.2]

/-- Every sample of the original map is the sample of some joined disk. -/
theorem exists_joined (hd : DiskEncoding) {n : ℕ} (s : ST1.Sample (ST4.size n)) :
    ∃ (p : ℕ) (D : S03.Disk p) (J : JoinedDisk p D), J.index = n ∧ HEq J.sample s := by
  obtain ⟨hw, hp, hv⟩ := treeCode_spec (n+1)
  obtain ⟨T, hT, -⟩ := hd.2.1 _ hw
  obtain ⟨h1, h2, -⟩ := hd.2.2 _ T hT
  have hc : Nat.card (S03.TutteSide (ST1.representative s.1)) =
      Nat.card (S03.RingDart T.2 S03.pointDisk) := by
    have h3 := P487.card_dart (D := T.2)
    have h4 := P487.card_dart (D := S03.pointDisk)
    have h5 : ((ST4.size n : ℕ+) : ℕ) = n+1 := rfl
    have : Finite (S03.DiskDart T.2) := by
      cases T.2 with
      | inl u => exact inferInstanceAs (Finite (Fin 0))
      | inr T => exact inferInstanceAs (Finite (ST1.Dart T.1))
    have : Finite (S03.DiskDart S03.pointDisk) := inferInstanceAs (Finite (Fin 0))
    rw [Nat.card_eq_fintype_card, P70.tutteSide_card, h5, Nat.card_sum, Nat.card_sum, h3, h4,
      ← h2, hv, ← h1, hp, Nat.card_prod]
    simp [S03.diskVolume, S03.pointDisk]
    omega
  have : Finite (S03.RingDart T.2 S03.pointDisk) :=
    Nat.finite_of_card_ne_zero (by
      rw [← hc, Nat.card_eq_fintype_card, P70.tutteSide_card]
      have := (ST4.size n).pos
      omega)
  exact ⟨T.1, T.2, ⟨n, s, (ST1.root _, false), (Finite.card_eq.mp hc).some⟩, rfl, HEq.rfl⟩

/-- One retained step is drawn in the original sphere. -/
theorem drawing (hd : DiskEncoding) {n : ℕ} (s : ST1.Sample (ST4.size n)) (c : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative s.1)) (hc : c.WellFormed)
    (hT : P506.DiskGeometry T) (hU : P506.DiskGeometry U)
    (h : retainedEmbedding c T = some U) :
    originalDrawsAdvance s c T U (originalAdvanceCode s c T U) := by
  obtain ⟨p, D, J, hn, hs⟩ := exists_joined hd s
  obtain ⟨m, s', t, e⟩ := J
  dsimp only at hn hs
  subst hn
  obtain rfl := eq_of_heq hs
  exact P506.drawing_of_retained P1285.Gap5_of P1286.Gap6_of ⟨m, s', t, e⟩ c T U hc hT hU h

theorem trunkPoint_eq_chain {n : ℕ} (s : ST1.Sample (ST4.size n))
    (z : EmbeddedCode (ST1.representative s.1)) (t : ℝ) :
    originalTrunkPoint s z t =
      let states := embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2
      P506.clampedChain (states.length-1) (fun i =>
        let T := states[i]?.getD z.2
        let U := states[i+1]?.getD T
        polygonalPoint s (ST4.uniformization (ST1.representative s.1).1 s.2 T.tip)
          (originalAdvanceCode s ((F14.DiskCode.retained^[i]) z.1) T U))
        (F14.segmentBudget z.1.perimeter * t) := by
  simp only [originalTrunkPoint, P506.clampedChain, Nat.sub_sub]

/-- Clamping: the chain is constant before 0 and after its number of pieces. -/
theorem chain_left {X : Type*} (k : ℕ) (f : ℕ → ℝ → X) {t : ℝ} (ht : t ≤ 0) :
    P506.clampedChain k f t = P506.clampedChain k f 0 := by
  have h : max 0 (min (k:ℝ) t) = max 0 (min (k:ℝ) 0) := by
    rw [max_eq_left ((min_le_right _ _).trans ht), max_eq_left (min_le_right _ _)]
  simp only [P506.clampedChain, h]

theorem chain_right {X : Type*} (k : ℕ) (f : ℕ → ℝ → X) {t : ℝ} (ht : (k:ℝ) ≤ t) :
    P506.clampedChain k f t = P506.clampedChain k f k := by
  simp only [P506.clampedChain, min_eq_left ht, min_self]

theorem realization (hd : DiskEncoding) {n : ℕ} (x : FiniteSample n)
    (z : EmbeddedCode (ST1.representative x.1.1)) (hz : z ∈ sphereBalancedCodes x) :
    Continuous (originalTrunkPoint x.1 z) ∧ (originalTrunk x.1 z).Padded := by
  obtain ⟨hg, hp⟩ := P1253.sphere_good hd x z hz
  let p := z.1.perimeter
  let states := embeddedSegment p (F14.segmentBudget p) z.1 z.2
  obtain ⟨hlen, hlong, hsteps⟩ := P1288.Gap8_of P1282.Gap2_of P1283.Gap3_of
    P1253.inheritance _ _ p (F14.segmentBudget p) z.1 z.2 hg.wf hg.rep hg.geo
  have hbudget : 0 < F14.segmentBudget p := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hnot : z.1 ≠ .point := by
    intro he
    rw [he] at hp
    exact absurd hp (Nat.lt_irrefl 0)
  have hband : F14.InBand p z.1.perimeter := by
    change F14.InBand z.1.perimeter z.1.perimeter
    constructor <;> omega
  have hlength : 1 < states.length := hlong hbudget hband hnot
  let place := ST4.uniformization (ST1.representative x.1.1).1 x.1.2
  let base := fun i : ℕ => place (states[i]?.getD z.2).tip
  let codes := fun i : ℕ =>
    let T := states[i]?.getD z.2
    let U := states[i+1]?.getD T
    originalAdvanceCode x.1 ((F14.DiskCode.retained^[i]) z.1) T U
  have hpieces : ∀ i < states.length-1, (codes i).Valid x.1 ∧
      polygonalPoint x.1 (base i) (codes i) 0 = base i ∧
      polygonalPoint x.1 (base i) (codes i) 1 = base (i+1) ∧
      range (fun t : unitInterval => polygonalPoint x.1 (base i) (codes i) t) ⊆ univ := by
    intro i hi
    have hi' : i+1 < states.length := by omega
    obtain ⟨hw, hT, hU, hret, -⟩ := hsteps i hi'
    have h := drawing hd x.1 _ _ _ hw hT hU hret
    refine ⟨h.1, h.2.1, h.2.2.1.trans ?_, subset_univ _⟩
    change place _ = place _
    congr 2
    exact P506.list_default_irrelevant states (i+1) hi' _ _
  have hchain := (P1287.Gap7_of n x.1 (states.length-1) base codes univ (by omega) hpieces).1
  have heq : originalTrunkPoint x.1 z = fun t =>
      P506.clampedChain (states.length-1) (fun i => polygonalPoint x.1 (base i) (codes i))
        (F14.segmentBudget p * t) := funext (trunkPoint_eq_chain x.1 z)
  have hcont : Continuous (originalTrunkPoint x.1 z) := by
    rw [heq]
    exact hchain.comp (continuous_const.mul continuous_id)
  have hB : (0:ℝ) < F14.segmentBudget p := by exact_mod_cast hbudget
  have hcurve : ∀ t, (originalTrunk x.1 z).curve t = originalTrunkPoint x.1 z t := by
    intro t
    simp only [originalTrunk, dite_eq_left hcont, ContinuousMap.coe_mk]
  have hlife : (F14.segmentBudget p : ℝ) * (originalTrunk x.1 z).lifetime =
      ((states.length-1 : ℕ) : ℝ) := by
    have h1 : states.length - 1 = (S19.balancedSegment z.1).word.length := by
      have : states.length = (F14.runSegment p (F14.segmentBudget p) z.1).word.length + 1 := hlen
      rw [this]; rfl
    rw [h1]
    exact mul_div_cancel₀ _ hB.ne'
  refine ⟨hcont, ?_, ?_⟩
  · intro r hr
    rw [hcurve, hcurve, heq]
    dsimp only
    rw [mul_zero, chain_left _ _ (mul_nonpos_of_nonneg_of_nonpos hB.le hr)]
  · intro r hr
    rw [hcurve, hcurve, heq]
    dsimp only
    rw [hlife, chain_right _ _ (hlife ▸ mul_le_mul_of_nonneg_left hr hB.le)]

/-- The statement holds for every sample; only `DiskEncoding` is used. -/
theorem Gap2_of : CriticalFK.P508.Gap2 :=
  fun hd _ _ _ => Filter.Eventually.of_forall fun x z hz => realization hd x z hz

#print axioms Gap2_of
end CriticalFK.P1254
