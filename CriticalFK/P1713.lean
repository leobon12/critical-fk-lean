import CriticalFK.P1713Cut
import CriticalFK.P960Numbers
import CriticalFK.P1664Plan

/-! P1713: the survivor of the root caller at a stopping rule is critical given its perimeter. The root numbers are
independent of filling and signs and give the source and the target; the words at which the rule stops are prefix free. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1713
open I01 S08 S48 F14 P798

theorem fixedCut_signs (i t v C) (D : Filling) (u : Seeds) :
    FixedCut i t v C (D, P953.signs u) ↔ FixedCut i t v C (D, u) := by
  cases hJ : joinedDisk D.2 with
  | none => simp only [FixedCut, hJ]
  | some J =>
    simp only [FixedCut, hJ]
    exact iff_of_eq (congrArg (Cut (P952.startState J i t) v C)
      (peelTrace_congr J.sample (P953.signs u) u (fun _ => rfl) _ _))

/-- The root numbers are independent of the steps and the survivor along a fixed route. -/
theorem numbers_cut {k : ℕ} (hk : 0 < k) (i t : ℕ) {B : Set Numbers} (hB : MeasurableSet B) (v C) :
    fanLaw k {x | rootNumbers x ∈ B ∧ FixedCut i t v C x} = numbersLaw B * fanLaw k {x | FixedCut i t v C x} := by
  have hW := fixedCut_measurable i t v C
  have hE : MeasurableSet {x | rootNumbers x ∈ B ∧ FixedCut i t v C x} :=
    (P657.rootNumbers_measurable hB).inter hW
  rw [P953.fanLaw_apply k hE, P953.fanLaw_apply k hW, ← lintegral_const_mul _ (measurable_of_countable _)]
  refine lintegral_congr fun D => ?_
  obtain ⟨J, hJ, -⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨k, D⟩ hk).1
  have hr (u) : rootNumbers (⟨k, D⟩, u) = P657.numbersAt J.interior.key u := by
    simp only [rootNumbers, hJ]; rfl
  have hW' : MeasurableSet {u : Seeds | FixedCut i t v C (⟨k, D⟩, u)} :=
    (measurable_const.prodMk measurable_id) hW
  have h := (P953.numbers_signs_indep J.interior.key).measure_inter_preimage_eq_mul _ _ hB hW'
  have hs : P953.signs ⁻¹' {u : Seeds | FixedCut i t v C (⟨k, D⟩, u)} = {u : Seeds | FixedCut i t v C (⟨k, D⟩, u)} := by
    ext u
    exact fixedCut_signs i t v C ⟨k, D⟩ u
  rw [hs, ← Measure.map_apply (P657.numbersAt_measurable _) hB, P657.numbersAt_law] at h
  change seedsLaw {u | rootNumbers (⟨k, D⟩, u) ∈ B ∧ FixedCut i t v C (⟨k, D⟩, u)} = _
  simp only [hr]
  exact h

/-- At good numbers the root caller runs along the fixed route. -/
theorem caller_fixed {D : Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) {w} (hk : 0 < D.1)
    (hw : P657.ValidWindow D.1 w) (hg : GoodNumbers D.1 w (P657.numbersAt J.interior.key u)) :
    let i := sourceSlot D.1 w (P657.numbersAt J.interior.key u)
    let t := firstSlot D.1 w (P657.numbersAt J.interior.key u)
    callerTrace (seeded J u) (startCaller J u w) = routeTrace (seeded J u) J.interior i ((i + t) % D.1) ∧
    P660.stateOf (seeded J u) (startCaller J u w) =
      after (P952.startState J i t) (routeTrace (seeded J u) J.interior i ((i + t) % D.1)) := by
  intro i t
  have h := P953.start_root J u w hk hw
  have hp : (startCaller J u w).poolKey = J.interior.key := by cases w <;> rfl
  have hd : (startCaller J u w).disk = J.interior := by cases w <;> rfl
  have ht := h.target (sourceSeed u J.interior.key) (by rw [hp]; exact hg.2.1)
  rw [hp, hd] at ht
  change _ = J.interior.boundary[(t + i) % D.1]? at ht
  have hl : J.interior.boundary.length = D.1 := P656.boundary_length _
  have hm : (t + i) % D.1 < J.interior.boundary.length := by rw [hl]; exact Nat.mod_lt _ hk
  rw [List.getElem?_eq_getElem hm] at ht
  have hn : J.interior.boundary.Nodup := hd ▸ h.nodup
  have hi : J.interior.boundary.idxOf J.interior.boundary[(t + i) % D.1] = (i + t) % D.1 := by
    rw [hn.idxOf_getElem, Nat.add_comm]
  have hs : (startCaller J u w).sourceIndex = i := h.source
  have htr : callerTrace (seeded J u) (startCaller J u w) =
      routeTrace (seeded J u) J.interior i ((i + t) % D.1) := by
    unfold callerTrace
    rw [ht]
    simp only [hd, hi, hs]
  refine ⟨htr, funext fun l => ?_⟩
  unfold P660.stateOf after
  rw [htr, ht]
  simp only [Option.getD_some, hd, hi, hs]
  rfl

/-- The survivor at the rule is found at one of the words at which the rule stops. -/
theorem hit_cut {k : ℕ} (hk : 0 < k) {w} (hw : P657.ValidWindow k w) {f : P1664.Rule} (hf : P1664.Stops f)
    {C : Filling} {x : FanInput} (hx : x.1.1 = k) (hg : GoodNumbers k w (rootNumbers x))
    (h : x ∈ P1664.fanHit w [] (.front f) C) :
    ∃ v, f v = some v.length ∧ FixedCut (sourceSlot k w (rootNumbers x)) (firstSlot k w (rootNumbers x)) v C x := by
  obtain ⟨D, u⟩ := x
  obtain rfl : D.1 = k := hx
  obtain ⟨J, hJ, E, hE, rfl⟩ := h
  have hr : rootNumbers (D, u) = P657.numbersAt J.interior.key u := by
    simp only [rootNumbers, hJ]; rfl
  rw [hr] at hg ⊢
  obtain ⟨h1, h2⟩ := caller_fixed J u hk hw hg
  simp only [P1664.found, P1664.walk, Option.bind_some, P1664.spotAt, Option.bind_eq_some_iff] at hE
  obtain ⟨l, hl, hE⟩ := hE
  split_ifs at hE
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hE
  obtain ⟨h3, h4⟩ := hf _ _ hl
  have hlen : ((callerSteps (seeded J u) (startCaller J u w)).take l).length = l := by simpa using h3
  refine ⟨(callerSteps (seeded J u) (startCaller J u w)).take l, ?_, ?_⟩
  · rw [hlen]
    exact h4 _ hlen.ge (by rw [List.take_take, min_self])
  · simp only [FixedCut, hJ]
    refine ⟨?_, q, ?_, rfl⟩
    · rw [hlen, ← h1]; rfl
    · rw [hlen, ← h2]; exact hq

/-- Perimeter one: there is no target, hence no step, and the fresh disk itself is not a survivor. -/
theorem hit_one {f : P1664.Rule} (hf : P1664.Stops f) {C : Filling} {x : FanInput} (hx : x.1.1 = 1) :
    x ∉ P1664.fanHit none [] (.front f) C := by
  rintro ⟨J, hJ, E, hE, -⟩
  have hv : P656.CallerValid (x := seeded J x.2) (startCaller J x.2 none) :=
    P656.fresh_valid (x := seeded J x.2) J.interior (P952.interior_injective J) true
  have ht : (startCaller J x.2 none).target (seeded J x.2) = none := by
    by_contra hn
    have h := P656.target_perimeter hv (Option.isSome_iff_ne_none.2 hn)
    change 2 ≤ x.1.1 at h
    omega
  have hs : callerSteps (seeded J x.2) (startCaller J x.2 none) = [] := by simp [callerSteps, callerTrace, ht]
  simp only [P1664.found, P1664.walk, Option.bind_some, P1664.spotAt, Option.bind_eq_some_iff, hs] at hE
  obtain ⟨l, hl, hE⟩ := hE
  have h0 : l = 0 := Nat.le_zero.1 (hf _ _ hl).1
  rw [ite_eq_left ⟨h0, rfl⟩] at hE
  cases hE

/-- **The survivor of the root caller at a stopping rule is critical given its perimeter.** -/
theorem Gap1_of : CriticalFK.P1664.Gap1 := by
  intro k hk w hw f hf
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · obtain rfl : k = 1 := by omega
    obtain rfl : w = none := by
      cases w with
      | none => rfl
      | some p => have := hw p rfl; omega
    refine ⟨fun _ => 0, by simp, fun C _ => ?_⟩
    rw [zero_mul]
    refine le_of_eq (measure_mono_null (t := {x | ¬ x.1.1 = 1}) (fun x hx h => hit_one hf h hx) ?_)
    exact ae_iff.1 (P953.perimeter_ae 1)
  let g : Numbers → ℕ × ℕ := fun z => (sourceSlot k w z, firstSlot k w z)
  have hgm : Measurable g := (sourceSlot_measurable k w).prodMk (firstSlot_measurable k w)
  let B : ℕ × ℕ → Set Numbers := fun p => g ⁻¹' {p}
  have hB (p) : MeasurableSet (B p) := hgm (measurableSet_singleton p)
  have hBd : Pairwise (Function.onFun Disjoint B) := fun p q hpq =>
    Set.disjoint_left.2 fun z (h1 : g z = p) (h2 : g z = q) => hpq (h1.symm.trans h2)
  let Q : ℕ × ℕ → List Step → ℝ≥0∞ := fun p v =>
    if f v = some v.length then peelWordMass (relativeSplit k p.2) v else 0
  refine ⟨fun n => ∑' p : ℕ × ℕ, numbersLaw (B p) *
    ∑' v, if endPer (relativeSplit k p.2) v = n then Q p v else 0, ?_, fun C _ => ?_⟩
  · calc
      _ = ∑' p : ℕ × ℕ, numbersLaw (B p) * ∑' v, Q p v := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun p => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        congr 1
        exact tsum_congr fun v => tsum_ite_eq' _ _
      _ ≤ ∑' p : ℕ × ℕ, numbersLaw (B p) * 1 := by
        gcongr with p
        exact stop_sum f hf _
      _ = numbersLaw (⋃ p, B p) := by simp only [mul_one]; exact (measure_iUnion hBd hB).symm
      _ ≤ 1 := prob_le_one
  · let G : Set (ℕ × ℕ) := {p | p.1 < k ∧ 0 < p.2 ∧ p.2 < k}
    let H : ℕ × ℕ → List Step → Set FanInput := fun p v =>
      if p ∈ G ∧ f v = some v.length then {x | rootNumbers x ∈ B p ∧ FixedCut p.1 p.2 v C x} else ∅
    have hgood : ∀ᵐ x ∂fanLaw k, GoodNumbers k w (rootNumbers x) := by
      have h := P960.good_ae hk2 hw
      rw [← show (fanLaw k).map rootNumbers = numbersLaw from P657.rootNumbers_law hk] at h
      exact ae_of_ae_map P657.rootNumbers_measurable.aemeasurable h
    have hsub : P1664.fanHit w [] (.front f) C ≤ᵐ[fanLaw k] ⋃ p, ⋃ v, H p v := by
      filter_upwards [hgood, P953.perimeter_ae k] with x hx hp h
      obtain ⟨v, h1, h2⟩ := hit_cut hk hw hf hp hx h
      refine mem_iUnion₂.2 ⟨g (rootNumbers x), v, ?_⟩
      have : g (rootNumbers x) ∈ G ∧ f v = some v.length := ⟨hx, h1⟩
      simp only [H, ite_eq_left this]
      exact ⟨rfl, h2⟩
    refine (measure_mono_ae hsub).trans ?_
    refine (measure_iUnion_le _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    refine (measure_iUnion_le _).trans ?_
    rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun v => ?_
    simp only [H]
    split_ifs with h1 h2
    · rw [numbers_cut hk p.1 p.2 (hB p) v C]
      gcongr
      refine (fixed_le h1.1.1 h1.1.2.1 h1.1.2.2 v C).trans ?_
      simp only [Q, ite_eq_left h1.2, h2, le_refl]
    · rw [numbers_cut hk p.1 p.2 (hB p) v C]
      gcongr
      refine (fixed_le h1.1.1 h1.1.2.1 h1.1.2.2 v C).trans ?_
      rw [P480.crit_other fun h => h2 h.symm, mul_zero]
      exact bot_le
    all_goals simp

end CriticalFK.P1713

#print axioms CriticalFK.P1713.Gap1_of
