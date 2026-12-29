import CriticalFK.P203HierarchyCoordinates
import CriticalFK.P203PlanData

/-! Reversal of one sign in a list of walls. The unsigned tree does not see it.
If the law is invariant under the reversal of every single slot, then the signs at finitely
many occupied slots are fair given the unsigned tree. A reversal of the coordinates of a field
lifts to a measure preserving map of the field, and so passes to every readout. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1240
open S10 P38 P203

/-- Reverse the direction of a wall whose cell has the index `i`. -/
def flipWall (i : ℕ) (W : S10.Wall) : S10.Wall :=
  ⟨W.loop, if W.leftPoint = pole then pt (rationalPoint i) else pole, W.level⟩

theorem measurable_flipWall (i : ℕ) : Measurable (flipWall i) := by
  apply measurable_comap_iff.mpr
  exact P206.measurable_wallCode.fst.prodMk
    ((Measurable.ite (P206.measurable_wallCode.snd.fst (measurableSet_singleton pole))
      measurable_const measurable_const).prodMk P206.measurable_wallCode.snd.snd)

/-- Reverse the wall in the slot of the address `s` only. -/
def flipSlot (s : List ℕ) (S : WallSystem) : WallSystem := fun n =>
  if n = Encodable.encode s then (S n).map (flipWall s.headI) else S n

theorem measurable_flipSlot (s : List ℕ) : Measurable (flipSlot s) := by
  apply measurable_pi_iff.2
  intro n
  by_cases hn : n = Encodable.encode s
  · have hm := Lib.N34_2.measurable_option_elim
      (measurable_someWall.comp (measurable_flipWall s.headI)) (none : Option S10.Wall)
    convert hm.comp (show Measurable (fun S : WallSystem => S n) from
      measurable_pi_apply n) using 1
    funext S
    simp only [flipSlot, ite_eq_left hn, Function.comp_apply]
    cases S n <;> rfl
  · simpa only [flipSlot, ite_eq_right hn] using
      (measurable_pi_apply n : Measurable (fun S : WallSystem => S n))

theorem unsignedTree_flipSlot (s : List ℕ) (S : WallSystem) :
    unsignedTree (flipSlot s S) = unsignedTree S := by
  funext n
  simp only [unsignedTree, flipSlot]
  split_ifs with hn
  · cases S n <;> rfl
  · rfl

theorem slotSign_flipSlot_ne {s : List ℕ} {n : ℕ} (h : n ≠ Encodable.encode s)
    (S : WallSystem) : slotSign (flipSlot s S) n = slotSign S n := by
  have he : flipSlot s S n = S n := ite_eq_right h
  unfold slotSign selectedWall
  exact decide_eq_decide.2 (by rw [he])

theorem slotSign_flipSlot {s : List ℕ} {S : WallSystem}
    (h : (S (Encodable.encode s)).isSome) :
    slotSign (flipSlot s S) (Encodable.encode s) = !slotSign S (Encodable.encode s) := by
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
  simp only [slotSign, selectedWall, flipSlot, ite_true, hW, Option.map_some,
    Option.getD_some, flipWall]
  by_cases hp : W.leftPoint = pole
  · have hq : pt (rationalPoint s.headI) ≠ pole := OnePoint.coe_ne_infty _
    simp only [hp, ite_true, hq, decide_true, decide_false, Bool.not_true]
  · simp only [hp, ite_false, decide_true, decide_false, Bool.not_false]

theorem unsignedTree_eraseLevels (S : WallSystem) :
    unsignedTree (eraseLevels S) = unsignedTree S := by
  funext n
  simp only [unsignedTree, eraseLevels]
  cases S n <;> rfl

theorem isSome_eraseLevels (S : WallSystem) (n : ℕ) :
    (eraseLevels S n).isSome = (S n).isSome := by
  simp only [eraseLevels, Option.isSome_map]

theorem slotSign_eraseLevels {S : WallSystem} {n : ℕ} (h : (S n).isSome) :
    slotSign (eraseLevels S) n = slotSign S n := by
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
  simp only [slotSign, selectedWall, eraseLevels, hW, Option.map_some, Option.getD_some,
    eraseWallLevel]

/-- A function of signs which does not change when one sign is reversed is constant. -/
theorem const_of_update {n : ℕ} {F : (Fin n → Bool) → ℝ≥0∞}
    (h : ∀ ε k, F (Function.update ε k (!ε k)) = F ε) (ε δ : Fin n → Bool) : F ε = F δ := by
  have h' : ∀ (ε : Fin n → Bool) k b, F (Function.update ε k b) = F ε := by
    intro ε k b
    by_cases hb : b = ε k
    · rw [hb, Function.update_eq_self]
    · have : b = !ε k := by cases b <;> cases hk : ε k <;> simp_all
      rw [this, h]
  have hs : ∀ s : Finset (Fin n), F (s.piecewise ε δ) = F δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert a s _ ih => rw [Finset.piecewise_insert, h', ih]
  simpa using hs Finset.univ

theorem measurable_unsignedTree : Measurable unsignedTree := by
  apply measurable_pi_iff.2
  intro n
  have hl : Measurable (fun W : S10.Wall => W.loop) := P206.measurable_wallCode.fst
  have hs : Measurable (some : ST3.Loop → Option ST3.Loop) := by
    refine measurable_generateFrom fun A hA => ?_
    rcases hA with rfl | ⟨B, hB, rfl⟩
    · convert MeasurableSet.empty
      ext W
      simp
    · rwa [(Option.some_injective _).preimage_image]
  have hm := Lib.N34_2.measurable_option_elim (hs.comp hl) (none : Option ST3.Loop)
  convert hm.comp (show Measurable (fun S : WallSystem => S n) from
    measurable_pi_apply n) using 1
  funext S
  simp only [unsignedTree, Function.comp_apply]
  cases S n <;> rfl

theorem measurable_slotSign (n : ℕ) : Measurable (fun S : WallSystem => slotSign S n) := by
  have hm := Lib.N34_2.measurable_option_elim (measurable_id (α := S10.Wall)) defaultWall
  have hw : Measurable (fun S : WallSystem => selectedWall S n) := by
    convert hm.comp (show Measurable (fun S : WallSystem => S n) from
      measurable_pi_apply n) using 1
    funext S
    simp only [selectedWall, Function.comp_apply]
    cases S n <;> rfl
  exact P201.meas_dec ((P206.measurable_wallCode.snd.fst.comp hw) (measurableSet_singleton pole))

/-- Invariance under the reversal of each single slot gives fair signs. -/
theorem fair_of_flip {Λ : Measure WallSystem}
    {n : ℕ} (s : Fin n → List ℕ) (hs : Function.Injective s)
    (hinv : ∀ k, Λ.map (flipSlot (s k)) = Λ)
    {B : Set UnsignedTree} (hB : MeasurableSet B)
    (hact : ∀ᵐ S ∂Λ, unsignedTree S ∈ B → ∀ k, (S (Encodable.encode (s k))).isSome)
    (ε : Fin n → Bool) :
    Λ {S | unsignedTree S ∈ B ∧ ∀ k, slotSign S (Encodable.encode (s k)) = ε k} =
      (1 / 2 : ℝ≥0∞) ^ n * Λ {S | unsignedTree S ∈ B} := by
  let E : (Fin n → Bool) → Set WallSystem := fun ε =>
    {S | unsignedTree S ∈ B ∧ ∀ k, slotSign S (Encodable.encode (s k)) = ε k}
  have hE : ∀ ε, MeasurableSet (E ε) := fun ε =>
    (measurable_unsignedTree hB).inter (by
      have he : {S : WallSystem | ∀ k, slotSign S (Encodable.encode (s k)) = ε k} =
          ⋂ k, {S | slotSign S (Encodable.encode (s k)) = ε k} := by ext S; simp
      change MeasurableSet {S : WallSystem | ∀ k, slotSign S (Encodable.encode (s k)) = ε k}
      rw [he]
      exact MeasurableSet.iInter fun k =>
        measurable_slotSign _ (measurableSet_singleton (ε k)))
  have hc : ∀ ε k, Λ (E (Function.update ε k (!ε k))) = Λ (E ε) := by
    intro ε k
    conv_lhs => rw [← hinv k, Measure.map_apply (measurable_flipSlot _) (hE _)]
    apply measure_congr
    filter_upwards [hact] with S hS
    apply propext
    change (unsignedTree (flipSlot (s k) S) ∈ B ∧ _) ↔ (unsignedTree S ∈ B ∧ _)
    rw [unsignedTree_flipSlot]
    refine and_congr_right fun hb => forall_congr' fun j => ?_
    by_cases hj : j = k
    · subst j
      rw [slotSign_flipSlot (hS hb k), Function.update_self]
      exact Bool.not_inj_iff
    · rw [slotSign_flipSlot_ne (fun h => hj (hs (Encodable.encode_injective h))),
        Function.update_of_ne hj]
  have hsum : Λ {S | unsignedTree S ∈ B} = ∑ δ, Λ (E δ) := by
    rw [← measure_biUnion_finset _ (fun δ _ => hE δ)]
    · congr 1
      ext S
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
      exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro δ _ η _ hne
      exact Set.disjoint_left.2 fun S h1 h2 =>
        hne (funext fun k => (h1.2 k).symm.trans (h2.2 k))
  rw [hsum, Finset.sum_congr rfl fun δ _ => const_of_update (F := fun ε => Λ (E ε)) hc δ ε,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [← mul_pow, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

/-- A transformation of coordinates which determine the sample and whose law it preserves
passes to every readout which follows it. -/
theorem map_invariant_of_coordinates {Ω H Z : Type} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableEq H] [MeasurableSpace Z]
    {μ : Measure Ω} {A : Ω → H} (hA : Measurable A)
    {R : H → Ω} (hR : Measurable R) (hRA : ∀ᵐ h ∂μ, R (A h) = h)
    {Φ : H → H} (hΦ : Measurable Φ) (hinv : (μ.map A).map Φ = μ.map A)
    {D : Ω → Z} (hD : Measurable D) {φ : Z → Z} (hφ : Measurable φ)
    {E : Set Ω} (hE : ∀ᵐ h ∂μ, h ∈ E)
    (hdet : ∀ h ∈ E, ∀ k, A k = Φ (A h) → D k = φ (D h)) :
    (μ.map D).map φ = μ.map D := by
  have hΘ : Measurable (fun h => R (Φ (A h))) := hR.comp (hΦ.comp hA)
  have h1 : μ.map (fun h => R (Φ (A h))) = μ := by
    have h2 : μ.map (fun h => R (Φ (A h))) = ((μ.map A).map Φ).map R := by
      rw [Measure.map_map hR hΦ, Measure.map_map (hR.comp hΦ) hA]
      rfl
    rw [h2, hinv, Measure.map_map hR hA]
    exact (Measure.map_congr hRA).trans Measure.map_id
  have h3 : ∀ᵐ x ∂μ.map A, A (R x) = x := by
    apply (ae_map_iff hA.aemeasurable (measurableSet_eq_fun (hA.comp hR) measurable_id)).2
    exact hRA.mono fun h hh => congrArg A hh
  rw [← hinv, Measure.map_map hΦ hA] at h3
  have h4 := ae_of_ae_map (hΦ.comp hA).aemeasurable h3
  rw [Measure.map_map hφ hD]
  conv_rhs => rw [← h1, Measure.map_map hD hΘ]
  apply Measure.map_congr
  filter_upwards [h4, hE] with h hh he
  exact (hdet h he _ hh).symm

end CriticalFK.P1240
