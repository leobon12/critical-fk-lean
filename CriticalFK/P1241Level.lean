import CriticalFK.P1241Geom

/-! P1241: the wall of a node is a function of its loop and its own sign; the signs of the
ancestors change the level by multiples of four only. Slots of the unsigned tree. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P38 P201 P203 P1084 P1165 P1166

/-- The wall of a node `i :: t`, with `k = t.length`, from the loop and the sign. -/
def wallOf (m : ℤ) (i k : ℕ) (L : ST3.Loop) (b : Bool) : S10.Wall :=
  ⟨L, if b then pole else pt (rationalPoint i), (m + 2 * (k : ℤ) + if b then 1 else -1) % 4⟩

theorem measurable_wallOf' (m : ℤ) (i k : ℕ) (b : Bool) :
    Measurable fun L => wallOf m i k L b :=
  measurable_comap_iff.2 (measurable_id.prodMk (measurable_const : Measurable fun _ : ST3.Loop =>
    ((if b then pole else pt (rationalPoint i) : Sph), (m + 2 * (k : ℤ) + if b then 1 else -1) % 4)))

variable {U : Window} {m : ℤ} {h : Fld U}

theorem height_lattice (hg : Good U (integerHeight m) h) {t : List ℕ}
    (ha : ActiveNode U (integerHeight m) h t) :
    ∃ k : ℤ, (nodeState U (integerHeight m) h t).2 = integerHeight (m + 2 * k) ∧
      (k - (t.length : ℤ)) % 2 = 0 := by
  induction t with
  | nil => exact ⟨0, by simp [nodeState], by simp⟩
  | cons i t ih =>
    obtain ⟨k, hk, h2⟩ := ih ha.1
    have hs := height_step hg ha
    cases hp : pos U (integerHeight m) h (i :: t)
    · refine ⟨k - 1, ?_, ?_⟩
      · rw [hs, hp, hk]
        simp only [integerHeight, sg, Bool.false_eq_true, ite_false]
        push_cast
        ring
      · push_cast [List.length_cons]; omega
    · refine ⟨k + 1, ?_, ?_⟩
      · rw [hs, hp, hk]
        simp only [integerHeight, sg, ite_true]
        push_cast
        ring
      · push_cast [List.length_cons]; omega

theorem nodeWall_eq (hg : Good U (integerHeight m) h) {i : ℕ} {t : List ℕ}
    (ha : ActiveNode U (integerHeight m) h (i :: t)) :
    nodeWall U (integerHeight m) h (i :: t) =
      wallOf m i t.length (nodeWall U (integerHeight m) h (i :: t)).loop
        (pos U (integerHeight m) h (i :: t)) := by
  obtain ⟨k, hk, h2⟩ := height_lattice hg ha.1
  have hs := height_step hg ha
  have hp := step_pos (U := U) (c := integerHeight m) (h := h) i t
  have hl : (nodeWall U (integerHeight m) h (i :: t)).leftPoint =
      if pos U (integerHeight m) h (i :: t) then pole else pt (rationalPoint i) :=
    (if_congr hp rfl rfl).symm
  have hv : (nodeWall U (integerHeight m) h (i :: t)).level =
      (m + 2 * (t.length : ℤ) + if pos U (integerHeight m) h (i :: t) then 1 else -1) % 4 := by
    change midpointResidue (nodeState U (integerHeight m) h t).2
      (nodeState U (integerHeight m) h (i :: t)).2 = _
    rw [hs, hk]
    cases hq : pos U (integerHeight m) h (i :: t)
    · have he : integerHeight (m + 2 * k) + 2 * heightGap * sg false =
          integerHeight (m + 2 * k) + (2 * ((-1 : ℤ) : ℝ)) * heightGap := by
        simp only [sg, Bool.false_eq_true, ite_false]; push_cast; ring
      rw [he, midpointResidue_step]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have he : integerHeight (m + 2 * k) + 2 * heightGap * sg true =
          integerHeight (m + 2 * k) + (2 * ((1 : ℤ) : ℝ)) * heightGap := by
        simp only [sg, ite_true]; push_cast; ring
      rw [he, midpointResidue_step]
      simp only [ite_true]
      omega
  unfold wallOf
  rw [← hl, ← hv]

variable {c : ℝ}

/-- An occupied slot of the tree is an active node. -/
theorem slot_iff (s : List ℕ) :
    (unsignedTree (signedDiskSystem U c h) (Encodable.encode s)).isSome ↔
      s ≠ [] ∧ ActiveNode U c h s := by
  rw [unsignedTree, signedDiskSystem_encode, signedNode]
  split_ifs with hs <;> simp [hs]

theorem slot_loop {s : List ℕ} (hs : s ≠ [] ∧ ActiveNode U c h s) :
    slotLoop (unsignedTree (signedDiskSystem U c h)) (Encodable.encode s) =
      (nodeWall U c h s).loop := by
  rw [slotLoop, unsignedTree, signedDiskSystem_encode, signedNode, ite_eq_left hs]
  rfl

theorem slot_sign {s : List ℕ} (hs : s ≠ [] ∧ ActiveNode U c h s) :
    slotSign (signedDiskSystem U c h) (Encodable.encode s) = pos U c h s := by
  rw [slotSign, selectedWall, signedDiskSystem_encode, signedNode, ite_eq_left hs]
  rfl

/-- The hypothesis on the signs, for the field law. -/
theorem fair_field (hF : S43.U6_1a) (hD : DiskSignFactorization) (hU : S43.BoundedDisk U) (c : ℝ) :
    Fair (gffLaw U (fun _ => c)) (fun h => unsignedTree (signedDiskSystem U c h))
      (fun h n => slotSign (signedDiskSystem U c h) n) := by
  have hm : Measurable fun h : Fld U => signedDiskSystem U c h :=
    (measurable_signedDiskSystem hF.1 hU.2).comp (measurable_const.prodMk measurable_id)
  refine ⟨measurable_unsignedTree.comp hm, measurable_pi_iff.2 fun n => ?_, fun n i hi B hB ho ε =>
    hD U hU c n i hi B hB (fun h hh k => by simpa [unsignedTree] using ho h hh k) ε⟩
  have h1 : MeasurableSet {S : WallSystem | (selectedWall S n).leftPoint = pole} :=
    (P206.measurable_wallCode.snd.fst.comp (measurable_selectedWall n)) (measurableSet_singleton _)
  have h2 : Measurable fun S : WallSystem => slotSign S n := measurable_to_bool (by
    convert h1 using 1
    ext S; simp [slotSign])
  exact h2.comp hm

/-- The product over all loops of the disk, by addresses. -/
theorem loopChar_nodes (χ : PlaneTest) {p : Bool}
    (hv : ValidSystem p (signedDiskSystem U c h)) {L : ST3.Loop} (hL : 0 < L.diameter) :
    HasProd (fun s : List ℕ => if s ≠ [] ∧ ActiveNode U c h s then
        loopCos χ L (nodeWall U c h s).loop else 1)
      (loopChar χ (unmarked (signedDiskSystem U c h)) L) := by
  let S := signedDiskSystem U c h
  obtain ⟨f, hf⟩ := enumerates_sequence (valid_enumerates_unmarked hv)
  have hc : sequenceCollection f = unmarked S :=
    (unmarked_eq_of_enumerates (sequenceCollection_enumerates f hf)).symm
  let g : ℕ → ℝ := fun n => atPoint 1 (loopCos χ L) (f n)
  have hg (n : ℕ) : g n = if (S n).isSome then loopCos χ L (selectedWall S n).loop else 1 := by
    have hn : f n = P12.Pointed.of P12.loopWeight (selectedWall S n).loop := congrFun hf n
    dsimp only [g]
    rw [hn]
    cases hs : S n with
    | none =>
      have h0 : ¬ 0 < P12.loopWeight.w (selectedWall S n).loop := by
        change ¬ 0 < (selectedWall S n).loop.diameter
        rw [selectedWall, hs, Option.getD_none, defaultWall_diameter]
        exact lt_irrefl _
      simp only [P12.Pointed.of, dite_eq_right h0, Option.isSome_none, Bool.false_eq_true, ite_false,
        atPoint]
    | some W =>
      have hw : selectedWall S n = W := by rw [selectedWall, hs, Option.getD_some]
      have h0 : 0 < P12.loopWeight.w (selectedWall S n).loop := by
        rw [hw]
        exact P38.simple_loop_positive_diameter (hv.1 W ⟨n, hs⟩).1.1
      simp only [P12.Pointed.of, dite_eq_left h0, Option.isSome_some, ite_true, atPoint]
  have h1 : HasProd g (loopChar χ (unmarked S) L) := by
    rw [loopChar, ite_eq_left hL, ← hc, occurrence_tprod]
    exact (multipliable_slots χ hL f).hasProd
  have h2 : ∀ n ∉ range (Encodable.encode : List ℕ → ℕ), g n = 1 := by
    intro n hn
    rw [hg, ite_eq_right]
    intro h0
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h0
    obtain ⟨s, hs, -⟩ := (signedDiskSystem_slot _ _ _ _ _).1 hW
    exact hn ⟨s, hs⟩
  refine ((Encodable.encode_injective.hasProd_iff h2).2 h1).congr_fun ?_
  intro s
  rw [Function.comp_apply, hg]
  have h3 : S (Encodable.encode s) = signedNode U c h s := signedDiskSystem_encode U c h s
  rw [selectedWall, h3, signedNode]
  split_ifs with hs <;> simp_all

end CriticalFK.P1241
