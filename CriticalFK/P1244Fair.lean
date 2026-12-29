import CriticalFK.P1244Disk

/-! P1244: in a finite disk with both phases the four labels of a counted loop have
equal weight against every function of the unsigned loops. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1244
open S10 P38 P203 P1084 P1166

theorem measurable_loopOnly : Measurable fun L : ST3.Loop => (⟨L, pole, 0⟩ : S10.Wall) :=
  measurable_comap_iff.2 (measurable_id.prodMk
    (measurable_const : Measurable fun _ : ST3.Loop => (pole, (0 : ℤ))))

theorem measurable_optionMap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) (hs : Measurable (some : Y → Option Y)) :
    Measurable (Option.map f) := by
  have h := Lib.N34_2.measurable_option_elim (hs.comp hf) (none : Option Y)
  convert h using 1
  funext o
  cases o <;> rfl

theorem measurable_someLoop : Measurable (some : ST3.Loop → Option ST3.Loop) := by
  refine measurable_generateFrom fun A hA => ?_
  rcases hA with rfl | ⟨B, hB, rfl⟩
  · have he : (some : ST3.Loop → Option ST3.Loop) ⁻¹' {none} = ∅ := by
      ext W
      simp
    rw [he]
    exact MeasurableSet.empty
  · rwa [(Option.some_injective ST3.Loop).preimage_image]

theorem measurable_unsignedTree : Measurable unsignedTree :=
  measurable_pi_iff.2 fun n => (measurable_optionMap P206.measurable_wallCode.fst
    measurable_someLoop).comp (measurable_pi_apply n)

/-- A wall system with a given unsigned tree. -/
def liftTree (t : UnsignedTree) : WallSystem := fun n => (t n).map fun L => ⟨L, pole, 0⟩

theorem measurable_liftTree : Measurable liftTree :=
  measurable_pi_iff.2 fun n => (measurable_optionMap measurable_loopOnly
    measurable_someWall).comp (measurable_pi_apply n)

theorem isSome_liftTree (S : WallSystem) (n : ℕ) :
    (liftTree (unsignedTree S) n).isSome = (S n).isSome := by
  unfold liftTree unsignedTree
  cases S n <;> rfl

theorem loop_liftTree (S : WallSystem) (n : ℕ) :
    (selectedWall (liftTree (unsignedTree S)) n).loop = (selectedWall S n).loop := by
  unfold liftTree unsignedTree selectedWall
  dsimp only
  cases S n <;> rfl

theorem unmarked_liftTree (S : WallSystem) : unmarked (liftTree (unsignedTree S)) = unmarked S := by
  have h : Enumerates (liftTree (unsignedTree S)) = Enumerates S := by
    funext Γ
    refine propext (forall_congr' fun L => ?_)
    have he : {n | ∃ W, liftTree (unsignedTree S) n = some W ∧ W.loop = L.val} =
        {n | ∃ W, S n = some W ∧ W.loop = L.val} := by
      ext n
      unfold liftTree unsignedTree
      simp only [mem_ofPred_eq]
      cases S n <;> simp
    rw [he]
  unfold unmarked
  rw [h]

/-- Events of the unsigned tree on which slot `n` is occupied. -/
def slotEvent (n : ℕ) (E : Set (ST3.LoopCollection × ST3.Loop)) : Set UnsignedTree :=
  {t | (liftTree t n).isSome ∧ (unmarked (liftTree t), (selectedWall (liftTree t) n).loop) ∈ E}

theorem measurableSet_slotEvent (n : ℕ) {E : Set (ST3.LoopCollection × ST3.Loop)}
    (hE : MeasurableSet E) : MeasurableSet (slotEvent n E) := by
  have h1 : MeasurableSet {t : UnsignedTree | (liftTree t n).isSome} :=
    (measurableSet_wallSlot n).preimage measurable_liftTree
  have h2 : Measurable fun t : UnsignedTree =>
      (unmarked (liftTree t), (selectedWall (liftTree t) n).loop) :=
    (measurable_unmarked.comp measurable_liftTree).prodMk
      (P206.measurable_wallCode.fst.comp ((measurable_selectedWall n).comp measurable_liftTree))
  exact h1.inter (h2 hE)

theorem mem_slotEvent (n : ℕ) (E : Set (ST3.LoopCollection × ST3.Loop)) (S : WallSystem) :
    unsignedTree S ∈ slotEvent n E ↔
      (S n).isSome ∧ (unmarked S, (selectedWall S n).loop) ∈ E := by
  change (liftTree (unsignedTree S) n).isSome ∧ (unmarked (liftTree (unsignedTree S)),
    (selectedWall (liftTree (unsignedTree S)) n).loop) ∈ E ↔ _
  rw [isSome_liftTree, unmarked_liftTree, loop_liftTree]

/-- Tree event together with the two labels in one slot. -/
def labelEvent (n : ℕ) (A : Set UnsignedTree) (e k : Bool) : Set WallSystem :=
  {S | unsignedTree S ∈ A ∧ signBit (selectedWall S n) = e ∧ levelBit (selectedWall S n) = k}

theorem measurableSet_labelEvent (n : ℕ) {A : Set UnsignedTree} (hA : MeasurableSet A)
    (e k : Bool) : MeasurableSet (labelEvent n A e k) :=
  (measurable_unsignedTree hA).inter
    (((measurable_signBit.comp (measurable_selectedWall n)) (measurableSet_singleton e)).inter
      ((measurable_levelBit.comp (measurable_selectedWall n)) (measurableSet_singleton k)))

section Phase
variable {U : Window} (c : ℝ)

theorem measurable_system (hF : S43.U6_1a) (hU : S43.BoundedDisk U) :
    Measurable (signedDiskSystem U c) :=
  measurable_snd.comp (measurable_signedDiskSample hF hU.2 c)

/-- The sign is fair, whatever the unsigned tree is. -/
theorem sign_fair (hd : DiskSignFactorization) (hU : S43.BoundedDisk U) (n : ℕ)
    {A : Set UnsignedTree} (hA : MeasurableSet A)
    (hs : ∀ S, unsignedTree S ∈ A → (S n).isSome) (e : Bool) :
    gffLaw U (fun _ => c) {h | unsignedTree (signedDiskSystem U c h) ∈ A ∧
        signBit (selectedWall (signedDiskSystem U c h) n) = e} =
      (1 / 2 : ℝ≥0∞) * gffLaw U (fun _ => c) {h | unsignedTree (signedDiskSystem U c h) ∈ A} := by
  have h := hd U hU c 1 (fun _ => n) (fun a b _ => Subsingleton.elim a b) A hA
    (fun h hh _ => hs _ hh) fun _ => e
  rw [pow_one] at h
  rw [← h]
  congr 1
  ext x
  exact and_congr_right fun _ => ⟨fun h _ => h, fun h => h 0⟩

/-- A shift by half a period keeps tree and sign and exchanges the two levels. -/
theorem shift_event (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (n : ℕ)
    {A : Set UnsignedTree} (hA : MeasurableSet A)
    (hs : ∀ S, unsignedTree S ∈ A → (S n).isSome) (e k : Bool)
    (hv : ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ W, Occurs (signedDiskSystem U c h) W →
      0 ≤ W.level ∧ W.level < 4) :
    gffLaw U (fun _ => c + integerHeight 2)
        {h | signedDiskSystem U (c + integerHeight 2) h ∈ labelEvent n A e k} =
      gffLaw U (fun _ => c) {h | signedDiskSystem U c h ∈ labelEvent n A e !k} := by
  have hm := measurable_system (c + integerHeight 2) hF hU (measurableSet_labelEvent n hA e k)
  rw [← gff_map_fieldHeightEquiv (LQGMetric.zbAdmissible_of_isBounded hU.2) c (integerHeight 2)]
  refine (Measure.map_apply (fieldHeightEquiv U (integerHeight 2)).measurable hm).trans ?_
  refine measure_congr ?_
  filter_upwards [s43_ae_node_heightCompatible hF hU c (integerHeight 2), hv] with h hh hvh
  have hb := signedDiskSystem_half hh
  generalize signedDiskSystem U (c + integerHeight 2)
    (fieldHeightEquiv U (integerHeight 2) h) = T at hb
  apply propext
  change signedDiskSystem U (c + integerHeight 2) (fieldHeightEquiv U (integerHeight 2) h) ∈
    labelEvent n A e k ↔ signedDiskSystem U c h ∈ labelEvent n A e !k
  have hb := signedDiskSystem_half hh
  revert hb hvh
  generalize signedDiskSystem U (c + integerHeight 2)
    (fieldHeightEquiv U (integerHeight 2) h) = T
  generalize signedDiskSystem U c h = S
  intro hvh hb
  have ht : unsignedTree T = unsignedTree S := by
    funext j
    unfold unsignedTree
    rw [hb j]
    cases S j <;> rfl
  unfold labelEvent
  simp only [mem_ofPred_eq, ht]
  refine and_congr_right fun hSA => ?_
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 (hs S hSA)
  have h1 : selectedWall S n = W := by rw [selectedWall, hW, Option.getD_some]
  have h2 : selectedWall T n = bump W := by
    rw [selectedWall, hb n, hW, Option.map_some, Option.getD_some]
  obtain ⟨h3, h4⟩ := hvh W ⟨n, hW⟩
  rw [h1, h2, levelBit_bump h3 h4]
  refine and_congr Iff.rfl ?_
  cases levelBit W <;> cases k <;> simp

end Phase

/-- The mixture over both phases on events of the wall system. -/
theorem mixed_apply (hF : S43.U6_1a) (p : Bool) (R : ℕ) {E : Set WallSystem}
    (hE : MeasurableSet E) : mixedDiskSamples p R {x | x.2 ∈ E} =
      (1 / 2 : ℝ≥0∞) * gffLaw (fieldBall R) (fun _ => diskBoundary p false)
        {h | signedDiskSystem (fieldBall R) (diskBoundary p false) h ∈ E} +
      (1 / 2 : ℝ≥0∞) * gffLaw (fieldBall R) (fun _ => diskBoundary p true)
        {h | signedDiskSystem (fieldBall R) (diskBoundary p true) h ∈ E} := by
  have hm (c : ℝ) := measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 c
  have hE' : MeasurableSet {x : Fld (fieldBall R) × WallSystem | x.2 ∈ E} := measurable_snd hE
  simp only [mixedDiskSamples, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (hm _) hE']
  rfl

/-- **The four labels in one slot are uniform given the unsigned tree.** -/
theorem slot_uniform (hF : S43.U6_1a) (hd : DiskSignFactorization) (p : Bool) (R n : ℕ)
    {A : Set UnsignedTree} (hA : MeasurableSet A)
    (hs : ∀ S, unsignedTree S ∈ A → (S n).isSome) (e k : Bool) :
    mixedDiskSamples p R {x | x.2 ∈ labelEvent n A e k} =
      (1 / 4 : ℝ≥0∞) * mixedDiskSamples p R {x | unsignedTree x.2 ∈ A} := by
  have hU := fieldBall_boundedDisk R
  let μ (b : Bool) := gffLaw (fieldBall R) (fun _ => diskBoundary p b)
  let S (b : Bool) := signedDiskSystem (fieldBall R) (diskBoundary p b)
  let a (b k : Bool) := μ b {h | S b h ∈ labelEvent n A e k}
  let t (b : Bool) := μ b {h | unsignedTree (S b h) ∈ A}
  have hsum (b : Bool) : a b k + a b (!k) = (1 / 2 : ℝ≥0∞) * t b := by
    rw [← sign_fair (diskBoundary p b) hd hU n hA hs e]
    have hm := measurable_system (diskBoundary p b) hF hU (measurableSet_labelEvent n hA e !k)
    refine (measure_union (disjoint_left.2 fun x hx hy => ?_) hm).symm.trans ?_
    · have h1 : levelBit (selectedWall (S b x) n) = k := hx.2.2
      have h2 : levelBit (selectedWall (S b x) n) = !k := hy.2.2
      rw [h1] at h2
      cases k <;> cases h2
    · refine congrArg (μ b) (ext fun x => ⟨?_, fun hx => ?_⟩)
      · rintro (hx | hx)
        · exact ⟨hx.1, hx.2.1⟩
        · exact ⟨hx.1, hx.2.1⟩
      · by_cases h : levelBit (selectedWall (S b x) n) = k
        · exact Or.inl ⟨hx.1, hx.2, h⟩
        · refine Or.inr ⟨hx.1, hx.2, ?_⟩
          change levelBit (selectedWall (S b x) n) = !k
          revert h
          cases levelBit (selectedWall (S b x) n) <;> cases k <;> simp
  have hlev : ∀ᵐ h ∂gffLaw (fieldBall R) (fun _ => diskBoundary p false),
      ∀ W, Occurs (signedDiskSystem (fieldBall R) (diskBoundary p false) h) W →
        0 ≤ W.level ∧ W.level < 4 :=
    (ae_signedDiskSystem_valid_phase hF hU p false).mono fun _ hx W hW => (hx.1 W hW).2.2
  have hshift (j : Bool) : a true j = a false (!j) := by
    have h := shift_event (diskBoundary p false) hF hU n hA hs e j hlev
    rw [← diskBoundary_true] at h
    exact h
  have htree : t true = t false := by
    have h1 := hsum true
    rw [hshift, hshift, Bool.not_not, add_comm, hsum false] at h1
    have h2 := congrArg (fun x : ℝ≥0∞ => 2 * x) h1
    simp only [← mul_assoc] at h2
    rw [show (2 : ℝ≥0∞) * (1 / 2) = 1 from ENNReal.mul_div_cancel (by norm_num) (by norm_num),
      one_mul, one_mul] at h2
    exact h2.symm
  refine (mixed_apply hF p R (measurableSet_labelEvent n hA e k)).trans (Eq.trans ?_
    (congrArg (fun x : ℝ≥0∞ => (1 / 4 : ℝ≥0∞) * x)
      (mixed_apply hF p R (E := {S | unsignedTree S ∈ A}) (measurable_unsignedTree hA))).symm)
  change (1 / 2 : ℝ≥0∞) * a false k + (1 / 2 : ℝ≥0∞) * a true k =
    (1 / 4 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * t false + (1 / 2 : ℝ≥0∞) * t true)
  rw [hshift, htree, ← mul_add, hsum false, ← add_mul, ENNReal.add_halves, one_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

/-- Every counted wall of the disk systems is one of the labelled walls of its loop. -/
theorem disk_labelled (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    ∀ᵐ x ∂mixedDiskSamples p R, ∀ W, Occurs x.2 W →
      W = labelled p (signBit W) (levelBit W) W.loop := by
  filter_upwards [mixedDiskSamples_valid hF p R, mixed_anchored hF p R] with x hv ha W hW
  have h := hv.1 W hW
  exact eq_labelled (ha W hW) h.2.1 h.2.2.1 h.2.2.2

def labelSet (p e k : Bool) : Set S10.Wall := {W | W = labelled p e k W.loop}

theorem measurableSet_labelSet (p e k : Bool) : MeasurableSet (labelSet p e k) := by
  let := P206.wall_standardBorel
  exact measurableSet_eq_fun measurable_id
    ((measurable_labelled p e k).comp P206.measurable_wallCode.fst)

/-- **Uniform labels in the finite disks**, as an identity of measures. -/
theorem disk_uniform (hF : S43.U6_1a) (hd : DiskSignFactorization) (p : Bool) (R : ℕ)
    (e k : Bool) : ((diskCampbell p R).restrict {x | x.2 ∈ labelSet p e k}).map
        (fun x => (unmarked x.1.2, x.2.loop)) =
      (1 / 4 : ℝ≥0∞) • (diskCampbell p R).map (fun x => (unmarked x.1.2, x.2.loop)) := by
  refine Measure.ext fun E hE => ?_
  have hU : Measurable fun x : (Fld (fieldBall R) × WallSystem) × S10.Wall =>
    (unmarked x.1.2, x.2.loop) := measurable_unsign
  have hT : MeasurableSet {x : (Fld (fieldBall R) × WallSystem) × S10.Wall |
    x.2 ∈ labelSet p e k} := measurable_snd (measurableSet_labelSet p e k)
  rw [Measure.map_apply hU hE, Measure.restrict_apply (hU hE), Measure.smul_apply,
    Measure.map_apply hU hE, smul_eq_mul, diskCampbell, Measure.sum_apply _ ((hU hE).inter hT),
    Measure.sum_apply _ (hU hE), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hA := measurableSet_slotEvent n hE
  have hs (S : WallSystem) (h : unsignedTree S ∈ slotEvent n E) : (S n).isSome :=
    ((mem_slotEvent n E S).1 h).1
  rw [Measure.map_apply (measurable_slotGraph n) ((hU hE).inter hT),
    Measure.map_apply (measurable_slotGraph n) (hU hE),
    Measure.restrict_apply (measurable_slotGraph n ((hU hE).inter hT)),
    Measure.restrict_apply (measurable_slotGraph n (hU hE))]
  have h2 : ((fun x : Fld (fieldBall R) × WallSystem => (x, selectedWall x.2 n)) ⁻¹'
      ((fun x => (unmarked x.1.2, x.2.loop)) ⁻¹' E)) ∩ {x | (x.2 n).isSome} =
      {x | unsignedTree x.2 ∈ slotEvent n E} := by
    ext x
    exact and_comm.trans (mem_slotEvent n E x.2).symm
  rw [h2, ← slot_uniform hF hd p R n hA hs e k]
  refine measure_congr ?_
  filter_upwards [disk_labelled hF p R] with x hx
  apply propext
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    have h6 : selectedWall x.2 n = labelled p e k (selectedWall x.2 n).loop := h4
    refine ⟨(mem_slotEvent n E x.2).2 ⟨h5, h3⟩, ?_, ?_⟩
    · rw [h6]; exact signBit_labelled _ _ _ _
    · rw [h6]; exact levelBit_labelled _ _ _ _
  · rintro ⟨h3, h4, h5⟩
    obtain ⟨h6, h7⟩ := (mem_slotEvent n E x.2).1 h3
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h6
    have h8 : selectedWall x.2 n = W := by rw [selectedWall, hW, Option.getD_some]
    refine ⟨⟨h7, ?_⟩, h6⟩
    change selectedWall x.2 n = labelled p e k (selectedWall x.2 n).loop
    rw [h8] at h4 h5 ⊢
    have h9 := hx W ⟨n, hW⟩
    rwa [h4, h5] at h9

theorem disk_ae_labelled (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    ∀ᵐ x ∂diskCampbell p R, ∃ e k : Bool, x.2 ∈ labelSet p e k := by
  let := P206.wall_standardBorel
  unfold diskCampbell
  rw [Measure.ae_sum_iff]
  intro n
  rw [(P208.measurableEmbedding_graph (f := fun x : Fld (fieldBall R) × WallSystem =>
    selectedWall x.2 n) ((measurable_selectedWall n).comp measurable_snd)).ae_map_iff,
    ae_restrict_iff' (measurableSet_slot n)]
  filter_upwards [disk_labelled hF p R] with x hx hn
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hn
  have h1 : selectedWall x.2 n = W := by rw [selectedWall, hW, Option.getD_some]
  refine ⟨signBit W, levelBit W, ?_⟩
  change selectedWall x.2 n = labelled p _ _ (selectedWall x.2 n).loop
  rw [h1]
  exact hx W ⟨n, hW⟩

end CriticalFK.P1244
