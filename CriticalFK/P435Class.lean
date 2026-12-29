import CriticalFK.P438Total
import MoT.S05M5C
import MoT.POIADef

/-! P435, second cut, part 1: Borel functions of beads and of ordered chains of beads. `cls L` is the function of the surface which belongs
to a function `L` of the field; `fst F` reads the first bead of a chain, `run L G` adds `nexp (length before the bead) * G (bead)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S05M5
open MoT.POIA (nexp nexp_add nexp_le_one measurable_nexp nexp_zero)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435
/-- The surface in the chart `z ↦ a z`. -/
abbrev dl (a : ℝ) (h : HField) : HField := chg 2 hWin (mulChart (a : ℂ)) h

theorem dl_dl {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : HField) : dl b (dl a h) = dl (a * b) h := by
  unfold dl; rw [S05M4.chg_mul_mul 2 (conf_mul_half ha) (conf_mul_half hb), ← Complex.ofReal_mul]

theorem dl_one (h : HField) : dl 1 h = h := by
  have : mulChart ((1 : ℝ) : ℂ) = id := funext fun z => by simp [mulChart]
  unfold dl; rw [this, chg_id]

theorem of_dl {a : ℝ} (ha : 0 < a) (h : HField) : Bead.of 2 (dl a h) = Bead.of 2 h := by
  refine (Quot.sound ⟨a, ha, Prod.ext rfl (funext fun i => i.elim0)⟩).symm

theorem exists_dl {g h : HField} (e : Bead.of 2 g = Bead.of 2 h) : ∃ a : ℝ, 0 < a ∧ h = dl a g := by
  obtain ⟨a, ha, e⟩ := (DBead.mk_eq_iff 2 (g, Fin.elim0) (h, Fin.elim0)).1 e
  exact ⟨a, ha, congrArg Prod.fst e⟩

/-- The dilation by `a > 0`, jointly measurable (for `a ≤ 0` another factor). -/
def dp (a : ℝ) (h : HField) : HField := dl (Real.exp (Real.log a)) h

theorem dp_eq {a : ℝ} (ha : 0 < a) (h : HField) : dp a h = dl a h := by unfold dp; rw [Real.exp_log ha]

theorem measurable_dp : Measurable fun q : HField × ℝ => dp q.2 q.1 :=
  Measurable.comp (g := fun q : HField × ℝ => chg 2 hWin (mulChart (Real.exp q.2 : ℝ)) q.1) (f := fun q : HField × ℝ => (q.1, Real.log q.2))
    (S13K.measurable_dil 2) (measurable_fst.prodMk (Real.measurable_log.comp measurable_snd))

/-! ## Functions of surfaces -/

/-- The function of the surface which belongs to `L`. -/
def cls (L : HField → ℝ≥0∞) : Bead 2 → ℝ≥0∞ := Quot.lift (fun p : Dec hWin 0 => P438.ess L p.1) (by
  rintro p _ ⟨a, ha, rfl⟩; exact (P438.ess_dil ha p.1).symm)

variable {L G : HField → ℝ≥0∞}

theorem measurable_cls (hL : Measurable L) : Measurable (cls L) := fun _ hB => ((P438.measurable_ess hL).comp measurable_fst) hB

theorem cls_of {h : HField} (H : ∀ a : ℝ, 0 < a → L (dl a h) = L h) : cls L (Bead.of 2 h) = L h := P438.ess_eq H

/-! ## Functions of chains -/

section Chains
variable {X : Type} [MeasurableSpace X]

/-- The value of `F` at the first entry (the sum over the entries with no earlier one). -/
def rawFst (F : X → ℝ≥0∞) (r : RawChain X) : ℝ≥0∞ :=
  ∑' n, if ∃ m, (r m).isSome ∧ lab r m < lab r n then 0 else len F r n

/-- The sum of `nexp (k * length before the entry) * G entry`. -/
def rawRun (L : X → ℝ≥0∞) (k : ℕ) (G : X → ℝ≥0∞) (r : RawChain X) : ℝ≥0∞ :=
  ∑' n, nexp (k * pre L r n) * len G r n

omit [MeasurableSpace X] in
theorem len_none {F : X → ℝ≥0∞} {r : RawChain X} {n : ℕ} (h : ¬(r n).isSome) : len F r n = 0 := by
  unfold len; rw [Option.not_isSome_iff_eq_none.1 h]; rfl

omit [MeasurableSpace X] in
theorem tsum_occ (r : RawChain X) {f : ℕ → ℝ≥0∞} (hf : ∀ n, ¬(r n).isSome → f n = 0) : ∑' n, f n = ∑' i : Occ r, f i :=
  (tsum_subtype_eq_of_support_subset (s := {n | (r n).isSome}) fun n hn => by
    by_contra h; exact hn (hf n h)).symm

omit [MeasurableSpace X] in
theorem rawFst_same (F : X → ℝ≥0∞) {r s : RawChain X} (h : SameChain r s) : rawFst F r = rawFst F s := by
  obtain ⟨e, h1, h2⟩ := exists_iso h
  unfold rawFst
  rw [tsum_occ r fun n hn => by rw [len_none hn, ite_self], tsum_occ s fun n hn => by rw [len_none hn, ite_self], ← e.tsum_eq]
  refine tsum_congr fun i => ?_
  have h3 : (∃ m, (r m).isSome ∧ lab r m < lab r i) ↔ ∃ m, (s m).isSome ∧ lab s m < lab s (e i) := by
    constructor
    · rintro ⟨m, hm, hl⟩; exact ⟨e ⟨m, hm⟩, (e ⟨m, hm⟩).2, (h2 ⟨m, hm⟩ i).1 hl⟩
    · rintro ⟨m, hm, hl⟩
      refine ⟨e.symm ⟨m, hm⟩, (e.symm ⟨m, hm⟩).2, (h2 _ i).2 ?_⟩
      rw [e.apply_symm_apply]; exact hl
  rw [if_congr h3 rfl rfl, len_occ, len_occ, h1]

omit [MeasurableSpace X] in
theorem rawRun_same (L : X → ℝ≥0∞) (k : ℕ) (G : X → ℝ≥0∞) {r s : RawChain X} (h : SameChain r s) : rawRun L k G r = rawRun L k G s := by
  obtain ⟨e, h1, h2⟩ := exists_iso h
  unfold rawRun
  rw [tsum_occ r fun n hn => by rw [len_none hn, mul_zero], tsum_occ s fun n hn => by rw [len_none hn, mul_zero], ← e.tsum_eq]
  refine tsum_congr fun i => ?_
  rw [len_occ, len_occ, h1, pre_iso e (fun j => by rw [h1 j]) h2 i]

theorem measurable_rawFst {F : X → ℝ≥0∞} (hF : Measurable F) : Measurable (rawFst F) := by
  refine Measurable.tsum fun n => Measurable.ite ?_ measurable_const (S05M5.measurable_len hF n)
  have e : {r : RawChain X | ∃ m, (r m).isSome ∧ lab r m < lab r n} = ⋃ m, {r | (r m).isSome} ∩ {r | lab r m < lab r n} := by ext r; simp
  rw [e]
  exact MeasurableSet.iUnion fun m => (measurableSet_occ m).inter (measurableSet_lt (measurable_lab m) (measurable_lab n))

theorem measurable_rawRun {L : X → ℝ≥0∞} (hL : Measurable L) (k : ℕ) {G : X → ℝ≥0∞} (hG : Measurable G) : Measurable (rawRun L k G) :=
  Measurable.tsum fun n => (measurable_nexp.comp ((S05M5.measurable_pre hL n).const_mul _)).mul (S05M5.measurable_len hG n)

def fst (F : X → ℝ≥0∞) : Chain X → ℝ≥0∞ := Quotient.lift (rawFst F) fun _ _ h => rawFst_same F h
def run (L : X → ℝ≥0∞) (k : ℕ) (G : X → ℝ≥0∞) : Chain X → ℝ≥0∞ := Quotient.lift (rawRun L k G) fun _ _ h => rawRun_same L k G h

theorem measurable_fst' {F : X → ℝ≥0∞} (hF : Measurable F) : Measurable (fst F) := fun _ hB => measurable_rawFst hF hB
theorem measurable_run {L : X → ℝ≥0∞} (hL : Measurable L) (k : ℕ) {G : X → ℝ≥0∞} (hG : Measurable G) : Measurable (run L k G) :=
  fun _ hB => measurable_rawRun hL k hG hB

end Chains

/-! ## Chains of surfaces written with fields -/

/-- The values of `cls L` at the entries are those of `L`. -/
def Ob (L : HField → ℝ≥0∞) (r : RawChain HField) : Prop := ∀ i : Occ r, cls L (Bead.of 2 (ob r i)) = L (ob r i)

theorem fst_plain {F : HField → ℝ≥0∞} {r : RawChain HField} (h : Ob F r) : fst (cls F) (plainBeads 2 r) = rawFst F r := by
  show rawFst (cls F) (r.map (Bead.of 2)) = _
  unfold rawFst
  rw [tsum_occ (r.map (Bead.of 2)) fun n hn => by rw [len_none hn, ite_self], ← (occMap (Bead.of 2) r).tsum_eq,
    tsum_occ r fun n hn => by rw [len_none hn, ite_self]]
  refine tsum_congr fun i => ?_
  rw [len_occ, len_occ, ob_map, h i]
  refine if_congr (exists_congr fun m => ?_) rfl rfl
  rw [lab_map, lab_map]
  refine and_congr_left fun _ => ?_
  simp [RawChain.map]

theorem run_plain {L G : HField → ℝ≥0∞} (k : ℕ) {r : RawChain HField} (hL : Ob L r) (hG : Ob G r) :
    run (cls L) k (cls G) (plainBeads 2 r) = rawRun L k G r := by
  show rawRun (cls L) k (cls G) (r.map (Bead.of 2)) = _
  unfold rawRun
  rw [tsum_occ (r.map (Bead.of 2)) fun n hn => by rw [len_none hn, mul_zero], ← (occMap (Bead.of 2) r).tsum_eq,
    tsum_occ r fun n hn => by rw [len_none hn, mul_zero]]
  refine tsum_congr fun i => ?_
  rw [len_occ, len_occ, ob_map, hG i, ← pre_iso (L := L) (M := cls L) (occMap (Bead.of 2) r) (fun j => by rw [ob_map, hL j]) fun i j => by
    rw [lab_map, lab_map]; exact Iff.rfl]

end CriticalFK.P435
