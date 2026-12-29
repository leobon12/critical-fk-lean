import CriticalFK.P1949Reroot
import CriticalFK.P1587Local
import CriticalFK.P562RecipeSupport

/-! P1949: the reference law of a block which is one terminal, as an average over the size, the disk and its tape. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P1768

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i])

/-- The terminal. -/
def theDisk : Fin (compiledLayout c b).terminals.length := ⟨0,by rw [P1587.terminals_one h]; exact one_pos⟩
/-- Its size row. -/
def theRow : Fin (c.dim b) := ⟨0,by rw [P1587.dim_one h]; exact one_pos⟩

theorem disks_one (a : BlockAtom c b) : blockDisks a = [(a.2 (theDisk h),(false,0,0))] := by
  have hs : (List.finRange (compiledLayout c b).sweeps.length) = [] := by
    rw [List.finRange_eq_nil_iff, P1587.sweeps_nil h]; rfl
  have ht : (compiledLayout c b).terminals.length = 1 := by rw [P1587.terminals_one h]; rfl
  unfold blockDisks
  rw [hs]
  simp only [List.flatMap_nil, List.mergeSort_nil, List.append_nil]
  refine List.ext_getElem (by simp [ht]) fun k h1 h2 => ?_
  obtain rfl : k = 0 := by simpa using h2
  simp [theDisk]

theorem disk_first (a : BlockAtom c b) : (blockDiskAt a 0).1 = a.2 (theDisk h) := by
  unfold blockDiskAt; rw [disks_one h]; rfl

include h in
theorem disk_other (a : BlockAtom c b) {k : ℕ} (hk : k ≠ 0) : (blockDiskAt a k).1 = ⟨0,S03.pointDisk⟩ := by
  unfold blockDiskAt; rw [disks_one h, List.getElem?_eq_none (by simp; omega)]; rfl

theorem param_first (a : BlockAtom c b) (P : ℝ) : (blockParameter a P).1 0 = (a.1.2 (theRow h) : ℝ) / P := by
  unfold blockParameter
  have h1 : 0 < c.dim b := (theRow h).2
  simp only
  rw [List.append_assoc, List.getElem?_append_left (by simpa using h1)]
  simp [theRow, h1]

theorem mass_eq (o : Fin (c.dim b) → ℤ) (ds : Fin (compiledLayout c b).terminals.length → S13.TaggedDisk) :
    (chartReferenceRecipe c b).terminalMass o ds =
      ∏ j : Fin (compiledLayout c b).terminals.length, S13.terminalAtomMass (if 0 ≤ o (theRow h) then some (o (theRow h)).toNat else none) (ds j) := by
  have h1 : (chartReferenceRecipe c b).terminalMass o ds = ∏ j : Fin (compiledLayout c b).terminals.length,
    S13.terminalAtomMass (terminalDegree (compiledProgram c).compile b o (compiledLayout c b).terminals[j]) (ds j) := rfl
  rw [h1]
  exact Finset.prod_congr rfl fun j _ => by rw [P1587.degree_one h]; rfl

theorem size_ae (P : ℝ) : ∀ᵐ a ∂referenceBlockLaw c b P, (a.2 (theDisk h)).1 = (a.1.2 (theRow h)).toNat := by
  rw [ae_iff_of_countable]
  intro a ha
  rw [P967.block_atom] at ha
  have h1 := left_ne_zero_of_mul ha
  have hat : ∀ x, S13.atomicLaw ((chartReferenceRecipe c b).terminalMass a.1.2) {x} = (chartReferenceRecipe c b).terminalMass a.1.2 x :=
    fun x => Measure.sum_smul_dirac_singleton
  by_cases ho : 0 ≤ a.1.2 (theRow h)
  · have e : (chartReferenceRecipe c b).terminalMass a.1.2 = fun ds => ∏ j, S13.terminalAtomMass (some (a.1.2 (theRow h)).toNat) (ds j) := by
      funext ds
      rw [mass_eq h]; simp only [ho, ite_true]
    have ht := P562.terminal_product_total fun _ : Fin (compiledLayout c b).terminals.length => (a.1.2 (theRow h)).toNat
    rw [← e] at ht
    unfold S13.terminalLaw S13.normalizeOr at h1
    rw [ite_eq_right (by rw [ht]; simp), ht, inv_one, one_smul, hat, e] at h1
    have h2 := Finset.prod_ne_zero_iff.1 h1 (theDisk h) (Finset.mem_univ _)
    unfold S13.terminalAtomMass at h2
    split_ifs at h2 with h3
    · exact (Option.some.inj h3).symm
    · exact absurd rfl h2
  · have e : (chartReferenceRecipe c b).terminalMass a.1.2 = fun ds => 0 := by
      funext ds
      rw [mass_eq h]
      refine Finset.prod_eq_zero (Finset.mem_univ (theDisk h)) ?_
      simp only [ho, ite_false, S13.terminalAtomMass_invalid]
    have ht : S13.atomicLaw ((chartReferenceRecipe c b).terminalMass a.1.2) = 0 := by
      rw [e]; unfold S13.atomicLaw; simp
    unfold S13.terminalLaw at h1
    rw [ht, S13.normalizeOr_zero, Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
    have h2 : (chartReferenceRecipe c b).cemeteryTerminal = a.2 := by
      by_contra h; exact h1 (by simp [h])
    rw [← h2, Int.toNat_of_nonpos (by omega)]
    rfl

/-- What a test reads of a block: parameter, tree of the first disk, costs. -/
def reading (x : BlockParameter × BlockPayload) : BlockParameter × View := (x.1,payloadTree x.2 0 0,costsOf x.2)

theorem reading_measurable : Measurable reading := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_ (costsOf_measurable.comp measurable_snd))
  unfold payloadTree; exact (measurable_pi_apply _).comp measurable_snd.snd

theorem reading_atom (a : BlockAtom c b) (U : BlockSeeds) (P : ℝ) (Ψ : DiskReading) (u) :
    reading (blockParameter a P,blockPayload a U P (readerOf Ψ u c b)) =
      (blockParameter a P,diskFreshTree (a.2 (theDisk h)).2 (U 0) P (pairAreaUnit P),Ψ u (a.2 (theDisk h),U 0)) := by
  unfold reading
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have h1 := P967.payload_tree a U P (readerOf Ψ u c b) (Nat.pair 0 0)
    simp only [Nat.unpair_pair] at h1
    change (blockPayload a U P (readerOf Ψ u c b)).2 (Nat.pair 0 0) = _
    rw [h1, disk_first h]; rfl
  · change (Ψ u ((blockDiskAt a 0).1,U 0)) = _
    rw [disk_first h]

include h in
theorem other_atom (a : BlockAtom c b) (U : BlockSeeds) (P : ℝ) (r : LocalReading c b) {k : ℕ} (hk : k ≠ 0) :
    payloadTree (blockPayload a U P r) k 0 = S12.emptyPrimary := by
  have h1 := P967.payload_tree a U P r (Nat.pair k 0)
  simp only [Nat.unpair_pair] at h1
  change (blockPayload a U P r).2 (Nat.pair k 0) = _
  rw [h1, disk_other h a hk]
  change diskFreshTree S03.pointDisk (U k) P _ = _
  unfold diskFreshTree
  rw [P506.joinedDisk_zero]

theorem atom_measurable {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u)) (u) (P : ℝ) :
    Measurable fun z : BlockAtom c b × BlockSeeds => (blockParameter z.1 P,blockPayload z.1 z.2 P (readerOf Ψ u c b)) :=
  P967.readout_borel.1 c b P _ (readerOf_measurable hm u c b)

theorem law_integral {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u)) (u) (P : ℝ) {G : BlockParameter × View → ℝ} (hG : Measurable G)
    {C : ℝ} (hC : ∀ x, |G x| ≤ C) :
    ∫ x, G (reading x) ∂referencePairLaw c b P (readerOf Ψ u c b) = ∫ a, ∫ s, G (blockParameter a P,
      diskFreshTree (a.2 (theDisk h)).2 s P (pairAreaUnit P),Ψ u (a.2 (theDisk h),s)) ∂seedsLaw ∂referenceBlockLaw c b P := by
  have := P1298.blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have hma := atom_measurable (c := c) (b := b) hm u P
  unfold referencePairLaw augmentedReferenceLaw
  have hGr : Measurable fun x => G (reading x) := hG.comp reading_measurable
  have hGz : Measurable fun z : BlockAtom c b × BlockSeeds => G (reading (blockParameter z.1 P,blockPayload z.1 z.2 P (readerOf Ψ u c b))) :=
    hGr.comp hma
  rw [integral_map hma.aemeasurable hGr.aestronglyMeasurable,
    integral_prod _ (Integrable.of_bound hGz.aestronglyMeasurable C (ae_of_all _ fun x => hC _))]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [reading_atom h]
  have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => seedsLaw) 0)
  have h2 : Measurable fun s : Seeds => G (blockParameter a P,diskFreshTree (a.2 (theDisk h)).2 s P (pairAreaUnit P),Ψ u (a.2 (theDisk h),s)) :=
    hG.comp (measurable_const.prodMk ((P551.diskFreshTree_measurable P967.fan_borel _ P _).prodMk ((hm u).comp measurable_prodMk_left)))
  have h3 := integral_map (μ := blockSeedsLaw) h1.measurable.aemeasurable h2.aestronglyMeasurable
  rw [show blockSeedsLaw.map (Function.eval 0) = seedsLaw from h1.map_eq] at h3
  exact h3.symm

end CriticalFK.P1949
