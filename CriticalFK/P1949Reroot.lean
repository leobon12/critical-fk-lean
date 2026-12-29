import CriticalFK.P1949Turn
import CriticalFK.P651Finite
import CriticalFK.P967Reference
import CriticalFK.P1298Model

/-! P1949: in the reference law of a block the source slot of a terminal disk is uniform and independent of the view from the source,
for a rootless reading (`zero_mean`): the law of the atoms does not change when all terminal disks are rerooted. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P1768

abbrev View := S12.PrimaryInput × (ℕ → ℝ≥0∞)

theorem slot_measurable {p : ℕ} (D : S03.Disk p) : Measurable (sourceSlot D) := by
  unfold sourceSlot
  cases joinedDisk D with
  | none => exact measurable_const
  | some J =>
    have h : (fun s : Seeds => ((some J).bind fun J => (cyclicSlot p (sourceSeed s J.interior.key)).map Fin.val).getD 0) =
        fun s => if 0 < p then ⌊(s (1,J.interior.key,0) : ℝ) * (p : ℝ)⌋₊ % p else (0 : ℕ) := by
      funext s
      simp only [Option.bind_some, cyclicSlot, sourceSeed]
      split_ifs <;> simp
    rw [h]
    split_ifs
    · exact (measurable_of_countable fun n : ℕ => n % p).comp (Nat.measurable_floor.comp ((measurable_pi_apply _).mul_const _))
    · exact measurable_const

theorem turnFrom_measurable (t : ℝ) : Measurable (turnFrom t) := by
  have h : Measurable fun (l : ℕ → Unit ⊕ ℝ) (i : ℕ) => (l i).map (id : Unit → Unit) fun y => Int.fract (y - t) :=
    measurable_pi_iff.2 fun i => (Measurable.sumMap measurable_id (measurable_fract.comp (measurable_id.sub_const t))).comp
      (measurable_pi_apply i)
  have h2 : Measurable fun p : S12.PrimaryNode => p.2.2.2.2.2.2.2.1 := by fun_prop
  have h3 := h.comp h2
  unfold turnFrom
  exact measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_const.prodMk
    (measurable_snd.snd.snd.snd.fst.prodMk (measurable_snd.snd.snd.snd.snd.fst.prodMk
      (measurable_snd.snd.snd.snd.snd.snd.fst.prodMk (h3.prodMk measurable_const)))))))

theorem rootMap_measurable (t : ℝ) : Measurable fun T : S12.PrimaryInput => Function.update T [] ((T []).map id (turnFrom t)) := by
  refine measurable_pi_iff.2 fun a => ?_
  by_cases ha : a = []
  · subst ha
    simp only [Function.update_self]
    exact (Measurable.sumMap measurable_id (turnFrom_measurable t)).comp (measurable_pi_apply _)
  · simp only [Function.update_of_ne ha]
    exact measurable_pi_apply a

theorem countable_param {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {F : ℕ → Y → Z}
    (hF : ∀ n, Measurable (F n)) {f : X → ℕ} (hf : Measurable f) {g : X → Y} (hg : Measurable g) : Measurable fun x => F (f x) (g x) :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × Y => F q.1 q.2) hF).comp (hf.prodMk hg)

theorem view_measurable {Ψ : DiskReading} (h : ∀ u, Measurable (Ψ u)) (u) (P unit : ℝ) {p : ℕ} (D : S03.Disk p) :
    Measurable (diskView Ψ u P unit D) := by
  have hT : Measurable fun s : Seeds => diskFreshTree D s P unit := P551.diskFreshTree_measurable P967.fan_borel D P unit
  have h1 := countable_param (F := fun n T => Function.update T [] ((T []).map id (turnFrom ((n : ℝ) / p))))
    (fun n => rootMap_measurable _) (slot_measurable D) hT
  exact h1.prodMk ((h u).comp measurable_prodMk_left)

/-- Reroot all disks at slot k. -/
def turnDisks {t : ℕ} (k : ℕ) (d : Fin t → S13.TaggedDisk) : Fin t → S13.TaggedDisk :=
  fun j => ⟨(d j).1,(reroot (d j).2 k).getD (d j).2⟩

theorem turnDisks_inj {t : ℕ} (k : ℕ) : Function.Injective (turnDisks (t := t) k) := by
  intro d e h
  funext j
  have h1 := congrFun h j
  unfold turnDisks at h1
  have h2 : ∀ x y : S13.TaggedDisk, (⟨x.1,(reroot x.2 k).getD x.2⟩ : S13.TaggedDisk) = ⟨y.1,(reroot y.2 k).getD y.2⟩ → x = y := by
    rintro ⟨p,D⟩ ⟨q,E⟩ h1
    obtain rfl : p = q := congrArg Sigma.fst h1
    have h2 := eq_of_heq (Sigma.mk.inj h1).2
    have h3 : D = E := (P651.reroot_bijective p k).injective h2
    rw [h3]
  exact h2 _ _ h1

theorem turnDisks_surj {t : ℕ} (k : ℕ) : Function.Surjective (turnDisks (t := t) k) := by
  intro e
  choose D hD using fun j => (P651.reroot_bijective (e j).1 k).surjective (e j).2
  exact ⟨fun j => ⟨(e j).1,D j⟩,funext fun j => by unfold turnDisks; dsimp only at hD ⊢; rw [hD j]⟩

variable {c : FiniteChartCode} {b : Fin c.blocks}

instance : Countable S13.TaggedDisk := inferInstanceAs (Countable (Σ p : ℕ, S03.Disk p))

theorem turn_mass (P : ℝ) (k : ℕ) (a : BlockAtom c b) :
    referenceBlockLaw c b P {(a.1,turnDisks k a.2)} = referenceBlockLaw c b P {a} := by
  rw [P967.block_atom, P967.block_atom]
  congr 1
  have hz : turnDisks k (chartReferenceRecipe c b).cemeteryTerminal = (chartReferenceRecipe c b).cemeteryTerminal := by
    funext j
    have h : ∀ D : S03.Disk 0, (⟨0,(reroot D k).getD D⟩ : S13.TaggedDisk) = ⟨0,S03.pointDisk⟩ := fun D => by
      rw [P71.disk_zero ((reroot D k).getD D)]
    exact h S03.pointDisk
  have hw : (chartReferenceRecipe c b).terminalMass a.1.2 (turnDisks k a.2) = (chartReferenceRecipe c b).terminalMass a.1.2 a.2 := by
    have h : ∀ (o : Option ℕ) (D : S13.TaggedDisk), S13.terminalAtomMass o ⟨D.1,(reroot D.2 k).getD D.2⟩ = S13.terminalAtomMass o D :=
      fun o D => by simp only [S13.terminalAtomMass, P651.reroot_weight]
    have h' : ∀ {t : ℕ} (o : Fin t → Option ℕ) (d : Fin t → S13.TaggedDisk), ∏ j, S13.terminalAtomMass (o j) (turnDisks k d j) =
        ∏ j, S13.terminalAtomMass (o j) (d j) := fun o d => Finset.prod_congr rfl fun j _ => h _ _
    exact h' _ _
  have ha : ∀ x, S13.atomicLaw ((chartReferenceRecipe c b).terminalMass a.1.2) {x} = (chartReferenceRecipe c b).terminalMass a.1.2 x :=
    fun x => Measure.sum_smul_dirac_singleton
  unfold S13.terminalLaw S13.normalizeOr
  split_ifs with h
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _), Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases he : a.2 = (chartReferenceRecipe c b).cemeteryTerminal
    · rw [he, hz]
    · have h1 : turnDisks k a.2 ≠ (chartReferenceRecipe c b).cemeteryTerminal := fun h => he (turnDisks_inj k (h.trans hz.symm))
      simp [Ne.symm he, Ne.symm h1]
  · simp only [Measure.smul_apply, ha, hw]

theorem turn_preserving (P : ℝ) (k : ℕ) :
    MeasurePreserving (fun a : BlockAtom c b => (a.1,turnDisks k a.2)) (referenceBlockLaw c b P) (referenceBlockLaw c b P) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun e => ?_⟩
  obtain ⟨d,hd⟩ := turnDisks_surj k e.2
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have h : (fun a : BlockAtom c b => (a.1,turnDisks k a.2)) ⁻¹' {e} = {(e.1,d)} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · rintro rfl; exact Prod.ext rfl (turnDisks_inj k hd.symm)
    · rintro rfl; exact Prod.ext rfl hd
  rw [h, ← turn_mass P k (e.1,d), hd]

/-- The part of the seeds with source slot 0, read with the number k. -/
def zeroPart (Ψ : DiskReading) (u : (ℕ → ℝ) × (ℕ → ℝ)) (P unit : ℝ) (Φ : ℕ → View → ℝ) (E : S13.TaggedDisk) (k : ℕ) : ℝ :=
  ∫ s in {s | sourceSlot E.2 s = 0}, Φ k (diskView Ψ u P unit E.2 s) ∂seedsLaw

/-- One disk: the slot k of D is the slot 0 of D rerooted at k. -/
theorem slots_sum {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u)) (hΨ : Rootless Ψ) (u) (P unit : ℝ) {Φ : ℕ → View → ℝ}
    (hΦ : ∀ k, Measurable (Φ k)) {C : ℝ} (hC : ∀ k v, |Φ k v| ≤ C)
    (hd : ∀ k v, ¬ 0 < durN (v.1 []) → Φ k v = 0) (D : S13.TaggedDisk) (hp : 0 < D.1) :
    ∫ s, Φ (sourceSlot D.2 s) (diskView Ψ u P unit D.2 s) ∂seedsLaw =
      ∑ k ∈ Finset.range D.1, zeroPart Ψ u P unit Φ ⟨D.1,(reroot D.2 k).getD D.2⟩ k := by
  obtain ⟨p,D⟩ := D
  dsimp only at hp ⊢
  have hv := view_measurable hm u P unit D
  have hS : ∀ k, MeasurableSet {s | sourceSlot D s = k} := fun k => slot_measurable D (measurableSet_singleton k)
  have hU : (⋃ k ∈ Finset.range p, {s | sourceSlot D s = k}) = univ := by
    refine eq_univ_of_forall fun s => ?_
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, exists_prop, exists_eq_right']
    obtain ⟨-,key,-,-,h3,-⟩ := fresh_root hp D s P unit
    rw [h3]; exact P1819.spot_lt hp _
  have hi : ∀ k, IntegrableOn (fun s => Φ (sourceSlot D s) (diskView Ψ u P unit D s)) {s | sourceSlot D s = k} seedsLaw := fun k => by
    refine IntegrableOn.congr_fun (f := fun s => Φ k (diskView Ψ u P unit D s)) ?_ (fun s hs => by rw [show sourceSlot D s = k from hs]) (hS k)
    exact (Integrable.of_bound ((hΦ k).comp hv).aestronglyMeasurable C (ae_of_all _ fun s => hC k _)).integrableOn
  rw [← setIntegral_univ, ← hU, integral_biUnion_finset _ (fun k _ => hS k)
    (fun k _ l _ h => disjoint_left.2 fun s h1 h2 => h (h1.symm.trans h2)) fun k _ => hi k]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have hrr : IsReroot D ((reroot D k).getD D) k := (P651.isReroot_iff _ _).2 (P651.reroot_spec D k)
  have ne : ∀ E : S03.Disk p, joinedDisk E ≠ none := fun E h => by
    obtain ⟨J,hJ,-⟩ := P1342.joined_exists p hp E
    rw [hJ] at h; cases h
  have h := hΨ u P unit p D _ k 0 hp hrr (ne _) (ne _)
  rw [add_zero, Nat.mod_eq_of_lt hk] at h
  unfold zeroPart
  dsimp only
  rw [setIntegral_congr_fun (hS k) (g := fun s => Φ k (diskView Ψ u P unit D s)) fun s hs => by rw [show sourceSlot D s = k from hs]]
  have hM : ∀ E : S03.Disk p, MeasurableSet {s | Moves P unit E s} := fun E => by
    have : {s | Moves P unit E s} = (fun s => durN ((diskView Ψ u P unit E s).1 [])) ⁻¹' Ioi 0 := by ext s; exact moves_iff Ψ u P unit E s
    rw [this]
    exact (durN_continuous.measurable.comp ((measurable_pi_apply _).comp (view_measurable hm u P unit E).fst)) measurableSet_Ioi
  have drop : ∀ (E : S03.Disk p) (l : ℕ), ∫ s in {s | sourceSlot E s = l}, Φ k (diskView Ψ u P unit E s) ∂seedsLaw =
      ∫ s in {s | sourceSlot E s = l ∧ Moves P unit E s}, Φ k (diskView Ψ u P unit E s) ∂seedsLaw := fun E l =>
    (setIntegral_eq_of_subset_of_forall_diff_eq_zero (slot_measurable E (measurableSet_singleton l)) (fun s hs => hs.1)
      fun s hs => hd k _ fun h => hs.2 ⟨hs.1,(moves_iff Ψ u P unit E s).2 h⟩)
  rw [drop, drop]
  rw [← integral_map hv.aemeasurable (hΦ k).aestronglyMeasurable, h, integral_map (view_measurable hm u P unit _).aemeasurable (hΦ k).aestronglyMeasurable]

/-- **The source slot is fair and does not see the view.** -/
theorem zero_mean {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u)) (hΨ : Rootless Ψ) (u) (P Q unit : ℝ)
    (j : Fin (compiledLayout c b).terminals.length)
    {Φ : (ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length × (Fin (c.dim b) → ℤ)) → ℕ → ℕ → View → ℝ}
    (hΦ : ∀ q n k, Measurable (Φ q n k)) {C : ℝ} (hC : ∀ q n k v, |Φ q n k v| ≤ C)
    (hd : ∀ q n k v, ¬ 0 < durN (v.1 []) → Φ q n k v = 0) (h0 : ∀ q n v, ∑ k ∈ Finset.range n, Φ q n k v = 0) :
    ∫ a, (if 0 < (a.2 j).1 then ∫ s, Φ a.1 (a.2 j).1 (sourceSlot (a.2 j).2 s) (diskView Ψ u P unit (a.2 j).2 s) ∂seedsLaw else 0)
      ∂referenceBlockLaw c b Q = 0 := by
  have hpr := P1298.blockLaw_probability c b Q
  set μ := referenceBlockLaw c b Q
  set g : BlockAtom c b → ℝ := fun a =>
    if 0 < (a.2 j).1 then ∫ s, Φ a.1 (a.2 j).1 (sourceSlot (a.2 j).2 s) (diskView Ψ u P unit (a.2 j).2 s) ∂seedsLaw else 0 with hg
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ((referenceCemetery _ _),0) 0 0 (S12.emptyPrimary,0))
  have hbound : ∀ f : Seeds → ℝ, (∀ s, |f s| ≤ C) → ∀ S, |∫ s in S, f s ∂seedsLaw| ≤ C := fun f hf S => by
    have h1 := norm_integral_le_of_norm_le_const (μ := seedsLaw.restrict S) (C := C) (f := f) (ae_of_all _ hf)
    refine h1.trans (mul_le_of_le_one_right hC0 ?_)
    rw [measureReal_restrict_apply_univ]; exact measureReal_le_one
  have hgb : ∀ a, |g a| ≤ C := fun a => by
    simp only [hg]; split_ifs
    · have := hbound (fun s => Φ a.1 (a.2 j).1 (sourceSlot (a.2 j).2 s) (diskView Ψ u P unit (a.2 j).2 s)) (fun s => hC _ _ _ _) univ
      rwa [setIntegral_univ] at this
    · simpa using hC0
  have hgi : Integrable g μ := Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable C (ae_of_all _ hgb)
  let S : ℕ → Set (BlockAtom c b) := fun n => {a | (a.2 j).1 = n}
  have hSm : ∀ n, MeasurableSet (S n) := fun n => (to_countable _).measurableSet
  have hU : (⋃ n, S n) = univ := eq_univ_of_forall fun a => mem_iUnion.2 ⟨_,rfl⟩
  have hs := hasSum_integral_iUnion (μ := μ) (f := g) hSm
    (fun m n h => disjoint_left.2 fun a h1 h2 => h (h1.symm.trans h2)) hgi.integrableOn
  rw [hU, setIntegral_univ] at hs
  refine hs.unique ?_
  have hz : ∀ n, ∫ a in S n, g a ∂μ = 0 := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine setIntegral_eq_zero_of_forall_eq_zero fun a (ha : (a.2 j).1 = 0) => ?_
      simp only [hg, ha, lt_irrefl, ite_false]
    · let J : ℕ → BlockAtom c b → ℝ := fun k a => zeroPart Ψ u P unit (Φ a.1 n) (a.2 j) k
      have hJ : ∀ k a, |J k a| ≤ C := fun k a => hbound _ (fun s => hC _ _ _ _) _
      have e1 : ∫ a in S n, g a ∂μ = ∫ a in S n, ∑ k ∈ Finset.range n, J k (a.1,turnDisks k a.2) ∂μ := by
        refine setIntegral_congr_fun (hSm n) fun a (ha : (a.2 j).1 = n) => ?_
        simp only [hg]
        rw [ite_eq_left (by omega), slots_sum hm hΨ u P unit (hΦ a.1 _) (hC a.1 _) (hd a.1 _) (a.2 j) (by omega)]
        simp only [ha]
        rfl
      have e2 : ∀ k, ∫ a in S n, J k (a.1,turnDisks k a.2) ∂μ = ∫ a in S n, J k a ∂μ := fun k => by
        have h := (turn_preserving (c := c) (b := b) Q k)
        rw [← integral_indicator (hSm n), ← integral_indicator (hSm n)]
        have h2 := integral_map (μ := μ) h.measurable.aemeasurable (measurable_of_countable ((S n).indicator (J k))).aestronglyMeasurable
        rw [h.map_eq] at h2
        rw [h2]; rfl
      have hi : ∀ (f : BlockAtom c b → ℝ), (∀ a, |f a| ≤ C) → Integrable f (μ.restrict (S n)) := fun f hf =>
        Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C (ae_of_all _ hf)
      rw [e1, integral_finsetSum _ fun k _ => hi _ fun a => hJ _ _, Finset.sum_congr rfl fun k _ => e2 k,
        ← integral_finsetSum _ fun k _ => hi _ fun a => hJ _ _]
      refine integral_eq_zero_of_ae (ae_of_all _ fun a => ?_)
      change ∑ k ∈ Finset.range n, ∫ s in {s | sourceSlot (a.2 j).2 s = 0}, Φ a.1 n k (diskView Ψ u P unit (a.2 j).2 s) ∂seedsLaw = 0
      rw [← integral_finsetSum (f := fun k s => Φ a.1 n k (diskView Ψ u P unit (a.2 j).2 s)) _ fun k _ =>
        Integrable.of_bound ((hΦ a.1 n k).comp (view_measurable hm u P unit _)).aestronglyMeasurable C (ae_of_all _ fun s => hC _ _ _ _)]
      simp only [h0, integral_zero]
  simp only [hz]
  exact hasSum_zero

end CriticalFK.P1949
