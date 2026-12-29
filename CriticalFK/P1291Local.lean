import CriticalFK.P1118Keys
import CriticalFK.P659Descend
import CriticalFK.P506Joined
import CriticalFK.P958Main
import CriticalFK.P563TapeCheck

/-! P1291: a located disk and its capped copy with the localized seeds; the localized lists of
targets are dense for almost every tape. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1291
open I01 S03 S08 S48 P656 P659

/-- The loop of the cap does not enter the disk. -/
theorem cap_off {p : ℕ} {D : Disk p} {J : JoinedDisk p D} (h : joinedDisk D = some J)
    {a : DiskDart D} {t} (ha : J.interior.dart a = .inl t) :
    physicalLoopKey (ST1.representative J.sample.1) t ≠
      physicalLoopKey (ST1.representative J.sample.1) J.anchor := by
  intro he
  have hJ := P1118.joined_exact h
  obtain ⟨b, hb⟩ := P1118.exact_whole (P1118.located_exact (cap_located (D := ⟨p, D⟩) hJ)) ha he
  obtain ⟨-, -, -, -, i, -, hi⟩ := hJ
  have : J.darts (J.interior.dart b) = .inl (.inl b) := J.darts.apply_symm_apply _
  rw [hb, hi] at this
  cases this

/-- The capped disk is related to the disk in its map, with the same loop coins. -/
theorem capped_across {k : ℕ} (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)}
    (hD : Located D) (hi : Function.Injective D.dart) {J : JoinedDisk D.filling.1 D.filling.2}
    (hJ : joinedDisk D.filling.2 = some J) :
    ∃ S : Across x (J.sample, localizedDiskSeeds x D J), DiskRel S.rel D J.interior := by
  have hJ' := P1118.joined_exact hJ
  have hfit : P1118.Fit D := ⟨P1118.located_exact hD, hi⟩
  have hcap : Located J.interior := cap_located hJ'
  obtain ⟨φ, hφ⟩ := hfit.names (J := J)
  have hloop : LoopMatch J.interior D rfl := P1118.exact_loopMatch (D := J.interior) (E := D) rfl
    (P1118.located_exact hcap) hfit.exact (P1118.joined_injective J) hi
  refine ⟨⟨fun s t => ∃ a, D.dart a = s ∧ J.interior.dart a = t, φ.symm, ?_, ?_⟩, rfl,
    fun a => ⟨a, rfl, rfl⟩⟩
  · rintro s t ⟨a, rfl, rfl⟩
    rw [← hφ a, Equiv.symm_apply_apply]
  · rintro s t ⟨a, rfl, rfl⟩
    have hx : (∃ u, D.dart a = .inl u) ↔ ∃ v, J.interior.dart a = .inl v :=
      (hD.cross a).symm.trans (hcap.cross a)
    cases hs : D.dart a with
    | inl v =>
      obtain ⟨w, hw⟩ := hx.1 ⟨v, hs⟩
      have hl := translatedLoop_eq D J hloop hw hs
      have hk := P563.localizedDiskSeeds_physical x D J _ _ (cap_off hJ hw) hl
      have hdir : physicalDirection (J.sample, localizedDiskSeeds x D J) w = physicalDirection x v := by
        unfold physicalDirection loopSign
        exact congrArg (fun r : ℝ => decide (r < 1 / 2)) hk
      simp only [hw, sideCoin]
      rw [hdir]
    | inr q =>
      cases ht : J.interior.dart a with
      | inl v => obtain ⟨w, hw⟩ := hx.2 ⟨v, ht⟩; rw [hs] at hw; cases hw
      | inr r => rfl

/-- Every list of the birth tape and of the spare tape visits every slot. -/
def Visits (u : Seeds) : Prop :=
  ∀ (e : Fin 6) (key : List ℕ) (p : ℕ) (i : Fin p), ∃ j, cyclicSlot p (u (e, key, j)) = some i

theorem visits_ae : ∀ᵐ u ∂seedsLaw, Visits u := by
  refine ae_all_iff.2 fun e => ae_all_iff.2 fun key => ae_all_iff.2 fun p => ae_all_iff.2 fun i => ?_
  have := P659.seed_probability
  have := P657.seeds_probability
  let s : ℕ → Set Seeds := fun j => (fun u => u (e, key, j)) ⁻¹' P958.cell p i
  have hm : ∀ j, MeasurableSet (s j) := fun j => measurable_pi_apply _ (P958.cell_measurable p i)
  have h : iIndepFun (fun (q : SeedKey) (u : Seeds) => u q) seedsLaw :=
    iIndepFun_infinitePi (P := fun _ : SeedKey => seedLaw) (X := fun _ r => r)
      fun _ => measurable_id
  have h' : iIndepFun (fun (j : ℕ) (u : Seeds) => u (e, key, j)) seedsLaw :=
    h.precomp (g := fun j : ℕ => ((e, key, j) : SeedKey)) fun a b hab => by simpa using hab
  have hi : iIndepSet s seedsLaw := (iIndepSet_iff_meas_biInter hm).2 fun t =>
    h'.meas_biInter fun j _ => ⟨_, P958.cell_measurable p i, rfl⟩
  have hv : ∀ j, seedsLaw (s j) = seedLaw (P958.cell p i) := fun j => by
    have h := Measure.infinitePi_map_eval (fun _ : SeedKey => seedLaw) (e, key, j)
    have hq : Measurable fun u : Seeds => u (e, key, j) := measurable_pi_apply (e, key, j)
    exact (Measure.map_apply hq (P958.cell_measurable p i)).symm.trans
      (congrArg (fun μ : Measure ℝ => μ (P958.cell p i)) h)
  have ht : ∑' j, seedsLaw (s j) = ∞ := by
    simp only [hv]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (P958.cell_mass i)
  have hl := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).2
    (measure_limsup_eq_one hm hi ht)
  filter_upwards [hl] with u hu
  obtain ⟨j, hj⟩ := (mem_limsup_iff_frequently_mem.1 hu).exists
  exact ⟨j, P958.slot_of_cell i hj⟩

/-- A localized target list is a list of the ambient tape. -/
theorem local_visits {k : ℕ} {x : FiniteSample k} (hx : Visits x.2)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (J : JoinedDisk D.filling.1 D.filling.2)
    (key : List ℕ) (p : ℕ) (i : Fin p) :
    ∃ j, cyclicSlot p (targetSeed (localizedDiskSeeds x D J) key j) = some i := by
  cases hb : translatedBirth D J key with
  | none =>
    obtain ⟨j, hj⟩ := hx 5 [Encodable.encode D.key, 2, Encodable.encode key] p i
    refine ⟨j, ?_⟩
    simpa [targetSeed, localizedDiskSeeds, hb, augmentationSeed] using hj
  | some b =>
    obtain ⟨j, hj⟩ := hx 2 b p i
    refine ⟨j, ?_⟩
    simpa [targetSeed, localizedDiskSeeds, hb] using hj

/-- The query caller has a target in every window with an interior slot. -/
theorem query_target {k : ℕ} {x : FiniteSample k} (hx : Visits x.2)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (J : JoinedDisk D.filling.1 D.filling.2)
    (l r : ℚ) (hl : (0:ℝ) ≤ l) (hlr : (l:ℝ) < r) (hr : (r:ℝ) ≤ 1) {m : ℕ} (h0 : 0 < m) (hm : m < D.filling.1)
    (h1 : (l : ℝ) ≤ (m : ℝ) / D.filling.1) (h2 : (m : ℝ) / D.filling.1 ≤ r) :
    let u := localizedDiskSeeds x D J
    let d := diskQueryCaller J u ((0 : ℚ), [((l : ℝ), (r : ℝ))])
    CallerValid (x := (J.sample, u)) d ∧ d.sourceIndex = 0 ∧ ∃ t, d.target (J.sample, u) = some t ∧
      (l : ℝ) ≤ (J.interior.boundary.idxOf t : ℝ) / D.filling.1 ∧
      (J.interior.boundary.idxOf t : ℝ) / D.filling.1 ≤ r := by
  intro u d
  have hinj := P1118.joined_injective J
  have hlen : J.interior.boundary.length = D.filling.1 := boundary_length _
  have hs : d.sourceIndex = 0 := by
    show ((cyclicSlot D.filling.1 ((0 : ℚ) : ℝ)).map Fin.val).getD 0 = 0
    have hp : 0 < D.filling.1 := by omega
    simp [cyclicSlot, hp]
  have hmem : ∀ t, t ∈ d.eligible ↔ t ∈ J.interior.boundary ∧
      ((l : ℝ) ≤ (J.interior.boundary.idxOf t : ℝ) / D.filling.1 ∧
      (J.interior.boundary.idxOf t : ℝ) / D.filling.1 ≤ r) := fun t => by
    show t ∈ J.interior.boundary.filter _ ↔ _
    simp [List.mem_filter, DiskEntry.asks_one hl hlr hr]
  have hv : CallerValid (x := (J.sample, u)) d :=
    ⟨hinj, fun t ht => ((hmem t).1 ht).1, .inl (by rw [hs]; exact lt_of_le_of_lt (Nat.zero_le m) hm)⟩
  refine ⟨hv, hs, ?_⟩
  have hnd := boundary_nodup J.interior hinj
  have hm' : m < J.interior.boundary.length := by omega
  set t := J.interior.boundary[m] with ht
  have hidx : J.interior.boundary.idxOf t = m := hnd.idxOf_getElem m hm'
  have hel : t ∈ d.eligible := (hmem t).2 ⟨List.getElem_mem _, by rw [hidx]; exact ⟨h1, h2⟩⟩
  have hact : t ≠ d.active := by
    intro he
    have h3 : d.active = J.interior.boundary[0] := by
      show J.interior.boundary[d.sourceIndex]?.getD 0 = _
      rw [hs, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h3, ht] at he
    have := (hnd.getElem_inj_iff).1 he
    omega
  obtain ⟨j, hj⟩ := local_visits hx D J d.poolKey J.interior.boundary.length ⟨m, hm'⟩
  have hat : d.targetAt (J.sample, u) j = some t := by
    unfold FanCaller.targetAt
    show (cyclicSlot J.interior.boundary.length _).bind _ = _
    rw [show cyclicSlot J.interior.boundary.length (targetSeed (J.sample, u).2 d.poolKey j) = _ from hj]
    exact List.getElem?_eq_getElem hm'
  have hex : ∃ j, ∃ t, d.targetAt (J.sample, u) j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active :=
    ⟨j, t, hat, hel, hact⟩
  obtain ⟨v, hv1, hv2, hv3⟩ := Nat.find_spec hex
  exact ⟨v, by unfold FanCaller.target; rw [dite_eq_left hex]; exact hv1, ((hmem v).1 hv2).2⟩

end CriticalFK.P1291
