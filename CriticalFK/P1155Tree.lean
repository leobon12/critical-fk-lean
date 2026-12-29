import CriticalFK.P1155Layer
import CriticalFK.P201Dir
import QuantumZipper.Proofs.GFF.LateralGerm

/-! P1155: on the event that a cell contains `F`, the cell and the layers of its
ancestors are functions of the field off `F`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open QuantumZipper.LateralGerm (aeClosure)
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1155
open S10 P201 P203 P38

section Loc
variable {Ω : Type}

/-- The events which are in `m` after intersection with `D`. -/
@[instance_reducible]
def loc (m : MeasurableSpace Ω) (D : Set Ω) (hD : MeasurableSet[m] D) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[m] (D ∩ A)
  measurableSet_empty := by rw [inter_empty]; exact @MeasurableSet.empty _ m
  measurableSet_compl A hA := by
    have : D ∩ Aᶜ = D \ (D ∩ A) := by ext x; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]; exact @MeasurableSet.diff _ m _ _ hD hA
  measurableSet_iUnion f hf := by rw [inter_iUnion]; exact @MeasurableSet.iUnion _ _ m _ _ hf

theorem loc_mono {m : MeasurableSpace Ω} {D D' : Set Ω} {hD : MeasurableSet[m] D}
    {hD' : MeasurableSet[m] D'} (h : D' ⊆ D) : loc m D hD ≤ loc m D' hD' := fun A hA => by
  show MeasurableSet[m] (D' ∩ A)
  have : D' ∩ A = D' ∩ (D ∩ A) := by rw [← inter_assoc, inter_eq_left.2 h]
  rw [this]; exact @MeasurableSet.inter _ m _ _ hD' hA

theorem le_loc {m : MeasurableSpace Ω} {D : Set Ω} {hD : MeasurableSet[m] D} : m ≤ loc m D hD :=
  fun _ hA => @MeasurableSet.inter _ m _ _ hD hA

theorem loc_sub {m : MeasurableSpace Ω} {D : Set Ω} {hD : MeasurableSet[m] D} {A : Set Ω}
    (hA : MeasurableSet[loc m D hD] A) (h : A ⊆ D) : MeasurableSet[m] A := by
  have : MeasurableSet[m] (D ∩ A) := hA
  rwa [inter_eq_right.2 h] at this

theorem ae_mem {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (hB : MeasurableSet[aeClosure m P] B) (h : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B) :
    MeasurableSet[aeClosure m P] A := by
  obtain ⟨t, ht, hBt⟩ := hB
  refine ⟨t, ht, EventuallyEq.trans ?_ hBt⟩
  filter_upwards [h] with ω hω using propext hω
end Loc

variable {U : Window}

/-- The field is recorded by all centred tests. -/
theorem fld_le (c : ℝ) : (inferInstance : MeasurableSpace (Fld U)) ≤ ext (cen (U := U) c) ∅ := by
  have h : ∀ φ : Test U, Measurable[ext (cen (U := U) c) ∅] fun h : Fld U => h φ := fun φ => by
    have h1 : Measurable[ext (cen (U := U) c) ∅] (cen (U := U) c φ) :=
      (comap_measurable (cen (U := U) c φ)).mono
        (le_iSup (fun a : inS U (∅ : Set ℂ)ᶜ => MeasurableSpace.comap (cen (U := U) c a) inferInstance)
          ⟨φ, by rw [mem_inS, compl_empty]; exact subset_univ _⟩) le_rfl
    have h2 := h1.add_const (c * ∫ z, φ z)
    have e : (fun h : Fld U => cen (U := U) c φ h + c * ∫ z, φ z) = fun h => h φ := by
      funext h; unfold cen; ring
    rwa [e] at h2
  have h3 := (@LQGMetric.measurable_distOn_iff U (Fld U) (ext (cen (U := U) c) ∅) id).2 h
  exact fun s hs => h3 hs

/-- The cell of `s` contains `F`. -/
def Has (U : Window) (c : ℝ) (F : Window) (s : List ℕ) : Set (Fld U) :=
  {h | P38.ActiveNode U c h s ∧ F ≤ (P38.nodeState U c h s).1}

section
variable (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (c : ℝ) {F : Window} (hFU : F ≤ U) (N : Finset ℂ)
  (hN : ∀ z ∈ closure (F : Set ℂ), z ∉ N → Good F z)
include hF hU hFU hN


theorem blind_mem {C : Set (Fld U)} (hC : MeasurableSet C)
    (h : Blind (gffLaw U fun _ => c) (cen c) (F : Set ℂ) C) :
    MeasurableSet[aeClosure (ext (cen (U := U) c) (F : Set ℂ)) (gffLaw U fun _ => c)] C := by
  have := P201.gff_prob hU.2 c
  exact (cen_free hU.2 c).determined hU.2 hFU N hN (fld_le c C hC) h

omit hN in
theorem meas_has (s : List ℕ) : MeasurableSet (Has U c F s) := by
  have hs := (measurable_nodeState hF.1 U s).comp (measurable_const.prodMk measurable_id :
    Measurable fun h : Fld U => (c, h))
  have ha := (measurable_const.prodMk measurable_id : Measurable fun h : Fld U => (c, h))
    (measurableSet_activeNode hF.1 U s)
  exact ha.inter (P201.meas_wle measurable_const (measurable_fst.comp hs))

/-- The recorded sigma-algebra on fields. -/
abbrev rec (U : Window) (c : ℝ) (F : Window) : MeasurableSpace (Fld U) :=
  aeClosure (ext (cen (U := U) c) (F : Set ℂ)) (gffLaw U fun _ => c)

/-- **One layer.** On the event that the cell of `s` minus its layer contains `F`, the layer is recorded. -/
theorem layer_step (hne : (F : Set ℂ).Nonempty) (s : List ℕ)
    (hs : MeasurableSet[rec U c F] (Has U c F s)) {S : Set Layer} (hS : MeasurableSet S) :
    MeasurableSet[rec U c F] (Has U c F s ∩
      {h | F ≤ off (P38.nodeState U c h s).1 (P38.nodeLayer U c h s) ∧ P38.nodeLayer U c h s ∈ S}) := by
  rcases s.eq_nil_or_concat with h0 | h0
  · subst h0
    set C : Set Layer := {A | F ≤ off U A} ∩ S with hC
    have hCm : MeasurableSet C := (P201.meas_wle measurable_const meas_offU).inter hS
    have h1 := blind_mem hF hU c hFU N hN ((generationLayer_reveals hF hU c 0).meas hCm)
      (blind_root hF hU c C hCm fun A hA => hA.1)
    have h2 : ∀ h : Fld U, P38.nodeLayer U c h [] = generationLayer U c 0 h := fun h => by
      show twoValued U c (2 * heightGap) (2 * heightGap) (restrictField U h) = _
      rw [P202.restrict_self]; rfl
    refine @MeasurableSet.inter _ (rec U c F) _ _ hs ?_
    refine (congrArg (MeasurableSet[rec U c F]) (Set.ext fun h => ?_)).mpr h1
    show (F ≤ off U (P38.nodeLayer U c h []) ∧ P38.nodeLayer U c h [] ∈ S) ↔ _
    rw [h2]; rfl
  · have hlen : ∃ n, s.length = n + 1 := by
      obtain ⟨t, a, rfl⟩ := h0; exact ⟨t.length, by simp⟩
    obtain ⟨n, hn⟩ := hlen
    set C : Set Rec := ⋃ j, {x | idx (off U x.1) j ∧ F ≤ cel (off U x.1) j ∧
      F ≤ off (cel (off U x.1) j) (x.2 j) ∧ x.2 j ∈ S} with hC
    have hCm : MeasurableSet C := by
      refine MeasurableSet.iUnion fun j => ?_
      have m1 : Measurable fun x : Rec => off U x.1 := meas_offU.comp measurable_fst
      have m2 : Measurable fun x : Rec => cel (off U x.1) j := (meas_cel j).comp m1
      have m3 : Measurable fun x : Rec => x.2 j := (measurable_pi_apply j).comp measurable_snd
      exact (m1 (meas_idx j)).inter ((P201.meas_wle measurable_const m2).inter
        ((P201.meas_wle measurable_const (meas_off.comp (m2.prodMk m3))).inter (m3 hS)))
    have hsw : ∀ x ∈ C, F ≤ SW U univ (fun _ => True) x := by
      intro x hx z hz
      obtain ⟨j, h1, h2, h3, h4⟩ := mem_iUnion.1 hx
      obtain ⟨h5, h6, -⟩ := mem_cel.1 (h2 hz)
      exact ⟨h5, fun _ => by rw [h6]; exact (h3 hz).2⟩
    have h1 := blind_mem hF hU c hFU N hN ((meas_full hF hU c n) hCm) (blind_full hF hU c n C hCm hsw)
    refine ae_mem (m := ext (cen (U := U) c) (F : Set ℂ)) (P := gffLaw U fun _ => c) (@MeasurableSet.inter _ (rec U c F) _ _ hs h1) ?_
    filter_upwards [ae_generationCells hF hU c] with h hh
    show (h ∈ Has U c F s ∧ _) ↔ (h ∈ Has U c F s ∧ _)
    refine and_congr_right fun ha => ?_
    obtain ⟨i, hi, he⟩ := (hh n).1 s hn ha.1
    have hl : P38.nodeLayer U c h s = (full U c n h).2 i := nodeLayer_eq_generation_filler hi he
    have he1 : (P38.nodeState U c h s).1 = cel (off U (full U c n h).1) i := congrArg Prod.fst he
    have ha2 := ha.2
    show (F ≤ off (P38.nodeState U c h s).1 (P38.nodeLayer U c h s) ∧ P38.nodeLayer U c h s ∈ S) ↔
      full U c n h ∈ C
    rw [he1] at ha2
    rw [he1, hl]
    constructor
    · rintro ⟨h2, h3⟩
      exact mem_iUnion.2 ⟨i, hi, ha2, h2, h3⟩
    · intro hx
      obtain ⟨j, h2, h3, h4, h5⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz⟩ := hne
      have hij : j = i := (mem_cel.1 (h3 hz)).2.1.symm.trans (mem_cel.1 (ha2 hz)).2.1
      subst hij
      exact ⟨h4, h5⟩

theorem all_mem (hne : ¬ (F : Set ℂ).Nonempty) {C : Set (Fld U)} (hC : MeasurableSet C) :
    MeasurableSet[rec U c F] C := by
  refine ⟨C, ?_, EventuallyEq.rfl⟩
  rw [not_nonempty_iff_eq_empty.1 hne]
  exact fld_le c C hC

/-- **The record of a cell which contains `F`.** -/
theorem tree_rec (s : List ℕ) : ∃ hs : MeasurableSet[rec U c F] (Has U c F s),
    (∀ S : Set (Window × ℝ), MeasurableSet S →
      MeasurableSet[loc (rec U c F) _ hs] {h | P38.nodeState U c h s ∈ S}) ∧
    ∀ t a : List ℕ, a ≠ [] → a ++ t = s → ∀ S : Set Layer, MeasurableSet S →
      MeasurableSet[loc (rec U c F) _ hs] {h | P38.nodeLayer U c h t ∈ S} := by
  have hp : Measurable fun h : Fld U => (c, h) := measurable_const.prodMk measurable_id
  by_cases hne : (F : Set ℂ).Nonempty
  swap
  · have hs := all_mem hF hU c hFU N hN hne (meas_has hF hU c hFU s)
    refine ⟨hs, fun S hS => ?_, fun t a _ _ S hS => ?_⟩
    · exact le_loc _ (all_mem hF hU c hFU N hN hne (((measurable_nodeState hF.1 U s).comp hp) hS))
    · exact le_loc _ (all_mem hF hU c hFU N hN hne (((measurable_nodeLayer hF.1 U t).comp hp) hS))
  induction s with
  | nil =>
    have e : Has U c F [] = univ := eq_univ_of_forall fun h => ⟨trivial, hFU⟩
    have hs : MeasurableSet[rec U c F] (Has U c F []) := by rw [e]; exact @MeasurableSet.univ _ (rec U c F)
    refine ⟨hs, fun S hS => le_loc _ ?_, fun t a ha h => absurd (List.append_eq_nil_iff.1 h).1 ha⟩
    exact @MeasurableSet.const _ (rec U c F) ((U, c) ∈ S)
  | cons i s ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    -- the event that the layer of `s` misses `F`
    set D : Set (Fld U) := Has U c F s ∩
      {h | F ≤ off (P38.nodeState U c h s).1 (P38.nodeLayer U c h s)} with hD
    have hDm : MeasurableSet[rec U c F] D := by
      have := layer_step hF hU c hFU N hN hne s hs (S := univ) MeasurableSet.univ
      simpa only [mem_univ, and_true] using this
    have k1 : Measurable[loc (rec U c F) D hDm] fun h => P38.nodeState U c h s := fun S hS =>
      loc_mono (hD := hs) inter_subset_left _ (h1 S hS)
    have k2 : Measurable[loc (rec U c F) D hDm] fun h => P38.nodeLayer U c h s := fun S hS => by
      have := layer_step hF hU c hFU N hN hne s hs hS
      show MeasurableSet[rec U c F] (D ∩ _)
      refine (congrArg (MeasurableSet[rec U c F]) (Set.ext fun h => ?_)).mpr this
      show ((_ ∧ _) ∧ _) ↔ (_ ∧ _ ∧ _)
      exact and_assoc
    have k3 : Measurable[loc (rec U c F) D hDm] fun h =>
        off (P38.nodeState U c h s).1 (P38.nodeLayer U c h s) :=
      meas_off.comp ((measurable_fst.comp k1).prodMk k2)
    have hst : ∀ h : Fld U, P38.nodeState U c h (i :: s) =
        (cel (off (P38.nodeState U c h s).1 (P38.nodeLayer U c h s)) i, (P38.nodeLayer U c h s).label i) :=
      fun h => Prod.ext (cell_eq _ _ _) rfl
    have k4 : Measurable[loc (rec U c F) D hDm] fun h => P38.nodeState U c h (i :: s) := by
      simp only [hst]
      exact ((meas_cel i).comp k3).prodMk ((meas_lab i).comp k2)
    have hsub : Has U c F (i :: s) ⊆ D := by
      intro h hh
      have h3 := hh.2
      rw [hst] at h3
      have h4 := h3.trans (cel_le _ _)
      exact ⟨⟨hh.1.1, h4.trans (off_le _ _)⟩, h4⟩
    have hs' : MeasurableSet[rec U c F] (Has U c F (i :: s)) := by
      refine loc_sub (hD := hDm) (A := Has U c F (i :: s)) ?_ hsub
      have k5 : MeasurableSet[loc (rec U c F) D hDm] {h | idx (off (P38.nodeState U c h s).1
          (P38.nodeLayer U c h s)) i ∧ F ≤ (P38.nodeState U c h (i :: s)).1} :=
        @MeasurableSet.inter _ (loc (rec U c F) D hDm) _ _ (k3 (meas_idx i))
          (@P201.meas_wle _ (loc (rec U c F) D hDm) _ _ (@measurable_const _ _ _ (loc (rec U c F) D hDm) F)
            (measurable_fst.comp k4))
      show MeasurableSet[rec U c F] (D ∩ _)
      refine (congrArg (MeasurableSet[rec U c F]) (Set.ext fun h => ?_)).mpr k5
      show (h ∈ D ∧ (_ ∧ _) ∧ _) ↔ (h ∈ D ∧ _ ∧ _)
      exact and_congr_right fun hh => and_congr_left' ⟨fun h => h.2, fun h => ⟨hh.1.1, h⟩⟩
    refine ⟨hs', fun S hS => loc_mono (hD := hDm) hsub _ (k4 hS), fun t a ha hat S hS => ?_⟩
    cases a with
    | nil => exact absurd rfl ha
    | cons b a =>
      have hat' : a ++ t = s := (List.cons.inj hat).2
      by_cases ha' : a = []
      · subst ha'
        rw [List.nil_append] at hat'
        subst hat'
        exact loc_mono (hD := hDm) hsub _ (k2 hS)
      · exact loc_mono (hD := hs) (hsub.trans inter_subset_left) _ (h2 t a ha' hat' S hS)

end
end CriticalFK.P1155
