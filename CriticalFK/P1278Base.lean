import CriticalFK.P1278Sum
import CriticalFK.P1278Node

/-! P1278: freshness of one slot on the event that its shift vanishes, from freshness in the cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1278
open S10 P38 P203 P1205 P1167 P1165 P1084

/-- The wall in the slot `n`. -/
abbrev slotWall (U : Window) (c : ℝ) (n : ℕ) (h : Fld U) : S10.Wall :=
  selectedWall (signedDiskSystem U c h) n

abbrev count (U : Window) (c : ℝ) (h : Fld U) : Measure S10.Wall :=
  wallCounting (signedDiskSystem U c h)

/-- The wall system without the walls below the address `u`. -/
def pruned (U : Window) (c : ℝ) (u : List ℕ) (h : Fld U) : WallSystem := fun n =>
  match Encodable.decode₂ (List ℕ) n with
  | none => none
  | some s => if ∃ r, r ≠ [] ∧ s = r ++ u then none else signedNode U c h s

theorem slot_node {U : Window} {c : ℝ} {h : Fld U} {s : List ℕ} (hs : s ≠ [])
    (ha : ActiveNode U c h s) : slotWall U c (Encodable.encode s) h = nodeWall U c h s := by
  unfold slotWall selectedWall
  rw [signedDiskSystem_encode, signedNode, ite_eq_left ⟨hs, ha⟩]
  rfl

theorem not_below (u : List ℕ) : ¬ ∃ r, r ≠ [] ∧ u = r ++ u := by
  rintro ⟨r, hr, he⟩
  exact hr (List.self_eq_append_left.1 he)

theorem slot_pruned (U : Window) (c : ℝ) (u : List ℕ) (h : Fld U) :
    slotWall U c (Encodable.encode u) h = selectedWall (pruned U c u h) (Encodable.encode u) := by
  unfold slotWall selectedWall
  simp only [signedDiskSystem, pruned, Encodable.decode₂_encode, not_below, ite_false]

/-- A wall below the address lies in the open cell. -/
theorem below_inside {U : Window} {c : ℝ} {h : Fld U} (hf : Facts U c h) {u r : List ℕ}
    (hr : r ≠ []) (ha : ActiveNode U c h (r ++ u)) :
    (nodeWall U c h (r ++ u)).loop.trace ⊆ onSphere (nodeState U c h u).1 := by
  cases r with
  | nil => exact (hr rfl).elim
  | cons a r =>
    have hn : (a :: r) ++ u ≠ [] := List.cons_ne_nil _ _
    rw [nodeWall_loop U c h _ hn, (hf.good.jordan ⟨_, hn, ha⟩).2]
    refine frontier_subset_closure.trans ((hf.inside (r ++ u) a ha).trans (image_mono ?_))
    rw [nodeState_append]
    exact node_domain_subset_root _ _ _ r

theorem outside_pruned {U : Window} {c : ℝ} {h : Fld U} (hf : Facts U c h) {u : List ℕ}
    {V : S10.Wall} (hV : inner V = (nodeState U c h u).1) :
    outside V (count U c h) = outside V (wallCounting (pruned U c u h)) := by
  unfold outside count wallCounting
  rw [Measure.restrict_sum_of_countable, Measure.restrict_sum_of_countable]
  congr 1
  funext n
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none => simp only [signedDiskSystem, pruned, selectedWall, hd]
  | some s =>
    by_cases hs : ∃ r, r ≠ [] ∧ s = r ++ u
    · have h1 : pruned U c u h n = none := by simp only [pruned, hd, hs, ite_true]
      have h2 : signedDiskSystem U c h n = signedNode U c h s := by simp only [signedDiskSystem, hd]
      obtain ⟨r, hr, rfl⟩ := hs
      simp only [h1, Option.isSome_none, Bool.false_eq_true, ite_false, Measure.restrict_zero]
      split_ifs with h3
      · rw [h2] at h3
        have ha : r ++ u ≠ [] ∧ ActiveNode U c h (r ++ u) := by
          by_contra hn
          rw [signedNode, ite_eq_right hn] at h3
          exact absurd h3 (by simp)
        have h4 : selectedWall (signedDiskSystem U c h) n = nodeWall U c h (r ++ u) := by
          unfold selectedWall
          rw [h2, signedNode, ite_eq_left ha]
          rfl
        rw [h4, Measure.restrict_eq_zero, Measure.dirac_apply' _ (measurableSet_out V)]
        have h6 := below_inside hf hr ha.2
        rw [← hV] at h6
        exact indicator_of_notMem (fun h5 => (show ¬ _ from h5) h6) _
      · exact Measure.restrict_zero _
    · have h1 : pruned U c u h n = signedDiskSystem U c h n := by
        simp only [pruned, signedDiskSystem, hd, hs, ite_false]
      simp only [selectedWall, h1]

section Records
variable {χ : ℕ → Window → PlaneTest} {U : Window} {c : ℝ} {i : ℕ} {t : List ℕ}
  {M : Measure (Fld U)} (hM : ∀ᵐ h ∂M, Facts U c h) (hact : ∀ᵐ h ∂M, ActiveNode U c h (i :: t))
include hM hact

theorem inner_slot (hU : S43.BoundedDisk U) : ∀ᵐ h ∂M,
    inner (slotWall U c (Encodable.encode (i :: t)) h) = (nodeState U c h (i :: t)).1 := by
  filter_upwards [hM, hact] with h hf ha
  have hn := List.cons_ne_nil i t
  rw [slot_node hn ha]
  exact (inner_nodeWall hU hn ha (hf.disk _ ha) (hf.jordan ⟨_, hn, ha⟩)).2.2

theorem pruned_ev (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (hχ : IsCut χ) :
    Measurable[ev (nodeRecord χ U c i t) M] (pruned U c (i :: t)) := by
  refine (@measurable_pi_iff _ _ _ (ev (nodeRecord χ U c i t) M) _ _).2 fun n => ?_
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none =>
    simp only [pruned, hd]
    exact measurable_const
  | some s =>
    by_cases hs : ∃ r, r ≠ [] ∧ s = r ++ (i :: t)
    · simp only [pruned, hd, hs, ite_true]
      exact measurable_const
    · simp only [pruned, hd, hs, ite_false]
      exact slot_ev hM hact hF hU hχ s hs

/-- **The outside record is a function of the record of the address.** -/
theorem ext_node (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (hχ : IsCut χ) :
    extRecord χ (slotWall U c (Encodable.encode (i :: t))) (fun h => h) (count U c) ≤
      ev (nodeRecord χ U c i t) M := by
  have hP := pruned_ev hM hact hF hU hχ
  have hW : Measurable[ev (nodeRecord χ U c i t) M]
      (slotWall U c (Encodable.encode (i :: t))) := by
    rw [show slotWall U c (Encodable.encode (i :: t)) = fun h =>
      selectedWall (pruned U c (i :: t) h) (Encodable.encode (i :: t)) from
        funext fun h => slot_pruned U c (i :: t) h]
    exact (P208.measurable_selectedWall _).comp hP
  refine sup_le (sup_le (measurable_iff_comap_le.1 hW) (measurable_iff_comap_le.1 ?_))
    (iSup_le fun φ => measurable_iff_comap_le.1 ?_)
  · refine ev_congr (g := fun h => outside (slotWall U c (Encodable.encode (i :: t)) h)
      (wallCounting (pruned U c (i :: t) h))) ?_ ?_
    · intro E hE
      have h1 := measurable_outside hE
      exact (hW.prodMk hP) h1
    · filter_upwards [hM, inner_slot hM hact hU] with h hf hi
      exact outside_pruned hf hi
  · refine ev_of (rec_part hM hact φ) ?_
    filter_upwards [inner_slot hM hact hU] with h hi
    rw [hi]

theorem lay_node (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (hχ : IsCut χ)
    (hl : ∀ᵐ h ∂M, layerAt (slotWall U c (Encodable.encode (i :: t))) (fun h => h) h =
      nodeLayer U c h (i :: t)) :
    layerRecord χ (slotWall U c (Encodable.encode (i :: t))) (fun h => h) (count U c) ≤
      ev (nodeRecord χ U c i t ⊔
        MeasurableSpace.comap (fun h => nodeLayer U c h (i :: t)) inferInstance) M := by
  refine sup_le ((ext_node hM hact hF hU hχ).trans ?_) (measurable_iff_comap_le.1 ?_)
  · rintro E ⟨E', hE', he⟩
    exact ⟨E', (le_sup_left : nodeRecord χ U c i t ≤ _) E' hE', he⟩
  · exact ev_of (measurable_iff_comap_le.2 le_sup_right) hl

end Records

/-- An identity on the record passes to the event of a recorded shift. -/
theorem clause {X : Type} {ℰ : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
    {A Z Z' : Set X} (hZA : Z ⊆ A) (hZ : MeasurableSet Z) (hZ' : MeasurableSet Z')
    (hZr : MeasurableSet[ℰ] Z') (hZe : Z =ᵐ[μ.restrict A] Z') {f g f₀ g₀ : X → ℂ}
    (h : ∀ E : Set X, MeasurableSet[ℰ] E →
      (∫ x in E, f₀ x ∂μ.restrict A) = ∫ x in E, g₀ x ∂μ.restrict A)
    (hf : ∀ᵐ x ∂μ.restrict Z, f x = f₀ x) (hg : ∀ᵐ x ∂μ.restrict Z, g x = g₀ x)
    {E : Set X} (hE : MeasurableSet[ev ℰ (μ.restrict Z)] E) :
    (∫ x in E, f x ∂μ.restrict Z) = ∫ x in E, g x ∂μ.restrict Z := by
  obtain ⟨E', hE', he⟩ := hE
  rw [setIntegral_congr_set he, setIntegral_congr_set he, integral_congr_ae (ae_restrict_of_ae hf),
    integral_congr_ae (ae_restrict_of_ae hg)]
  have h1 : μ.restrict Z = (μ.restrict A).restrict Z' := by
    rw [← Measure.restrict_congr_set hZe, Measure.restrict_restrict hZ, inter_eq_left.2 hZA]
  rw [h1, Measure.restrict_restrict' hZ']
  exact h _ (@MeasurableSet.inter _ ℰ _ _ hE' hZr)

/-- **One slot on the event that its shift vanishes.** -/
theorem base (hF : S43.U6_1a) {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (hN : NodeFresh χ)
    {U : Window} (hU : S43.BoundedDisk U) (m : ℤ) (i : ℕ) (t : List ℕ) :
    Piece χ (slotWall U (integerHeight m) (Encodable.encode (i :: t))) (fun h => h)
      (count U (integerHeight m)) ((gffLaw U fun _ => integerHeight m).restrict
        {h | ActiveNode U (integerHeight m) h (i :: t) ∧
          nodeShift U (integerHeight m) h (i :: t) = 0}) := by
  set c := integerHeight m with hc
  set μ := gffLaw U fun _ => c with hμ
  set A : Set (Fld U) := {h | ActiveNode U c h (i :: t)} with hA
  set Z : Set (Fld U) := {h | ActiveNode U c h (i :: t) ∧ nodeShift U c h (i :: t) = 0} with hZ
  let Z' : Set (Fld U) := {h | shiftAt (stateOf U c (gen U c h) t) (stateOf U c (gen U c h) (i :: t)) = 0}
  have hfa := ae_facts hF hU c
  have mA : MeasurableSet A := measurable_prodMk_left (measurableSet_activeNode hF.1 U (i :: t))
  have hst (s : List ℕ) : Measurable fun h : Fld U => nodeState U c h s :=
    (measurable_nodeState hF.1 U s).comp measurable_prodMk_left
  have mZ : MeasurableSet Z := by
    refine mA.inter (?_ : MeasurableSet {h : Fld U | nodeShift U c h (i :: t) = 0})
    have ha := (hst t).snd
    have hb := (hst (i :: t)).snd
    exact (((measurable_of_countable fun n : ℤ => integerHeight (n % 4)).comp
      ((ha.add hb).div_const (2 * heightGap)).floor).sub ((ha.add hb).div_const 2))
        (measurableSet_singleton 0)
  have rZ : MeasurableSet[P1013.generationPast U c t.length] Z' :=
    @measurable_shiftOf (Fld U) (P1013.generationPast U c t.length) U (gen U c) c i t
      (gen_past (t := t) (s := i :: t) le_rfl) _ (measurableSet_singleton 0)
  have mZ' : MeasurableSet Z' := past_le hF hU c _ _ rZ
  have hZe : Z =ᵐ[μ.restrict A] Z' := by
    filter_upwards [ae_restrict_of_ae hfa, ae_restrict_mem mA] with h hf ha
    have h1 := (read_of hf (i :: t)).2 ha
    have h2 := (read_of hf t).2 ha.1
    have h3 : nodeShift U c h (i :: t) =
        shiftAt (stateOf U c (gen U c h) t) (stateOf U c (gen U c h) (i :: t)) := by
      rw [← h1, ← h2]; rfl
    exact propext ⟨fun h => h3.symm.trans h.2, fun h => ⟨ha, h3.trans h⟩⟩
  have hM : ∀ᵐ h ∂μ.restrict Z, Facts U c h := ae_restrict_of_ae hfa
  have hZm := ae_restrict_mem (μ := μ) mZ
  have hact : ∀ᵐ h ∂μ.restrict Z, ActiveNode U c h (i :: t) := hZm.mono fun h hh => hh.1
  have hin := inner_slot hM hact hU
  have hda : ∀ᵐ h ∂μ.restrict Z, innerDatum (slotWall U c (Encodable.encode (i :: t)) h) =
      (nodeState U c h (i :: t)).2 := by
    filter_upwards [hM, hZm] with h hf hh
    have hn := List.cons_ne_nil i t
    rw [slot_node hn hh.1, (innerDatum_nodeWall hU hf.good.steps hh.1 (hf.disk _ hh.1)
      (hf.jordan ⟨_, hn, hh.1⟩)).1, hh.2, add_zero]
  have hla : ∀ᵐ h ∂μ.restrict Z, layerAt (slotWall U c (Encodable.encode (i :: t)))
      (fun h => h) h = nodeLayer U c h (i :: t) := by
    filter_upwards [hin, hda] with h h1 h2
    unfold layerAt
    rw [h1, h2]
    rfl
  obtain ⟨n1, n2, n3⟩ := hN U hU c i t
  have hr : P1013.generationPast U c t.length ≤ nodeRecord χ U c i t := le_sup_left
  refine ⟨fun φ => ?_, fun E hE φ => ?_, fun E hE φ => ?_⟩
  · have h1 : ∀ᵐ h ∂μ.restrict Z, Tendsto (fun k => h (cutT φ (χ k (nodeState U c h (i :: t)).1)))
        atTop (𝓝 (inn χ (nodeState U c h (i :: t)).1 φ h)) :=
      ae_mono (Measure.restrict_mono (fun h hh => hh.1) le_rfl) (n1 φ)
    filter_upwards [h1, hin] with h h2 h3
    rw [h3]
    exact h2
  · refine clause (fun h hh => hh.1) mZ mZ' (hr _ rZ) hZe (fun E hE => n2 E hE φ) ?_ ?_
      (ext_node hM hact hF hU hχ E hE)
    · filter_upwards [hin] with h h1
      simp only [lhs, h1]
    · filter_upwards [hin, hda] with h h1 h2
      simp only [rhs1, h1, h2]
  · refine clause (ℰ := nodeRecord χ U c i t ⊔
        MeasurableSpace.comap (fun h => nodeLayer U c h (i :: t)) inferInstance)
      (fun h hh => hh.1) mZ mZ' ((le_sup_left : nodeRecord χ U c i t ≤ _) _ (hr _ rZ)) hZe
      (fun E hE => n3 E hE φ) ?_ ?_ (lay_node hM hact hF hU hχ hla E hE)
    · filter_upwards [hin] with h h1
      simp only [lhs, h1]
    · filter_upwards [hin, hla] with h h1 h2
      simp only [rhs2, h1, h2]

end CriticalFK.P1278
