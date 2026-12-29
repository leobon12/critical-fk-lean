import CriticalFK.P1278Read
import CriticalFK.P1165Node
import CriticalFK.P1165Weights
import CriticalFK.P38NestedContainment

/-! P1278: every wall which is not inside the cell of an address is, up to null sets, a function of
the record of this address. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1278
open S10 P38 P203 P1205 P1167 P1165

/-- What is used of almost every sample. -/
structure Facts (U : Window) (c : ℝ) (h : Fld U) : Prop where
  good : Good U c h
  disk : ∀ s, ActiveNode U c h s → S43.BoundedDisk (nodeState U c h s).1
  jordan : ∀ s : ActiveIndex U c h, JordanTrace (windowBoundary (nodeState U c h s).1)
  inside : ChildClosureInside U c h

theorem ae_facts (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), Facts U c h := by
  filter_upwards [ae_good hF hU c, s43_ae_node_boundedDisk hF hU c, s43_ae_node_jordanTrace hF hU c,
    ae_childClosureInside hF.1 hU c] with h h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

section Gens
variable {U : Window} {c : ℝ} {t : List ℕ}

/-- The generations of a sample. -/
abbrev gen (U : Window) (c : ℝ) (h : Fld U) (m : ℕ) : Layer := generationLayer U c m h

theorem gen_past {s : List ℕ} (hs : s.length ≤ t.length + 1) (m : ℕ) (hm : m < s.length) :
    Measurable[P1013.generationPast U c t.length] fun h => gen U c h m :=
  measurable_layer_past U c (by omega)

theorem state_past {s : List ℕ} (hs : s.length ≤ t.length + 1) :
    Measurable[P1013.generationPast U c t.length] fun h => stateOf U c (gen U c h) s :=
  @measurable_stateOf (Fld U) (P1013.generationPast U c t.length) U (gen U c) c s (gen_past hs)

theorem act_past {s : List ℕ} (hs : s.length ≤ t.length + 1) :
    MeasurableSet[P1013.generationPast U c t.length] {h | ActOf U c (gen U c h) s} :=
  @measurableSet_actOf (Fld U) (P1013.generationPast U c t.length) U (gen U c) c s (gen_past hs)

theorem read_of {h : Fld U} (hf : Facts U c h) (s : List ℕ) :
    (ActiveNode U c h s ↔ ActOf U c (gen U c h) s) ∧
      (ActiveNode U c h s → nodeState U c h s = stateOf U c (gen U c h) s) :=
  node_read hf.good.cells s

theorem stateOf_le (c : ℝ) (A : ℕ → Layer) (s : List ℕ) : (stateOf U c A s).1 ≤ U := by
  cases s with
  | nil => exact le_rfl
  | cons i t => exact (P201.cel_le _ _).trans (P201.off_le _ _)

/-- The wall of an address in the past. -/
theorem near_past (hU : Bornology.IsBounded (points U)) {a : ℕ} {s : List ℕ}
    (hs : (a :: s).length ≤ t.length + 1) :
    Measurable[P1013.generationPast U c t.length] fun h => if ActOf U c (gen U c h) (a :: s) then
      some (wallAt a (stateOf U c (gen U c h) s) (stateOf U c (gen U c h) (a :: s))) else none :=
  Measurable.ite (act_past hs) (measurable_someWall.comp
    (@measurable_wallOf (Fld U) (P1013.generationPast U c t.length) U (gen U c) hU c a s
      (gen_past hs))) measurable_const

theorem near_eq {h : Fld U} (hf : Facts U c h) (a : ℕ) (s : List ℕ) :
    signedNode U c h (a :: s) = if ActOf U c (gen U c h) (a :: s) then
      some (wallAt a (stateOf U c (gen U c h) s) (stateOf U c (gen U c h) (a :: s))) else none := by
  have h1 := read_of hf (a :: s)
  unfold signedNode
  by_cases ha : ActiveNode U c h (a :: s)
  · rw [ite_eq_left ⟨List.cons_ne_nil a s, ha⟩, ite_eq_left (h1.1.1 ha), nodeWall_cons, h1.2 ha,
      (read_of hf s).2 ha.1]
  · rw [ite_eq_right fun h => ha h.2, ite_eq_right fun h => ha (h1.1.2 h)]

end Gens

section Far
variable {χ : ℕ → Window → PlaneTest} {U : Window} {c : ℝ} {i : ℕ} {t : List ℕ}

/-- The cell of another address, empty if the address is not active. -/
def other (U : Window) (c : ℝ) (v : List ℕ) (h : Fld U) : Window :=
  if ActOf U c (gen U c h) v then (stateOf U c (gen U c h) v).1 else ⊥

/-- The code of the field in the cell of the address `v`. -/
def code (χ : ℕ → Window → PlaneTest) (U : Window) (c : ℝ) (v : List ℕ) (h : Fld U) :
    (ℕ → ℝ) × (ℝ × ℝ) × (LQGMetric.CoordJ × ℕ → ℝ) :=
  (wcode (other U c v h), ((stateOf U c (gen U c h) v).2,
    if ActOf U c (gen U c h) v then 1 else 0), fun p => h (tst χ U (other U c v h) p.1 p.2))

theorem other_past {v : List ℕ} (hv : v.length ≤ t.length + 1) :
    Measurable[P1013.generationPast U c t.length] (other U c v) :=
  Measurable.ite (act_past hv) (state_past hv).fst measurable_const

theorem other_le (v : List ℕ) (h : Fld U) : other U c v h ≤ U := by
  unfold other
  split_ifs
  · exact stateOf_le c _ v
  · exact bot_le

theorem code_eq {v : List ℕ} {h k : Fld U} (he : code χ U c v h = code χ U c v k) :
    other U c v h = other U c v k ∧ (stateOf U c (gen U c h) v).2 = (stateOf U c (gen U c k) v).2 ∧
      (ActOf U c (gen U c h) v ↔ ActOf U c (gen U c k) v) ∧
      ∀ j n, h (tst χ U (other U c v h) j n) = k (tst χ U (other U c v k) j n) := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg (fun x => x.2.1.1) he
  have h3 := congrArg (fun x => x.2.1.2) he
  have h4 := congrArg (fun x => x.2.2) he
  refine ⟨wcode_inj h1, h2, ?_, fun j n => congrFun h4 (j, n)⟩
  simp only [code] at h3
  split_ifs at h3 with a b b
  · exact ⟨fun _ => b, fun _ => a⟩
  · norm_num at h3
  · norm_num at h3
  · exact ⟨fun h => (a h).elim, fun h => (b h).elim⟩

theorem code_measurable (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (hχ : IsCut χ) (v : List ℕ)
    (hv : v.length ≤ t.length + 1) : Measurable (code χ U c v) := by
  have hle := past_le hF hU c t.length
  have hO : Measurable (other U c v) := (other_past hv).mono hle le_rfl
  exact (measurable_wcode.comp hO).prodMk (((state_past hv).mono hle le_rfl).snd.prodMk
    (Measurable.ite (hle _ (act_past hv)) measurable_const measurable_const) |>.prodMk
    (measurable_pi_iff.2 fun p => measurable_at hχ hO (F := fun ψ h => h ψ)
      LQGMetric.measurable_distOn_apply _ _))

/-- Fields with the same code have the same wall below `v`. -/
theorem far_sat (hU : S43.BoundedDisk U) (hχ : IsCut χ) {v r : List ℕ} (hr : r ≠ []) {h k : Fld U}
    (hf : Facts U c h) (kf : Facts U c k) (he : code χ U c v h = code χ U c v k) :
    signedNode U c h (r ++ v) = signedNode U c k (r ++ v) := by
  obtain ⟨h1, h2, h3, h4⟩ := code_eq he
  unfold signedNode
  by_cases ha : ActOf U c (gen U c h) v
  · have hb := h3.1 ha
    have hh := (read_of hf v).1.2 ha
    have hk := (read_of kf v).1.2 hb
    have h5 : other U c v h = (nodeState U c h v).1 := by
      rw [(read_of hf v).2 hh]; exact ite_eq_left ha
    have h6 : other U c v k = (nodeState U c k v).1 := by
      rw [(read_of kf v).2 hk]; exact ite_eq_left hb
    have hs : nodeState U c h v = nodeState U c k v := by
      refine Prod.ext (by rw [← h5, ← h6, h1]) ?_
      rw [(read_of hf v).2 hh, (read_of kf v).2 hk, h2]
    have h7 : restrictField (nodeState U c k v).1 h = restrictField (nodeState U c k v).1 k := by
      refine restrict_eq hχ (node_domain_subset_root U c k v) (kf.disk v hk).2 fun j n => ?_
      rw [← h6]
      have := h4 j n
      rwa [h1] at this
    have h8 : ActiveNode U c h (r ++ v) ↔ ActiveNode U c k (r ++ v) := by
      rw [activeNode_append, activeNode_append, hs, h7]
      exact ⟨fun h => ⟨hk, h.2⟩, fun h => ⟨hh, h.2⟩⟩
    have h9 : nodeWall U c h (r ++ v) = nodeWall U c k (r ++ v) := by
      rw [nodeWall_append _ _ _ hr, nodeWall_append _ _ _ hr, hs, h7]
    simp only [h8, h9]
  · have hb : ¬ ActOf U c (gen U c k) v := fun hb => ha (h3.2 hb)
    rw [ite_eq_right, ite_eq_right]
    · exact fun h => hb ((read_of kf v).1.1 ((activeNode_append U c k r v).1 h.2).1)
    · exact fun h' => ha ((read_of hf v).1.1 ((activeNode_append U c h r v).1 h'.2).1)

variable {M : Measure (Fld U)} (hM : ∀ᵐ h ∂M, Facts U c h)
  (hact : ∀ᵐ h ∂M, ActiveNode U c h (i :: t))
include hM hact

/-- The cell of the address itself. -/
theorem cell_ev : ∀ᵐ h ∂M, nodeState U c h (i :: t) = stateOf U c (gen U c h) (i :: t) := by
  filter_upwards [hM, hact] with h h1 h2
  exact (read_of h1 _).2 h2

theorem rec_part (φ : Test U) : Measurable[nodeRecord χ U c i t]
    fun h : Fld U => h φ - inn χ (nodeState U c h (i :: t)).1 φ h :=
  measurable_iff_comap_le.2 (le_trans (le_iSup (fun φ : Test U => MeasurableSpace.comap
    (fun h : Fld U => h φ - inn χ (nodeState U c h (i :: t)).1 φ h) inferInstance) φ) le_sup_right)

/-- The code of another cell of the same generation is recorded. -/
theorem code_ev (hχ : IsCut χ) {v : List ℕ} (hv : v.length = t.length + 1) (hne : v ≠ i :: t) :
    Measurable[ev (nodeRecord χ U c i t) M] (code χ U c v) := by
  have hp : P1013.generationPast U c t.length ≤ nodeRecord χ U c i t := le_sup_left
  have hO : Measurable[nodeRecord χ U c i t] (other U c v) := (other_past hv.le).mono hp le_rfl
  have hq : nodeRecord χ U c i t ≤ ev (nodeRecord χ U c i t) M := le_eventuallyMeasurableSpace
  have h1 : Measurable[ev (nodeRecord χ U c i t) M] fun h => wcode (other U c v h) :=
    measurable_wcode.comp (hO.mono hq le_rfl)
  have h2 : Measurable[ev (nodeRecord χ U c i t) M] fun h => (stateOf U c (gen U c h) v).2 :=
    ((state_past hv.le).snd).mono (hp.trans hq) le_rfl
  have h3 : Measurable[ev (nodeRecord χ U c i t) M]
      fun h => if ActOf U c (gen U c h) v then (1 : ℝ) else 0 :=
    Measurable.ite (hq _ (hp _ (act_past hv.le))) measurable_const measurable_const
  refine h1.prodMk ((h2.prodMk h3).prodMk
    ((@measurable_pi_iff _ _ _ (ev (nodeRecord χ U c i t) M) _ _).2 fun p => ?_))
  refine ev_of (measurable_at hχ hO
    (F := fun ψ h => h ψ - inn χ (nodeState U c h (i :: t)).1 ψ h) (rec_part hM hact)
      (LQGMetric.comb U p.1) p.2) ?_
  filter_upwards [hM, hact] with h hf ha
  have hd : Disjoint (points (other U c v h)) (points (nodeState U c h (i :: t)).1) := by
    unfold other
    split_ifs with hav
    · have hv' := (read_of hf v).1.2 hav
      rw [← (read_of hf v).2 hv']
      exact disjoint_left.2 fun z hz hw =>
        hne (active_unique hf.good.cells v (i :: t) hv hv' ha z hz hw)
    · exact disjoint_left.2 fun z hz => hz.elim
  show h (tst χ U (other U c v h) p.1 p.2) = h (tst χ U (other U c v h) p.1 p.2) -
    inn χ (nodeState U c h (i :: t)).1 (tst χ U (other U c v h) p.1 p.2) h
  rw [inn_off hχ hd (tst_off hχ U _ _ _), sub_zero]

/-- **The wall of every address which is not below the cell.** -/
theorem slot_ev (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (hχ : IsCut χ) (s : List ℕ)
    (hs : ¬ ∃ r, r ≠ [] ∧ s = r ++ (i :: t)) :
    Measurable[ev (nodeRecord χ U c i t) M] fun h => signedNode U c h s := by
  have hp : P1013.generationPast U c t.length ≤ nodeRecord χ U c i t := le_sup_left
  by_cases hl : s.length ≤ t.length + 1
  · cases s with
    | nil =>
      refine ev_of (g := fun _ => none) measurable_const (ae_of_all _ fun h => ?_)
      exact ite_eq_right fun h => h.1 rfl
    | cons a s =>
      exact ev_of ((near_past hU.2 hl).mono hp le_rfl) (hM.mono fun h hf => near_eq hf a s)
  · have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _
    have hrv := (List.take_append_drop (s.length - (t.length + 1)) s).symm
    set r := s.take (s.length - (t.length + 1)) with hr
    set v := s.drop (s.length - (t.length + 1)) with hv
    have hvl : v.length = t.length + 1 := by rw [hv, List.length_drop]; omega
    have hr0 : r ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [hr, List.length_take, List.length_nil] at this
      omega
    have hne : v ≠ i :: t := fun h => hs ⟨r, hr0, by rw [← h]; exact hrv⟩
    rw [hrv]
    exact read_code (Φ := code χ U c v) (code_measurable hF hU hχ v hvl.le)
      ((measurable_signedNode hF.1 hU.2 (r ++ v)).comp measurable_prodMk_left) hM
      (fun h hf k kf he => far_sat hU hχ hr0 hf kf he) (code_ev hM hact hχ hvl hne)

end Far
end CriticalFK.P1278
