import CriticalFK.P201Stage

/-! P201: filling the cell with name `N`, in a fibre. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

variable {U : Window} {Sel : Set ℝ} {B : ℝ}

/-- The other cells. -/
def rest (W : Window) (N : ℕ) : Window :=
  ⟨{z | z ∈ W ∧ ix W z ≠ N}, by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [(cel W (ix W z)).isOpen.mem_nhds (mem_cel_ix hz.1)] with w hw
    obtain ⟨h4, h5, -⟩ := mem_cel.1 hw
    exact ⟨h4, by rw [h5]; exact hz.2⟩⟩

theorem mem_rest {W : Window} {N : ℕ} {z : ℂ} : z ∈ rest W N ↔ z ∈ W ∧ ix W z ≠ N := Iff.rfl

theorem act_succ {a : Layer} {N i : ℕ} (h : i ≠ N) :
    Act Sel (· < N + 1) a i ↔ Act Sel (· < N) a i := by
  unfold Act
  exact and_congr_left fun _ => ⟨fun h' => lt_of_le_of_ne (Nat.lt_succ_iff.1 h') h, fun h' => h'.trans N.lt_succ_self⟩

theorem act_self {a : Layer} {N : ℕ} : ¬ Act Sel (· < N) a N := fun h => lt_irrefl _ h.1

theorem SM_ne {x : Rec} {N : ℕ} {s : Layer} {z : ℂ} (h : z ∈ off U x.1 → ix (off U x.1) z ≠ N) :
    SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) z = SM U Sel B (· < N) x z := by
  unfold SM
  by_cases hz : z ∈ off U x.1
  · simp only [hz, ite_true, act_succ (h hz), Function.update_of_ne (h hz)]
  · simp only [hz, ite_false]

theorem SW_ne {x : Rec} {N : ℕ} {s : Layer} {z : ℂ} (h : z ∈ off U x.1 → ix (off U x.1) z ≠ N) :
    z ∈ SW U Sel (· < N + 1) (x.1, Function.update x.2 N s) ↔ z ∈ SW U Sel (· < N) x := by
  rw [mem_SW, mem_SW]
  refine and_congr_right fun hz => ?_
  simp only [act_succ (h hz), Function.update_of_ne (h hz)]

theorem SM_cell {x : Rec} {N : ℕ} (hs : x.1.label N ∈ Sel) {s : Layer} {z : ℂ}
    (hz : z ∈ cel (off U x.1) N) : SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) z =
      clip B (layerMean (cel (off U x.1) N) s z) := by
  obtain ⟨h1, h2, -⟩ := mem_cel.1 hz
  have h3 : Act Sel (· < N + 1) x.1 N := ⟨N.lt_succ_self, hs⟩
  unfold SM
  simp only [h1, ite_true, h2, h3, Function.update_self]

theorem SM_cell0 {x : Rec} {N : ℕ} {z : ℂ} (hz : z ∈ cel (off U x.1) N) :
    SM U Sel B (· < N) x z = clip B (x.1.label N) := by
  obtain ⟨h1, h2, -⟩ := mem_cel.1 hz
  unfold SM
  simp only [h1, ite_true, h2, act_self, ite_false]

theorem SW_cell {x : Rec} {N : ℕ} (hs : x.1.label N ∈ Sel) {s : Layer} {z : ℂ}
    (hz : z ∈ cel (off U x.1) N) : z ∈ SW U Sel (· < N + 1) (x.1, Function.update x.2 N s) ↔
      z ∈ off (cel (off U x.1) N) s := by
  obtain ⟨h1, h2, -⟩ := mem_cel.1 hz
  have h3 : Act Sel (· < N + 1) x.1 N := ⟨N.lt_succ_self, hs⟩
  rw [mem_SW, mem_off]
  simp only [h2, h3, Function.update_self, forall_const]
  exact ⟨fun h => ⟨hz, h.2⟩, fun h => ⟨h1, h.2⟩⟩

theorem SW_cell0 {x : Rec} {N : ℕ} {z : ℂ} (hz : z ∈ cel (off U x.1) N) :
    z ∈ SW U Sel (· < N) x := by
  obtain ⟨h1, h2, -⟩ := mem_cel.1 hz
  exact ⟨h1, fun h => absurd (h2 ▸ h) act_self⟩

/-- A cell which is not filled. -/
theorem fib_skip {x : Rec} {N : ℕ} (h : ¬ (idx (off U x.1) N ∧ x.1.label N ∈ Sel)) (s0 : Layer) :
    FibStep (SM U Sel B (· < N) x) (SW U Sel (· < N) x) (fun _ : Fld U => s0)
      (fun s => SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s))
      (fun s => SW U Sel (· < N + 1) (x.1, Function.update x.2 N s)) := by
  have h0 : ∀ z, z ∈ off U x.1 → ix (off U x.1) z = N → x.1.label N ∉ Sel := fun z hz he hs =>
    h ⟨he ▸ (ix_spec hz).1, hs⟩
  have eM : ∀ s, SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) = SM U Sel B (· < N) x := by
    intro s; funext z
    by_cases hz : z ∈ off U x.1 ∧ ix (off U x.1) z = N
    · have h1 := h0 z hz.1 hz.2
      have h2 : ¬ Act Sel (· < N + 1) x.1 N := fun h => h1 h.2
      unfold SM
      simp only [hz.1, ite_true, hz.2, h2, act_self, ite_false]
    · exact SM_ne fun h1 h2 => hz ⟨h1, h2⟩
  have eW : ∀ s, SW U Sel (· < N + 1) (x.1, Function.update x.2 N s) = SW U Sel (· < N) x := by
    intro s; ext z
    show z ∈ SW _ _ _ _ ↔ z ∈ SW _ _ _ _
    by_cases hz : z ∈ off U x.1 ∧ ix (off U x.1) z = N
    · have h1 := h0 z hz.1 hz.2
      have h2 : ¬ Act Sel (· < N + 1) x.1 N := fun h => h1 h.2
      rw [mem_SW, mem_SW]
      simp only [hz.2, h2, act_self, false_imp_iff]
    · exact SW_ne fun h1 h2 => hz ⟨h1, h2⟩
  intro κ hκ hc C hC φ
  simp only [eM, eW]
  by_cases hs : s0 ∈ C
  · have : (fun _ : Fld U => s0) ⁻¹' C = univ := eq_univ_of_forall fun _ => hs
    rw [this, setIntegral_univ, setIntegral_univ, hc φ, integral_const]; simp
  · have : (fun _ : Fld U => s0) ⁻¹' C = ∅ := eq_empty_of_forall_notMem fun _ => hs
    rw [this]; simp

/-- A cell which is filled. -/
theorem fib_fill (hU : Bornology.IsBounded (points U)) (hB : 0 ≤ B) (hSel : MeasurableSet Sel)
    {x : Rec} {N : ℕ} (hs : x.1.label N ∈ Sel) (hb : |x.1.label N| ≤ B)
    {V : Window} (hV : V = cel (off U x.1) N) {H : Fld V → Layer} (hH : Measurable H)
    (hR : Reveals V (x.1.label N) H (fun s z => clip B (layerMean V s z)) (off V)) :
    FibStep (SM U Sel B (· < N) x) (SW U Sel (· < N) x)
      (fun T : Fld U => H (restrictField V T))
      (fun s => SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s))
      (fun s => SW U Sel (· < N + 1) (x.1, Function.update x.2 N s)) := by
  intro κ hκ hc C hC φ
  have hVU : V ≤ U := by rw [hV]; exact (cel_le _ _).trans (off_le _ _)
  have hin : ∀ {z : ℂ}, z ∈ off U x.1 → ix (off U x.1) z = N → z ∈ (V : Set ℂ) := fun {z} h1 h2 => by
    rw [hV, ← h2]; exact mem_cel_ix h1
  have hc0 : ∀ {z : ℂ}, z ∈ (V : Set ℂ) → z ∈ cel (off U x.1) N := fun {z} h => by rw [← hV]; exact h
  set W := SW U Sel (· < N) x with hWd
  have hWU : W ≤ U := (SW_le x).trans (off_le _ _)
  set D : Window := W ⊓ rest (off U x.1) N with hD
  have hDU : D ≤ U := inf_le_left.trans hWU
  have hDV : Disjoint (D : Set ℂ) V := by
    rw [disjoint_left]; intro z h1 h2; exact h1.2.2 (mem_cel.1 (hc0 h2)).2.1
  have hWe : (W : Set ℂ) = (D : Set ℂ) ∪ V := by
    ext z; constructor
    · intro hz
      by_cases h : ix (off U x.1) z = N
      · exact Or.inr (hin (SW_le x hz) h)
      · exact Or.inl ⟨hz, SW_le x hz, h⟩
    · rintro (h | h)
      · exact h.1
      · exact SW_cell0 (hc0 h)
  have hP := presc_stage (p := (· < N)) hU hSel hB
  have hPV : ∀ s, off V s ≤ V := off_le V
  have h1 := splice hU hWU hDU hVU hDV hWe (hP.mz x) (hP.bd x) (ℓ := x.1.label N)
    (fun z hz => by rw [SM_cell0 (hc0 hz), clip_eq hb]) hc hH
    (n := fun s z => clip B (layerMean V s z)) (N := off V)
    (fun s => clip_meas.comp (meas_lm measurable_const measurable_const measurable_id))
    (fun s z => clip_abs hB _) hPV hR
    (fun φ => by
      have hm : Measurable fun q : Layer × ℂ =>
          (V : Set ℂ).indicator (fun z => clip B (layerMean V q.1 z)) q.2 := by
        have h2 : MeasurableSet {q : Layer × ℂ | q.2 ∈ (V : Set ℂ)} := measurable_snd V.isOpen.measurableSet
        exact Measurable.ite h2 (clip_meas.comp (meas_lm measurable_const measurable_fst measurable_snd))
          measurable_const
      refine meas_eq (meas_int hm φ) fun s => ?_
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (V : Set ℂ)
      · simp only [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz, zero_mul])
    (fun φ => by
      refine meas_eq ((meas_gv hU φ).comp (meas_offU (U := V))) fun s => ?_
      show _ = gv ((off V s ⊓ U : Window) : Set ℂ) φ
      rw [inf_eq_left.2 ((hPV s).trans hVU)]) C hC φ
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  set s := H (restrictField V T)
  have eM : (∫ z, (V : Set ℂ)ᶜ.indicator (fun z => SM U Sel B (· < N) x z * φ z) z) +
      ∫ z, (V : Set ℂ).indicator (fun z => clip B (layerMean V s z) * φ z) z =
      ∫ z, SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) z * φ z := by
    have i1 : Integrable ((V : Set ℂ)ᶜ.indicator fun z => SM U Sel B (· < N) x z * φ z) :=
      (mul_int (hP.mz x) (hP.bd x) φ).indicator V.isOpen.measurableSet.compl
    have i2 : Integrable ((V : Set ℂ).indicator fun z => clip B (layerMean V s z) * φ z) :=
      (mul_int (clip_meas.comp (meas_lm measurable_const measurable_const measurable_id))
        (fun z => clip_abs hB _) φ).indicator V.isOpen.measurableSet
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ + _ = SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) z * φ z
    by_cases hz : z ∈ (V : Set ℂ)
    · rw [indicator_of_notMem (notMem_compl_iff.2 hz), indicator_of_mem hz, zero_add,
        SM_cell hs (hc0 hz), hV]
    · rw [indicator_of_mem (show z ∈ (V : Set ℂ)ᶜ from hz), indicator_of_notMem hz, add_zero,
        SM_ne fun h1 h2 => hz (hin h1 h2)]
  have eW : (SW U Sel (· < N + 1) (x.1, Function.update x.2 N s) : Set ℂ) = (D : Set ℂ) ∪ off V s := by
    ext z
    by_cases hz : z ∈ (V : Set ℂ)
    · refine (SW_cell hs (hc0 hz)).trans ?_
      rw [← hV]
      refine ⟨Or.inr, ?_⟩
      rintro (h | h)
      · exact absurd hz (disjoint_left.1 hDV h)
      · exact h
    · have h3 : z ∈ off U x.1 → ix (off U x.1) z ≠ N := fun h1 h2 => hz (hin h1 h2)
      refine (SW_ne h3).trans ⟨fun h => Or.inl ⟨h, SW_le x h, h3 (SW_le x h)⟩, ?_⟩
      rintro (h | h)
      · exact h.1
      · exact absurd (hPV s h) hz
  show charGaussian _ _ = charGaussian (∫ z, SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) z * φ z)
    (gv (SW U Sel (· < N + 1) (x.1, Function.update x.2 N s) : Set ℂ) φ)
  rw [← eM, eW, gv_union hU (hDV.mono_right (hPV s)) hDU ((hPV s).trans hVU)]

end CriticalFK.P201
