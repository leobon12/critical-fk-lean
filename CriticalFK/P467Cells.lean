import CriticalFK.P467Nest
import CriticalFK.P467First

/-! P467, part 26: **`S44.Q14_cells`**: given the lengths of ALL beads the disks are independent. The data of all levels are the limit of the data `DD m`:
two finite measures on the lengths agree on boxes, and a box sees finitely many beads. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

abbrev Ad := Side × List ℕ
/-- Labels and lengths of all beads. -/
def Lb (x : Duo) : Ad → LP := fun j => lo (j.1, true, j.2) x
theorem measurable_Lb : Measurable Lb := measurable_pi_iff.2 fun _ => measurable_lo _

def exl (l : Ad → LP) : Ix → LP := fun j => if j.2.1 then l (j.1, j.2.2) else none
theorem measurable_exl : Measurable exl := measurable_pi_iff.2 fun j => by
  unfold exl; by_cases h : j.2.1 = true
  · simp only [h, ite_true]; exact measurable_pi_apply _
  · simp only [h]; exact measurable_const

theorem ns_exl (x : Duo) (s : Side) : ns (exl (Lb x)) s = ns (fun j => lo j x) s := by
  funext σ; simp only [ns, exl, Lb, ite_true]

/-- The lengths of the disk in the bead `j`. -/
def cdl (j : Ad) (l : Ad → LP) : ℝ × ℝ :=
  j.1.select ((l j).elim 0 (fun q => co j.1 q.2), (totL j.1 fun k => l (j.1, k :: j.2)).toReal)
    ((totL j.1 fun k => l (j.1, k :: j.2)).toReal, (l j).elim 0 (fun q => co j.1 q.2))
def cd (j : Ad) (l : Ad → LP) : LP := (l j).elim none fun _ => some (0, cdl j l)

theorem measurable_cdl (j : Ad) : Measurable (cdl j) := by
  obtain ⟨s, σ⟩ := j
  have m1 : Measurable fun l : Ad → LP => (l (s, σ)).elim (0 : ℝ) (fun q => co s q.2) :=
    meas_elim (o := fun l : Ad → LP => l (s, σ)) (c := fun _ => (0 : ℝ)) (f := fun q => co s q.1.2) (measurable_pi_apply _) measurable_const
      ((measurable_co _).comp measurable_fst.snd)
  have m2 : Measurable fun l : Ad → LP => (totL s fun k => l (s, k :: σ)).toReal :=
    ((measurable_totL _).comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)).ennreal_toReal
  unfold cdl
  cases s
  · exact m1.prodMk m2
  · exact m2.prodMk m1
theorem measurable_cd (j : Ad) : Measurable (cd j) :=
  meas_elim (o := fun l : Ad → LP => l j) (c := fun _ => (none : LP)) (f := fun q => some (0, cdl j q.2)) (measurable_pi_apply _) measurable_const
    (measurable_some.comp (measurable_const.prodMk ((measurable_cdl j).comp measurable_snd)))

variable {x : Duo}

theorem cdl_eq (h : TreeOK x) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) : cdl (s, σ) (Lb x) = cellLens s (nestLens s x) σ := by
  unfold cdl cellLens
  simp only
  rw [outer_ns h s hσ, nest_ns h s, ns, ite_eq_right hσ]
  have e : ((Lb x (s, σ)).elim (0 : ℝ) fun q => co s q.2) = (((lo (s, true, σ) x).map fun q => (q.1, (co s q.2, co s.opp q.2))).map fun p => p.2.1).getD 0 := by
    show ((lo (s, true, σ) x).elim (0 : ℝ) fun q => co s q.2) = _
    cases lo (s, true, σ) x <;> rfl
  rw [e]; rfl

theorem lo_cd (h : TreeOK x) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) : lo (s, false, σ) x = cd (s, σ) (Lb x) := by
  have h1 := cell_mc h s hσ
  have e : Lb x (s, σ) = (mb s σ x).map fun v => (v.1, sideLens 2 v.2.1) := lo_bead s σ x
  unfold cd
  rw [e, lo_cell]
  cases hv : mb s σ x with
  | none => unfold mc; rw [hv]; rfl
  | some v =>
    have ok := h s σ v hv
    have hn : σ.length ≠ 0 := fun e => hσ (List.length_eq_zero_iff.1 e)
    have hs : (mc s σ x).isSome := by
      have : mc s σ x = row s s.opp (v.2, nodeLine s σ.length v.2.2) 0 := by unfold mc; rw [hv]; rfl
      rw [this]
      exact (row_some ok.gc (ok.side s) 0).2 ((ok.one hn 0).2 rfl)
    cases hw : cell s x σ with
    | none => rw [hw] at h1; rw [← h1] at hs; simp at hs
    | some w =>
      rw [hw] at h1
      rw [← h1]
      show some (0, sideLens 2 w.duo.1) = some (0, cdl (s, σ) (Lb x))
      rw [cdl_eq h hσ, cell_lens h hσ hw]

abbrev Cx := {j : Ad // j.2 ≠ []}
def cx (j : Cx) : Ix := (j.1.1, false, j.1.2)
/-- The law of the disk `j` given all beads. -/
def kc (j : Cx) (l : Ad → LP) : Measure (Option Duo) := ko (Wt (cx j)) (St (cx j)) (cd j.1 l)
theorem measurable_kc (j : Cx) : Measurable (kc j) := (measurable_ko _ _).comp (measurable_cd _)
instance (j : Cx) (l : Ad → LP) : IsProbabilityMeasure (kc j l) := by unfold kc; infer_instance

theorem kc_ks (h : TreeOK x) {m : ℕ} {j : Cx} (hj : j.1.2.length < m) : ks (cx j) (DD m x) = kc j (Lb x) := by
  have ha : Act m (cx j) := by simp only [Act, cx, Bool.false_eq_true, ite_false]; exact ⟨j.2, hj⟩
  rw [ks_act ha, show lo (cx j) x = _ from lo_cd h j.2]; rfl

/-- A box of finitely many beads, at a high level. -/
theorem box_test (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) (S : Finset Cx) {F : Cx → Option Duo → ℝ≥0∞} (hF : ∀ j, Measurable (F j))
    {w : ℝ × ℝ → ℝ≥0∞} (mw : Measurable w) (I : Finset Ad) {B : Ad → Set LP} (hB : ∀ j, MeasurableSet (B j)) :
    ∫⁻ x, (w (sideLens 2 x.1) * ∏ i ∈ I, (B i).indicator 1 (Lb x i)) * ∏ j ∈ S, F j (RR (cx j) x) ∂duoLaw =
      ∫⁻ x, (w (sideLens 2 x.1) * ∏ i ∈ I, (B i).indicator 1 (Lb x i)) * ∏ j ∈ S, ∫⁻ y, F j y ∂kc j (Lb x) ∂duoLaw := by
  let m : ℕ := (I.sup fun i => i.2.length) + (S.sup fun j => j.1.2.length) + 1
  have hI : ∀ i ∈ I, i.2.length ≤ m := fun i hi => by have : i.2.length ≤ _ := Finset.le_sup (f := fun i : Ad => i.2.length) hi; omega
  have hS : ∀ j ∈ S, j.1.2.length < m := fun i hi => by have : i.1.2.length ≤ _ := Finset.le_sup (f := fun j : Cx => j.1.2.length) hi; omega
  have hm : m ≠ 0 := by omega
  have L := levs c1 c2 hm
  let S' : Finset Ad := S.map ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨T, hT⟩ := prod_split (n := m) (S := ∅) (S' := S') (fun j hj => absurd hj (Finset.notMem_empty j)) fun j hj => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hj
    simp only [Act, Bool.false_eq_true, ite_false]; exact ⟨a.2, hS a ha⟩
  let F1 : Ix → Option Duo → ℝ≥0∞ := fun i => if H : i.2.2 ≠ [] then F ⟨(i.1, i.2.2), H⟩ else 1
  have mF1 : ∀ i, Measurable (F1 i) := fun i => by
    simp only [F1]; split_ifs
    · exact hF _
    · exact measurable_one
  have eF : ∀ j : Cx, F1 (cx j) = F j := fun j => by simp only [F1, cx]; exact dite_eq_left j.2
  have hT' : ∀ C : Ix → ℝ≥0∞, ∏ i ∈ T, C i.1 = ∏ j ∈ S, C (cx j) := fun C => by
    rw [hT C, Finset.prod_empty, one_mul, Finset.prod_map]; rfl
  let g : (Ix → LP) → ℝ≥0∞ := fun l => wl w l * ∏ i ∈ I, (B i).indicator 1 (l (i.1, true, i.2))
  have mg : Measurable g := (measurable_wl mw).mul (Finset.measurable_fun_prod _ fun i _ => (measurable_one.indicator (hB i)).comp (measurable_pi_apply _))
  have eg : ∀ x, g (DD m x) = w (sideLens 2 x.1) * ∏ i ∈ I, (B i).indicator 1 (Lb x i) := fun x => by
    simp only [g]; rw [wl_DD]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [show DD m x (i.1, true, i.2) = Lb x i from ite_eq_left (by simp only [Vis, ite_true]; exact hI i hi)]
  have h := L.ci T (fun i => F1 i.1) g mg fun i => mF1 i.1
  unfold Test at h
  have e1 : ∀ x, ∏ i ∈ T, F1 i.1 (RR i.1 x) = ∏ j ∈ S, F1 (cx j) (RR (cx j) x) := fun x => hT' fun i => F1 i (RR i x)
  have e2 : ∀ x, ∏ i ∈ T, ∫⁻ y, F1 i.1 y ∂ks i.1 (DD m x) = ∏ j ∈ S, ∫⁻ y, F1 (cx j) y ∂ks (cx j) (DD m x) := fun x => hT' fun i => ∫⁻ y, F1 i y ∂ks i (DD m x)
  simp only [e1, e2, eg, eF] at h
  rw [h]
  have ok : ∀ᵐ x ∂duoLaw, TreeOK x := tree_ok c1 c2
  refine lintegral_congr_ae (ok.mono fun x hx => ?_)
  simp only
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [kc_ks hx (hS j hj)]

/-- **Given all beads the disks are independent.** -/
theorem all_ci (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) : CI duoLaw Lb (fun j : Cx => RR (cx j)) kc := by
  intro S F g hg hF
  refine test_of_le measurable_Lb (fun j => measurable_RR _) measurable_kc hg (fun F hF hF1 => ?_) hF
  obtain ⟨w, mw, hw, hf⟩ := exists_w
  let W : Duo → ℝ≥0∞ := fun x => w (sideLens 2 x.1)
  have mW : Measurable W := mw.comp (measurable_sl.comp measurable_fst)
  let A : Duo → ℝ≥0∞ := fun x => ∏ j ∈ S, F j (RR (cx j) x)
  let A' : Duo → ℝ≥0∞ := fun x => ∏ j ∈ S, ∫⁻ y, F j y ∂kc j (Lb x)
  have mA : Measurable A := Finset.measurable_fun_prod _ fun j _ => (hF j).comp (measurable_RR _)
  have mA' : Measurable A' := Finset.measurable_fun_prod _ fun j _ => (meas_int (measurable_kc j) (hF j)).comp measurable_Lb
  have lA : ∀ x, A x ≤ 1 := fun x => Finset.prod_le_one fun j _ => hF1 j _
  have lA' : ∀ x, A' x ≤ 1 := fun x => Finset.prod_le_one fun j _ => (lintegral_mono fun y => hF1 j y).trans (by simp)
  let Λ : Duo → Unit × (Ad → LP) := fun x => ((), Lb x)
  have mΛ : Measurable Λ := measurable_const.prodMk measurable_Lb
  have fin : ∀ C : Duo → ℝ≥0∞, (∀ x, C x ≤ 1) → IsFiniteMeasure ((duoLaw.withDensity fun x => W x * C x).map Λ) := fun C hC => by
    have : IsFiniteMeasure (duoLaw.withDensity fun x => W x * C x) :=
      isFiniteMeasure_withDensity ((lintegral_mono fun x => (mul_le_mul' le_rfl (hC x)).trans_eq (mul_one _)).trans_lt hf).ne
    infer_instance
  have := fin A lA
  have := fin A' lA'
  have key : (duoLaw.withDensity fun x => W x * A x).map Λ = (duoLaw.withDensity fun x => W x * A' x).map Λ := by
    refine ext_box fun U I B hU hB => ?_
    have mBx : MeasurableSet (U ×ˢ (I : Set Ad).pi B) := hU.prod (MeasurableSet.pi I.countable_toSet fun i _ => hB i)
    have e : ∀ C : Duo → ℝ≥0∞, Measurable C → (duoLaw.withDensity fun x => W x * C x).map Λ (U ×ˢ (I : Set Ad).pi B) =
        U.indicator 1 () * ∫⁻ x, (w (sideLens 2 x.1) * ∏ i ∈ I, (B i).indicator 1 (Lb x i)) * C x ∂duoLaw := fun C hC => by
      have mI : Measurable fun x => (∏ i ∈ I, (B i).indicator (1 : LP → ℝ≥0∞) (Lb x i)) :=
        Finset.measurable_fun_prod _ fun i _ => (measurable_one.indicator (hB i)).comp ((measurable_pi_apply i).comp measurable_Lb)
      rw [Measure.map_apply mΛ mBx, ← lintegral_indicator_one (mΛ mBx), wd (show Measurable fun x => W x * C x from mW.mul hC) (measurable_one.indicator (mΛ mBx)),
        ← lintegral_const_mul _ (show Measurable fun x => (w (sideLens 2 x.1) * ∏ i ∈ I, (B i).indicator (1 : LP → ℝ≥0∞) (Lb x i)) * C x from (mW.mul mI).mul hC)]
      refine lintegral_congr fun x => ?_
      by_cases hu : () ∈ U
      · by_cases hb : ∀ i ∈ I, Lb x i ∈ B i
        · have h1 : x ∈ Λ ⁻¹' (U ×ˢ (I : Set Ad).pi B) := ⟨hu, fun i hi => hb i hi⟩
          rw [indicator_of_mem h1, indicator_of_mem hu, Finset.prod_eq_one fun i hi => indicator_of_mem (hb i hi) _]
          simp [W]
        · have h1 : x ∉ Λ ⁻¹' (U ×ˢ (I : Set Ad).pi B) := fun h => hb fun i hi => h.2 i hi
          push Not at hb
          obtain ⟨i, hi, hb⟩ := hb
          rw [indicator_of_notMem h1, Finset.prod_eq_zero hi (indicator_of_notMem hb _)]
          simp
      · have h1 : x ∉ Λ ⁻¹' (U ×ˢ (I : Set Ad).pi B) := fun h => hu h.1
        rw [indicator_of_notMem h1, indicator_of_notMem hu]; simp
    rw [e A mA, e A' mA', box_test c1 c2 S hF mw I hB]
  let u : Unit × (Ad → LP) → ℝ≥0∞ := fun p => (wl w (exl p.2))⁻¹ * g p.2
  have mu : Measurable u := (((measurable_wl mw).comp (measurable_exl.comp measurable_snd)).inv).mul (hg.comp measurable_snd)
  have eu : ∀ x, u (Λ x) = (W x)⁻¹ * g (Lb x) := fun x => by
    have : wl w (exl (Lb x)) = W x := rfl
    simp only [u, Λ, this]
  have back : ∀ C : Duo → ℝ≥0∞, Measurable C → ∫⁻ p, u p ∂(duoLaw.withDensity fun x => W x * C x).map Λ = ∫⁻ x, g (Lb x) * C x ∂duoLaw := fun C hC => by
    rw [lintegral_map mu mΛ, wd (show Measurable fun x => W x * C x from mW.mul hC) (show Measurable fun x => u (Λ x) from mu.comp mΛ)]
    refine lintegral_congr fun x => ?_
    rw [eu]
    calc W x * C x * ((W x)⁻¹ * g (Lb x)) = (W x * (W x)⁻¹) * (g (Lb x) * C x) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (hw _).1 (hw _).2, one_mul]
  unfold Test
  rw [← back A mA, key, back A' mA']

theorem Q14_cells_of (c2 : CriticalFK.S41.C2) : CriticalFK.S44.Q14_cells := by
  have c1 := c1_holds
  intro S hS F G hG hF
  have ok : ∀ᵐ x ∂duoLaw, TreeOK x := tree_ok c1 c2
  let S' : Finset Cx := S.subtype fun j => j.2 ≠ []
  have e : ∀ C : Ad → ℝ≥0∞, ∏ j ∈ S', C j.1 = ∏ j ∈ S, C j := fun C => Finset.prod_subtype_of_mem C hS
  have h := all_ci c1 c2 S' (fun j => FF F F (cx j)) (fun l => G fun s => ns (exl l) s)
    (hG.comp (measurable_pi_iff.2 fun s => (measurable_ns s).comp measurable_exl)) fun j => measurable_FF (fun j => (hF j).1) (fun j => (hF j).1) _
  unfold Test at h
  have hk : ∀ᵐ x ∂duoLaw, ∀ j : Cx, ∫⁻ y, FF F F (cx j) y ∂kc j (Lb x) = KK F F (cx j) x := ae_all_iff.2 fun j => by
    have hj : Act (j.1.2.length + 1) (cx j) := by simp only [Act, cx, Bool.false_eq_true, ite_false]; exact ⟨j.2, Nat.lt_succ_self _⟩
    filter_upwards [mean_FF (levs c1 c2 (Nat.succ_ne_zero _)) hF hF hj, ok] with x h1 h2
    rw [← h1, kc_ks h2 (Nat.lt_succ_self _)]
  have eG : ∀ x, TreeOK x → (fun s => ns (exl (Lb x)) s) = fun s => nestLens s x := fun x hx => funext fun s => by rw [ns_exl, nest_ns hx s]
  refine Eq.trans (lintegral_congr_ae (ok.mono fun x hx => ?_)) (h.trans (lintegral_congr_ae ((ok.and hk).mono fun x hx => ?_)))
  · simp only
    rw [eG x hx]
    congr 1
    rw [← e fun j => (cell j.1 x j.2).elim 1 fun v => F j v.duo]
    exact Finset.prod_congr rfl fun j _ => (FF_cell (F := F) (F' := F) hx j.1.1 j.2).symm
  · simp only
    rw [eG x hx.1]
    congr 1
    rw [← e fun j => (cell j.1 x j.2).elim 1 fun _ => cellKernel (cellValue j.1 j.2.length) (cellLens j.1 (nestLens j.1 x) j.2) (F j)]
    exact Finset.prod_congr rfl fun j _ => by rw [hx.2 j]; exact KK_cell (F := F) (F' := F) hx.1 j.1.1 j.2

end CriticalFK.P467
