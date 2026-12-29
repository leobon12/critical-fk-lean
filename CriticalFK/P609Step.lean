import CriticalFK.P609Rgn
import CriticalFK.P201Sub
import CriticalFK.P468TreePull
import CriticalFK.P25Add
import CriticalFK.P25TreeId

/-! P609: the characters of the field in the chart of a child of the root. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P609
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201
open CriticalFK.P468 (chartTest pull_chart_apply)
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE.LocalSets (zeroGFFTestCov_self_nonneg)
/-- No dilations of the charts. -/
def one : Dl := fun _ _ => 1
theorem one_pos' : Dp one := fun _ _ => zero_lt_one
variable {k : Kn}

/-- A part of the region off the support of the test does not count. -/
theorem gc_part {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hAH : A ⊆ H) (hBH : B ⊆ H) (hd : Disjoint A B) {m m' : ℂ → ℝ}
    (hm : EqOn m m' A) {Φ : HTest} (h0 : ∀ z ∈ B, Φ z = 0) (hi : IntegrableOn (fun z => m z * Φ z) (A ∪ B)) :
    gc (A ∪ B) m Φ = gc A m' Φ := by
  have e1 : ∫ z in A ∪ B, m z * Φ z = ∫ z in A, m' z * Φ z := by
    rw [setIntegral_union hd hB.measurableSet (hi.mono_set subset_union_left) (hi.mono_set subset_union_right),
      setIntegral_eq_zero_of_forall_eq_zero (t := B) fun z hz => by rw [h0 z hz, mul_zero], add_zero]
    exact setIntegral_congr_fun hA.measurableSet fun z hz => by simp only [hm hz]
  have e2 : zeroGFFTestCov B Φ Φ = 0 := by
    refine le_antisymm ?_ (zeroGFFTestCov_self_nonneg hB hBH Φ)
    refine (green_le hB hBH Φ).trans_eq ?_
    rw [setIntegral_eq_zero_of_forall_eq_zero fun z hz => by rw [h0 z hz]; ring, mul_zero]
  have e3 : zeroGFFTestCov (A ∪ B) Φ Φ = zeroGFFTestCov A Φ Φ := by
    have h1 := green_hasSum (ι := Bool) (D := fun b => cond b A B) (by rintro (_ | _); exacts [hB, hA]) (by rintro (_ | _); exacts [hBH, hAH])
      (by rintro (_ | _) (_ | _) h; exacts [absurd rfl h, hd.symm, hd, absurd rfl h]) Φ
    have h2 := (hasSum_fintype fun b : Bool => zeroGFFTestCov (cond b A B) Φ Φ).unique h1
    have e : (⋃ b : Bool, cond b A B) = A ∪ B := by ext z; simp [or_comm]
    rw [e, Fintype.sum_bool] at h2
    simp only [Bool.cond_true, Bool.cond_false, e2, add_zero] at h2
    exact h2.symm
  unfold gc
  rw [e1, e3]

theorem sub_TK (k : Kn) (ν : Nd) : sub (TK k one) ν = TK (sta k ν) one := by
  have h1 : (fun κ => (TK k one).S (κ ++ ν)) = (TK (sta k ν) one).S := funext fun κ => by
    show dls (sta k (κ ++ ν)).spl _ = dls (sta (sta k ν) κ).spl _
    rw [sta_app]; rfl
  unfold P201.sub
  rw [h1, TK_vl]; rfl

theorem ok1 (hk : k.Vk) : (TK k one).Ok (2 * lm4) := TK_ok hk one_pos'

/-- A final kind. -/
theorem leaf_nx (h : k.Lf) (s : Side) : k.nxt s = k := by
  obtain ⟨x, rfl, -, -⟩ := leaf_val h
  exact congrArg Kn.old (ite_eq_left h)

theorem leaf_rk (hk : k.Vk) (h : k.Lf) (ω : Om) : Rk k one ω = H ∧ ∀ z ∈ H, Fk k one ω z = k.val.1 := by
  have hb : (TK k one).bd (Nn k) ω [] := ⟨⟨trivial, fun hn => hn h⟩, mem_univ _⟩
  have hV : V ((TK k one).ch [] ω) = H := V_id
  have h1 : H ⊆ Rk k one ω := fun z hz => mem_iUnion.2 ⟨[], mem_iUnion.2 ⟨hb, hV.symm ▸ hz⟩⟩
  refine ⟨Subset.antisymm ((ok1 hk).rg_sub _ _) h1, fun z hz => ?_⟩
  exact (ok1 hk).vf_eq (ν := []) (by rw [cl_eq hb, hV]; exact hz)

/-- The final nodes below a child. -/
theorem bd_app (hl : ¬ k.Lf) (ω : Om) (κ : Nd) (i : Ix) : (TK k one).bd (Nn k) ω (κ ++ [i]) ↔
    ω [] ∈ k.spl.ok i ∧ (TK (k.nxt i.1) one).bd (Nn (k.nxt i.1)) (sb [i] ω) κ := by
  have hs : ∀ κ : Nd, sta k (κ ++ [i]) = sta (k.nxt i.1) κ := fun κ => sta_app k [i] κ
  have hn : ∀ κ : Nd, κ ++ [i] ∈ Nn k ↔ κ ∈ Nn (k.nxt i.1) := fun κ => by
    show ¬ _ ↔ ¬ _; rw [hs]
  have ht : ∀ κ : Nd, tl (Nn k) (κ ++ [i]) ↔ tl (Nn (k.nxt i.1)) κ := fun κ => by
    induction κ with
    | nil => exact ⟨fun _ => trivial, fun _ => ⟨trivial, hl⟩⟩
    | cons j κ ih => exact and_congr ih (hn κ)
  have hx := sub_ex (TK k one) [i] ω κ
  rw [sub_TK] at hx
  have h0 : ω ∈ (TK k one).ex [i] ↔ ω [] ∈ k.spl.ok i := ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  show ((_ ∧ _) ∧ _) ↔ _ ∧ ((_ ∧ _) ∧ _)
  rw [ht, hn, hx, h0]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩

theorem ch_one (ω : Om) (i : Ix) : (TK k one).ch [i] ω = k.spl.kid i (ω []) := by
  show id ∘ (k.spl.kid i (ω []) ∘ dilation 1) = _
  rw [dil_one]; rfl

theorem ch_snoc (ω : Om) (κ : Nd) (i : Ix) :
    (TK k one).ch (κ ++ [i]) ω = k.spl.kid i (ω []) ∘ (TK (k.nxt i.1) one).ch κ (sb [i] ω) := by
  rw [sub_ch, sub_TK, ch_one]; rfl

theorem vf_int (hk : k.Vk) (ω : Om) (Φ : HTest) {A : Set ℂ} : IntegrableOn (fun z => Fk k one ω z * Φ z) A := by
  have h := ok1 hk
  refine Integrable.integrableOn ?_
  exact (Φ.contDiff.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).bdd_mul (((h.mvf _).comp measurable_prodMk_left).aestronglyMeasurable)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h.vf_le _ ω z)

/-- **One generation.** -/
theorem step_char (hk : k.Vk) (ω : Om) (i : Ix) (hi : ω [] ∈ k.spl.ok i) (hg : Gd (k.spl.kid i (ω []))) (θ : HTest) :
    gc (Rk k one ω) (Fk k one ω) (chartTest hg θ) = gc (Rk (k.nxt i.1) one (sb [i] ω)) (Fk (k.nxt i.1) one (sb [i] ω)) θ := by
  have hk' := Vk.nxt hk i.1
  have h := ok1 hk
  have h' := ok1 hk'
  set f := k.spl.kid i (ω []) with hf
  set R := Rk (k.nxt i.1) one (sb [i] ω) with hR
  have hRo : IsOpen R := h'.rg_open _ _
  have hRH : R ⊆ H := h'.rg_sub _ _
  have hAo : IsOpen (localCoord f '' R) := hg.open_image hRo hRH
  have hAH : localCoord f '' R ⊆ H := (image_mono hRH).trans hg.V_sub
  have h0 : ∀ z ∉ V f, chartTest hg θ z = 0 := fun z hz => by
    by_contra hne
    exact hz ((SupercriticalConformalCovariance.confPushTest hg.conf θ).tsupport_subset (subset_tsupport _ hne))
  have key : ∀ m : ℂ → ℝ, (∀ w ∈ R, m (localCoord f w) = Fk (k.nxt i.1) one (sb [i] ω) w) →
      gc (localCoord f '' R) m (chartTest hg θ) = gc R (Fk (k.nxt i.1) one (sb [i] ω)) θ := fun m hm => by
    rw [← gc_push hg hRo hRH _ θ (chartTest hg θ) fun _ => rfl]
    unfold gc
    congr 3
    refine congrArg _ (setIntegral_congr_fun hAo.measurableSet ?_)
    rintro _ ⟨w, hw, rfl⟩
    show m _ * _ = Fk _ _ _ (iv f _) * _
    rw [hm w hw, hg.iv_coord (hRH hw)]
  by_cases hl : k.Lf
  · obtain ⟨x, hx, hv, -⟩ := leaf_val hl
    have e0 : k.nxt i.1 = k := leaf_nx hl _
    have hid : f = id := by rw [hf, hx]; show (CriticalFK.P460.p0.St _).kid i _ = id; rw [Pm.St, ite_eq_left (by rw [hx] at hl; exact hl)]; rfl
    have hRe : R = H := by rw [hR, e0]; exact (leaf_rk hk hl _).1
    have e1 : localCoord f '' R = H := by rw [hRe, hid]; exact V_id
    rw [(leaf_rk hk hl ω).1, ← key (Fk k one ω) fun w hw => ?_, e1]
    have e2 : localCoord f w = w := by rw [hid]; rfl
    rw [e2, e0, (leaf_rk hk hl ω).2 w (hRH hw), (leaf_rk hk hl _).2 w (hRH hw)]
  -- the final cells below the other children
  set B : Set ℂ := ⋃ ν, ⋃ _ : (TK k one).bd (Nn k) ω ν ∧ ¬ ∃ κ, ν = κ ++ [i], V ((TK k one).ch ν ω) with hB
  have hBo : IsOpen B := isOpen_iUnion fun ν => isOpen_iUnion fun _ => (h.gd ν ω).V_open
  have hBH : B ⊆ H := iUnion_subset fun ν => iUnion_subset fun _ => (h.gd ν ω).V_sub
  have hA : ∀ κ, (TK (k.nxt i.1) one).bd (Nn (k.nxt i.1)) (sb [i] ω) κ → (TK k one).bd (Nn k) ω (κ ++ [i]) := fun κ hκ => (bd_app hl ω κ i).2 ⟨hi, hκ⟩
  have hV : ∀ κ, V ((TK k one).ch (κ ++ [i]) ω) = localCoord f '' V ((TK (k.nxt i.1) one).ch κ (sb [i] ω)) := fun κ => by
    rw [ch_snoc, V_comp (h'.gd κ _)]
  have hu : Rk k one ω = localCoord f '' R ∪ B := by
    refine Subset.antisymm (fun z hz => ?_) (union_subset ?_ ?_)
    · obtain ⟨ν, hν⟩ := mem_iUnion.1 hz
      obtain ⟨hb, hz⟩ := mem_iUnion.1 hν
      by_cases e : ∃ κ, ν = κ ++ [i]
      · obtain ⟨κ, rfl⟩ := e
        rw [hV] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact Or.inl ⟨w, mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨((bd_app hl ω κ i).1 hb).2, hw⟩⟩, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨⟨hb, e⟩, hz⟩⟩)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨κ, hκ⟩ := mem_iUnion.1 hw
      obtain ⟨hκ, hw⟩ := mem_iUnion.1 hκ
      exact mem_iUnion.2 ⟨κ ++ [i], mem_iUnion.2 ⟨hA κ hκ, by rw [hV]; exact mem_image_of_mem _ hw⟩⟩
    · refine iUnion_subset fun ν => iUnion_subset fun hν => ?_
      exact fun z hz => mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨hν.1, hz⟩⟩
  have hBV : Disjoint (V f) B := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨ν, hν⟩ := mem_iUnion.1 hz'
    obtain ⟨⟨hν, hne⟩, hzν⟩ := mem_iUnion.1 hν
    rcases List.eq_nil_or_concat ν with rfl | ⟨κ, j, rfl⟩
    · exact hν.1.2 hl
    · rw [List.concat_eq_append] at hν hne hzν
      have hj := ((bd_app hl ω κ j).1 hν).1
      have hij : i ≠ j := fun e => hne ⟨κ, by rw [e]⟩
      rw [ch_snoc, V_comp ((ok1 (Vk.nxt hk j.1)).gd κ _)] at hzν
      have h5 : z ∈ V (k.spl.kid j (ω [])) := image_mono ((ok1 (Vk.nxt hk j.1)).gd κ _).V_sub hzν
      exact disjoint_left.1 ((spl_ok hk).disj (ω []) i j hij hi hj) hz h5
  have hd : Disjoint (localCoord f '' R) B := hBV.mono_left (image_mono hRH)
  have hval : ∀ w ∈ R, Fk k one ω (localCoord f w) = Fk (k.nxt i.1) one (sb [i] ω) w := fun w hw => by
    obtain ⟨κ, hκ, hw⟩ := h'.mem_cl hw
    rw [show Fk (k.nxt i.1) one (sb [i] ω) w = _ from h'.vf_eq hw]
    have h6 : localCoord f w ∈ (TK k one).cl (Nn k) ω (κ ++ [i]) := by
      rw [cl_eq (hA κ hκ), hV]; rw [cl_eq hκ] at hw; exact mem_image_of_mem _ hw
    rw [show Fk k one ω _ = _ from h.vf_eq h6, TK_vl, TK_vl, sta_app]; rfl
  rw [hu, gc_part hAo hBo hAH hBH hd (m' := Fk k one ω) (fun _ _ => rfl) (fun z hz => h0 z fun hz' => disjoint_left.1 hBV hz' hz) (vf_int hk ω _)]
  exact key _ hval

end CriticalFK.P609
