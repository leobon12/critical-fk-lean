import CriticalFK.P475Twin
import MoT.S34J1B

/-! P475, part 5: **invariant Borel tests.** A property of regular rooted disks which does not depend on the chart and holds almost surely for one
measure is implied by the vanishing of a Borel function which is `S05.RootInvariant` and vanishes almost surely. The property itself needs no
measurability. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (DiskAut autMap automorphismLaw)
open P88 (moved autM autI)
open MoT.Anc6 (ofStrip toStrip)

instance standard_aut : StandardBorelSpace DiskAut :=
  MeasurableSet.standardBorel (s := {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ = 1})
    ((measurableSet_lt measurable_fst.norm measurable_const).inter (measurableSet_eq_fun measurable_snd.norm measurable_const))

theorem strip_half (h : S04.StripField) : toStrip 2 (ofStrip 2 h) = h := MoT.S06P9.toStrip_ofStrip 2 h
theorem half_strip (k : HField) : ofStrip 2 (toStrip 2 k) = k := MoT.S06P9.ofStrip_toStrip 2 k

/-- Field and root. -/
def rd (d : S05.D) : HField × ℂ := (ofStrip 2 d.1.1, d.2)
/-- The disk of a field and a root. -/
def mk (x : HField × ℂ) : S05.D := (S04.diskState 2 (toStrip 2 x.1), x.2)

theorem mk_rd {d : S05.D} (h : d.1 = S04.diskState 2 d.1.1) : mk (rd d) = d := by
  unfold mk rd
  exact Prod.ext (by show S04.diskState 2 (toStrip 2 (ofStrip 2 d.1.1)) = _; rw [strip_half]; exact h.symm) rfl

theorem rd_mk (x : HField × ℂ) : rd (mk x) = x := Prod.ext (half_strip x.1) rfl
theorem mk_form (x : HField × ℂ) : (mk x).1 = S04.diskState 2 (mk x).1.1 := rfl

theorem measurable_rd : Measurable rd :=
  ((measurable_chg 2 S06P9.conf_log).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd

/-- The action. -/
def act2 (p : (HField × ℂ) × DiskAut) : HField × ℂ :=
  (moved 2 p.2 p.1.1, if ‖p.1.2‖ = 1 then autMap (autI p.2) p.1.2 else p.1.2)

theorem comp_pair {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {f : β × γ → δ}
    (hf : Measurable f) {a : α → β} {b : α → γ} (ha : Measurable a) (hb : Measurable b) : Measurable fun x => f (a x, b x) :=
  hf.comp (ha.prodMk hb)

theorem measurable_act2 : Measurable act2 := by
  have h1 : Measurable fun p : (HField × ℂ) × DiskAut => p.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun p : (HField × ℂ) × DiskAut => p.1.2 := measurable_snd.comp measurable_fst
  have h3 : Measurable fun p : (HField × ℂ) × DiskAut => p.2 := measurable_snd
  have a1 := comp_pair (P88.measurable_moved 2) h3 h1
  have a2 := comp_pair P88.measurable_autMap2 (P88.measurable_autI.comp h3) h2
  exact a1.prodMk (Measurable.ite (measurableSet_eq_fun h2.norm measurable_const) a2 h2)

theorem unit_mk (x : HField × ℂ) : unitField 2 (mk x).1 = chg 2 dWin S04.uncayley x.1 := by
  rw [P100.unit_read]; exact congrArg _ (half_strip x.1)

theorem Rel.symm {θ : DiskAut} {d d' : S05.D} (r : Rel θ d d') (h : ‖d'.2‖ ≤ 1) : Rel (autI θ) d' d := by
  refine ⟨?_, by rw [← r.2, P88.autI_autMap θ h]⟩
  rw [r.1, chg_comp 2 (P88.conf_aut θ) (P88.conf_aut (autI θ))]
  exact ((S03S2.chg_congr' 2 (fun z hz => P88.autMap_autI θ (P88.mem_disk.1 hz).le) _).trans (chg_id 2 _)).symm

theorem Rel.rd {θ : DiskAut} {d d' : S05.D} (r : Rel θ d d') (h : ‖d'.2‖ = 1) : rd d' = act2 (rd d, θ) := by
  have h1 : ‖d.2‖ = 1 := by rw [← r.2]; exact P88.autMap_circle θ h
  refine Prod.ext (P100.moved_unit 2 θ r.1) ?_
  show d'.2 = if ‖d.2‖ = 1 then autMap (autI θ) d.2 else d.2
  rw [ite_eq_left h1]; exact (r.symm h.le).2.symm

theorem act_rel (x : HField × ℂ) (g : DiskAut) (h : ‖x.2‖ = 1) : Rel g (mk x) (mk (act2 (x, g))) := by
  refine ⟨?_, ?_⟩
  · rw [unit_mk, unit_mk]
    show chg 2 dWin S04.uncayley (moved 2 g x.1) = _
    unfold P88.moved
    rw [chg_comp 2 (P88.conf_act g) P88.conf_uncayley, chg_comp 2 P88.conf_uncayley (P88.conf_aut g)]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) _
    show S04.uncayley (autMap g (S04.cayley (S04.uncayley z))) = _
    rw [P88.cayley_uncayley (fun h => by have := P88.mem_disk.1 hz; rw [h, norm_one] at this; exact lt_irrefl _ this)]; rfl
  · show autMap g (if ‖x.2‖ = 1 then autMap (autI g) x.2 else x.2) = x.2
    rw [ite_eq_left h, P88.autMap_autI g h.le]

theorem act_norm (x : HField × ℂ) (g : DiskAut) : ‖(act2 (x, g)).2‖ = 1 ↔ ‖x.2‖ = 1 := by
  show ‖if ‖x.2‖ = 1 then autMap (autI g) x.2 else x.2‖ = 1 ↔ _
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => P88.autMap_circle _ h⟩
  · rfl

/-- The tests: invariant Borel functions with values in `[0,1]`. -/
structure Tst (F : S05.D → ℝ≥0∞) : Prop where
  meas : Measurable F
  inv : RootInvariant 2 F
  le : ∀ d, F d ≤ 1
  rel : ∀ d d' θ, Rel θ d d' → ‖d'.2‖ = 1 → F d = F d'

/-- **From a property which does not depend on the chart to an invariant Borel test.** -/
theorem exists_test {m : Measure S05.D} [SFinite m] {p : S05.D → Prop} (h0 : ∀ d, p d → ‖d.2‖ = 1)
    (hi : ∀ d d' θ, p d → d'.1 = S04.diskState 2 d'.1.1 → ‖d'.2‖ = 1 → Rel θ d d' → p d')
    (hm : ∀ᵐ d ∂m, p d ∧ d.1 = S04.diskState 2 d.1.1) :
    ∃ F : S05.D → ℝ≥0∞, Tst F ∧ (∀ᵐ d ∂m, F d = 0) ∧
      ∀ d, d.1 = S04.diskState 2 d.1.1 → F d = 0 → p d := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have h1 : ∀ x g, p (mk (act2 (x, g))) ↔ p (mk x) := by
    intro x g
    constructor
    · intro h
      have n1 : ‖x.2‖ = 1 := (act_norm x g).1 (h0 _ h)
      exact hi _ _ (autI g) h rfl n1 ((act_rel x g n1).symm (h0 _ h).le)
    · intro h
      exact hi _ _ g h rfl ((act_norm x g).2 (h0 _ h)) (act_rel x g (h0 _ h))
  have h2 : ∀ᵐ x ∂m.map rd, p (mk x) := MoT.S34J1.ae_map' measurable_rd (hm.mono fun d hd => by rw [mk_rd hd.2]; exact hd.1)
  obtain ⟨A, mA, a1, a2, a3⟩ := MoT.S34J1.exists_inv (ν := automorphismLaw) measurable_act2 h2 h1
  have mv : ∀ x ∈ A, ∀ θ, act2 (x, θ) ∈ A := fun x hx θ => by
    refine a3 (fun x => act2 (x, θ)) (fun g => autM θ g) (P88.qmp_left θ) (fun y g => ?_) x hx
    refine Prod.ext (P88.moved_moved 2 θ g y.1) ?_
    show (if ‖(act2 (y, θ)).2‖ = 1 then autMap (autI g) (act2 (y, θ)).2 else (act2 (y, θ)).2) =
      if ‖y.2‖ = 1 then autMap (autI (autM θ g)) y.2 else y.2
    by_cases hy : ‖y.2‖ = 1
    · rw [ite_eq_left ((act_norm y θ).2 hy), ite_eq_left hy]
      show autMap (autI g) (if ‖y.2‖ = 1 then autMap (autI θ) y.2 else y.2) = _
      rw [ite_eq_left hy]
      have n1 : ‖autMap (autI θ) y.2‖ ≤ 1 := (P88.autMap_circle _ hy).le
      have n2 : ‖autMap (autI (autM θ g)) y.2‖ ≤ 1 := (P88.autMap_circle _ hy).le
      have e1 : autMap (autM θ g) (autMap (autI g) (autMap (autI θ) y.2)) = y.2 := by
        rw [P88.autM_map _ _ (P88.autMap_circle _ (P88.autMap_circle _ hy)).le, P88.autMap_autI g n1, P88.autMap_autI θ hy.le]
      rw [← P88.autI_autMap (autM θ g) (z := autMap (autI g) (autMap (autI θ) y.2)) (P88.autMap_circle _ (P88.autMap_circle _ hy)).le, e1]
    · rw [ite_eq_right (fun h => hy ((act_norm y θ).1 h)), ite_eq_right hy]
      show (if ‖y.2‖ = 1 then autMap (autI θ) y.2 else y.2) = _
      rw [ite_eq_right hy]
  have mrd : ∀ d d' θ, Rel θ d d' → ‖d'.2‖ = 1 → (rd d ∈ A ↔ rd d' ∈ A) := by
    intro d d' θ r hr
    have hr' : ‖d.2‖ = 1 := by rw [← r.2]; exact P88.autMap_circle θ hr
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [r.rd hr]; exact mv _ h θ
    · rw [(r.symm hr.le).rd hr']; exact mv _ h _
  refine ⟨fun d => if rd d ∈ A then 0 else 1, ⟨Measurable.ite (measurable_rd mA) measurable_const measurable_const, ?_, fun d => ?_,
    fun d d' θ r hr => ?_⟩, ?_, ?_⟩
  · intro d d' f hd hd' hf hc hr _ hb
    obtain ⟨θ, hθ⟩ := P104.exists_aut hf hc
    have h := hr; unfold rootSurface Srf.pull at h
    injection h with _ h2 h3
    have hk := congrFun h3 0
    have key : (‖d.2‖ = 1 ∨ ‖d'.2‖ = 1) → Rel θ d d' ∧ ‖d'.2‖ = 1 := by
      intro hn
      obtain ⟨n1, n2⟩ := P104.mark_map hf hc hk (hn.imp le_of_eq le_of_eq)
      rw [hθ (mem_closedBall_zero_iff.2 n1)] at n2
      refine ⟨⟨?_, n2.symm⟩, ?_⟩
      · rw [h2]
        exact S03S2.chg_congr' 2 (fun z hz => hθ (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _
      · rcases hn with hn | hn
        · have := P88.autMap_circle (autI θ) hn
          rwa [n2, P88.autI_autMap θ n1] at this
        · exact hn
    show (if rd d ∈ A then (0 : ℝ≥0∞) else 1) = if rd d' ∈ A then 0 else 1
    have e : rd d ∈ A ↔ rd d' ∈ A := by
      constructor
      · intro h
        obtain ⟨r, n⟩ := key (.inl (h0 _ (a1 _ h) : ‖(mk (rd _)).2‖ = 1))
        exact (mrd _ _ _ r n).1 h
      · intro h
        obtain ⟨r, n⟩ := key (.inr (h0 _ (a1 _ h) : ‖(mk (rd _)).2‖ = 1))
        exact (mrd _ _ _ r n).2 h
    simp only [e]
  · show (if rd d ∈ A then (0 : ℝ≥0∞) else 1) ≤ 1
    split_ifs <;> simp
  · show (if rd d ∈ A then (0 : ℝ≥0∞) else 1) = if rd d' ∈ A then 0 else 1
    simp only [mrd d d' θ r hr]
  · exact (ae_of_ae_map measurable_rd.aemeasurable a2).mono fun d hd => ite_eq_left hd
  · intro d hd hF
    have hF : (if rd d ∈ A then (0 : ℝ≥0∞) else 1) = 0 := hF
    have : rd d ∈ A := by by_contra hn; rw [ite_eq_right hn] at hF; exact one_ne_zero hF
    have := a1 _ this
    rwa [mk_rd hd] at this

end CriticalFK.P475
