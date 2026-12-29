import CriticalFK.P227PairAe
import CriticalFK.P227SlotAe
import CriticalFK.P223Final

/-! P227: P6.13 for the paths of two slots to one common target, for almost every local target. The target is sampled
from the length of the first caller; in the window its law is absolutely continuous to the length of the second one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- The results of the earlier sections which are used for the experiment. -/
structure Inp : Prop where
  p11 : S11.P6_11
  a : S10.U6_1a
  b : S10.U6_1b
  h : S10.U6_1h
  f : S10.U6_1f_measurability
  cr : S10.L6_5_crosscuts
  id : S10.L6_5_identification
  pt : S10.L6_5_point
  ch : S04.U4_2_local_chaos
  li : S04.L4_4_limit

def PMatch (V : Window) (a b : PathData) (h k : Fld dWin) : Prop := ∀ s t u v : ℝ,
  MatchingInside a.region b.region V a.chart b.chart (a.path h) (b.path k) s t u v → (a.path h).part s t = (b.path k).part u v

abbrev SameDom (d : DepthReader) (b : ComparisonBase) (s n s' n' : ℕ) (O : Window) : Prop :=
  points (slotCaller d b s n).node.domain ∩ points O = points (slotCaller d b s' n').node.domain ∩ points O

abbrev SameLen (b : ComparisonBase) (s n s' n' : ℕ) (O : Window) : Prop :=
  ((rim (b.quantum s n)).map (b.quantum s n).embed).restrict (onSphere O) = ((rim (b.quantum s' n')).map (b.quantum s' n').embed).restrict (onSphere O)

variable {d : DepthReader} {P : Measure ComparisonBase} {K : Set ℂ} {U : Window} {p q : Sph}

theorem ae_baseOK' (I : Inp) (hP : ComparisonLaw d K U p q P) {L : P223.LiftFamily} (hLg : ∀ᵐ J ∂S10.auxiliaryLaw, P223.LiftGood L J) :
    ∀ᵐ b ∂P, P223.BaseOK d L U p q b := by
  obtain ⟨κ, hκ, hPκ⟩ := hP.2.2.1
  exact P223.ae_baseOK I.a I.b I.h I.ch I.li hLg hκ hPκ hP

/-- Equal domains have equal length in the window. -/
theorem lens_ae (I : Inp) (hP : ComparisonLaw d K U p q P) : ∀ᵐ b ∂P, ∀ s n s' n', Present d b s n → Present d b s' n' →
    ∀ O : Window, O ≤ U → SameDom d b s n s' n' O → SameLen b s n s' n' O := by
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily I.b I.h I.f
  filter_upwards [ae_baseOK' I hP hLg] with b hb s n s' n' h h' O hO hd
  have h1 := (P223.present_iff hb.gb (s, n)).1 h
  have h2 := (P223.present_iff hb.gb (s', n')).1 h'
  exact P223.local_len hb hO h1 h2 (by rw [← P223.slot_eq hb.gb h1.1, ← P223.slot_eq hb.gb h2.1]; exact hd)

/-- A property of almost every target of the second caller holds for almost every local target of the first one. -/
theorem len_transfer {q₁ q₂ : QuantumChart} {O : Window} (hi : InjOn q₂.embed (closure IGBlueprint.D)) (hc : P228.CircleGood (rim q₂))
    (h : ((rim q₁).map q₁.embed).restrict (onSphere O) = ((rim q₂).map q₂.embed).restrict (onSphere O)) {R : Sph → Prop}
    (hR : ∀ᵐ y ∂rim q₂, R (q₂.embed y)) : ∀ᵐ y ∂rim q₁, q₁.embed y ∈ onSphere O → R (q₁.embed y) := by
  have h1 : ∀ᵐ z ∂((rim q₂).map q₂.embed).restrict (onSphere O), R z :=
    ae_restrict_of_ae (ae_map_chart q₂.continuous_embed hi (rim_in_disk hc) hR)
  rw [← h, ae_restrict_iff' (P223.open_on O).measurableSet] at h1
  exact ae_of_ae_map q₁.continuous_embed.measurable.aemeasurable h1

theorem seed_rim {q : QuantumChart} {R : ℂ → Prop} (h : ∀ᵐ y ∂seedK q, R y) : ∀ᵐ y ∂rim q, R y := by
  have hf : IsFiniteMeasure (rim q) := by unfold rim; infer_instance
  by_cases h0 : rim q univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; exact ae_zero.symm ▸ Filter.eventually_bot
  · rw [ae_iff] at h ⊢
    by_contra hn
    exact seed_mass_ne h0 hn h

theorem rim_seed {q : QuantumChart} (h0 : rim q univ ≠ 0) {R : ℂ → Prop} (h : ∀ᵐ y ∂rim q, R y) : ∀ᵐ y ∂seedK q, R y := by
  have hf : IsFiniteMeasure (rim q) := by unfold rim; infer_instance
  show ∀ᵐ y ∂seedLaw 0 (rim q), R y
  unfold seedLaw
  rw [ite_eq_left ⟨pos_iff_ne_zero.2 h0, measure_lt_top _ _⟩]
  exact Measure.ae_smul_measure h _

/-- The source and almost every point of the length avoid the null sets. -/
theorem extra_null [IsProbabilityMeasure P] {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) {s n : ℕ} {N : Set (ComparisonBase × (ℂ × ℂ))}
    (hN : MeasurableSet N) (h0 : slotLaw d P s n N = 0) :
    ∀ᵐ w ∂Q, Present d w.1 s n → ∀ᵐ y ∂seedK (w.1.quantum s n), (w.1, (w.2 s n).1, y) ∉ N := by
  have hq := measurable_quantum s n
  let κ : Kernel (ComparisonBase × (ℂ × ℂ)) ℂ := seedK.comap (fun x => x.1.quantum s n) (hq.comp measurable_fst)
  have hS : MeasurableSet {x : (ComparisonBase × (ℂ × ℂ)) × ℂ | (x.1.1, x.1.2.1, x.2) ∈ N} :=
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)) hN
  have hκ := Kernel.measurable_kernel_prodMk_left (κ := κ) hS
  let N₁ : Set (ComparisonBase × (ℂ × ℂ)) := {x | κ x {y | (x.1, x.2.1, y) ∈ N} ≠ 0}
  have hN₁ : MeasurableSet N₁ := hκ (measurableSet_singleton 0).compl
  have h1 : slotLaw d P s n N₁ = 0 := by
    unfold slotLaw at h0 ⊢
    rw [Measure.compProd_apply hN, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)] at h0
    rw [Measure.compProd_apply hN₁, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN₁)]
    filter_upwards [h0] with b hb
    have hb' : ((seedK (b.quantum s n)).prod (seedK (b.quantum s n))) (Prod.mk b ⁻¹' N) = 0 := by
      have : pairK (b.quantum s n) (Prod.mk b ⁻¹' N) = 0 := hb
      unfold pairK at this
      rwa [Kernel.prod_apply] at this
    rw [Measure.measure_prod_null (measurable_prodMk_left hN)] at hb'
    show pairK (b.quantum s n) (Prod.mk b ⁻¹' N₁) = 0
    unfold pairK
    rw [Kernel.prod_apply, Measure.measure_prod_null (measurable_prodMk_left hN₁)]
    filter_upwards [hb'] with x hx
    have : Prod.mk x ⁻¹' (Prod.mk b ⁻¹' N₁) = ∅ := eq_empty_of_forall_notMem fun x' hx' => hx' hx
    rw [this]; exact measure_empty
  filter_upwards [test_null hQ 0 hN₁ h1] with w hw hp
  exact measure_eq_zero_iff_ae_notMem.1 (not_not.1 (hw hp))

end CriticalFK.P227
#print axioms CriticalFK.P227.lens_ae
#print axioms CriticalFK.P227.len_transfer
#print axioms CriticalFK.P227.extra_null
#print axioms CriticalFK.P227.rim_seed
#print axioms CriticalFK.P227.seed_rim
