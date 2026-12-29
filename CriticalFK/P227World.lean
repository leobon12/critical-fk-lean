import CriticalFK.P227Couple
import CriticalFK.P227SlotMarkers
import CriticalFK.P223Final
import CriticalFK.P231Fields

/-! P227: the almost sure facts of the coupled experiment, in one structure. All later work is for one fixed sample. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- The two callers and their fields agree in O. -/
def Sm (d : DepthReader) (w : ComparisonSample) (O : Window) (s n s' n' : ℕ) : Prop :=
  SameInside O (slotData d s n (w.1, 0)) (slotData d s' n' (w.1, 0)) (unitScalar d w.1 s n) (unitScalar d w.1 s' n')

/-- The paths to y and y' in the two slots satisfy P6.13 in O. -/
def Mt (d : DepthReader) (w : ComparisonSample) (O : Window) (s n s' n' : ℕ) (y y' : Sph) : Prop :=
  Matches (callerRegion w s n) (callerRegion w s' n') O (callerChart w s n y) (callerChart w s' n' y') (fanPortion d w s n y) (fanPortion d w s' n' y')

/-- P6.13 for all sampled paths. -/
structure Sampled (d : DepthReader) (w : ComparisonSample) (O : Window) : Prop where
  tst : ∀ s n s' n' j j', Present d w.1 s n → Present d w.1 s' n' → Sm d w O s n s' n' → Mt d w O s n s' n' (targetPoint w s n j) (targetPoint w s' n' j')
  ext : ∀ s n s' n', Present d w.1 s n → Present d w.1 s' n' → SameDom d w.1 s n s' n' O → Sm d w O s n s' n' →
    ∀ᵐ y ∂(rim (w.1.quantum s n)).map (w.1.quantum s n).embed, y ∈ onSphere O → Mt d w O s n s' n' y y ∧ y ∈ (slotFan ∅ d w s' n').Y

/-- Almost every target is a good one. -/
theorem own {M : Set Sph} {d : DepthReader} {w : ComparisonSample} {s n : ℕ} (H : SlotOK M d w s n) :
    ∀ᵐ y ∂(rim (w.1.quantum s n)).map (w.1.quantum s n).embed, y ∈ (slotFan M d w s n).Y :=
  ae_map_chart (continuous_chart_embed _) H.valid.2.1 (rim_in_disk H.rim) (H.most.mono fun y hy => ⟨⟨y, hy.1, rfl⟩, hy.2⟩)

variable {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase}

theorem sampled_ae (I : Inp) (hP : ComparisonLaw d K U p q P) {Q : Measure ComparisonSample} [IsProbabilityMeasure Q] (hQ : FreshEndpointCoupling P Q)
    {O : Window} (hO : O ≤ U) : ∀ᵐ w ∂Q, Sampled d w O := by
  have hall := slot_ae I hP hQ
  have hall' : ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → SlotAll d w s n := hall.mono fun w h s n hp => (h s n hp).all
  have h1 : ∀ᵐ w ∂Q, ∀ s n s' n' j j', _ := ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun s' => ae_all_iff.2 fun n' =>
    ae_all_iff.2 fun j => ae_all_iff.2 fun j' => tests_ae I hP hQ hall' s n s' n' j j' O
  have h2 : ∀ᵐ w ∂Q, ∀ s n s' n', _ := ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun s' => ae_all_iff.2 fun n' =>
    extra_ae I hP hQ hall' s n s' n' hO
  filter_upwards [h1, h2, hall', ae_base hQ (lens_ae I hP)] with w a1 a2 a3 a4
  have back : ∀ s n, Present d w.1 s n → ∀ j, (w.1.quantum s n).inverse (targetPoint w s n j) = (w.2 s n).2 j := fun s n hp j =>
    slot_back (a3 s n hp).ok _ (good_ends (a3 s n hp).ok (test_good _ _ j)).2.1
  refine ⟨fun s n s' n' j j' hp hp' hs => ?_, fun s n s' n' hp hp' hd hs => ?_⟩
  · have h := a1 s n s' n' j j' hp hp' hs
    rw [← back s n hp j, ← back s' n' hp' j'] at h
    exact h
  · have H := (a3 s n hp).ok
    have H' := (a3 s' n' hp').ok
    have h3 : ∀ᵐ y ∂rim (w.1.quantum s n), (w.1.quantum s n).embed y ∈ onSphere O → (w.1.quantum s n).embed y ∈ (slotFan ∅ d w s' n').Y :=
      len_transfer (R := fun z => z ∈ (slotFan ∅ d w s' n').Y) H'.valid.2.1 H'.rim (a4 s n s' n' hp hp' O hO hd)
        (H'.most.mono fun y hy => ⟨⟨y, hy.1, rfl⟩, hy.2⟩)
    refine ae_map_chart (continuous_chart_embed _) H.valid.2.1 (rim_in_disk H.rim) ?_
    filter_upwards [a2 s n s' n' hp hp' hd, h3, H.most] with y h4 h5 h6 hyO
    refine ⟨?_, h5 hyO⟩
    have h7 := h4 hyO hs
    have e : (w.1.quantum s n).inverse ((w.1.quantum s n).embed y) = y := slot_back H y (good_ends H h6.1).2.1
    have h8 : PMatch O (slotData d s n (w.1, (w.2 s n).1, (w.1.quantum s n).inverse ((w.1.quantum s n).embed y)))
        (slotData d s' n' (w.1, (w.2 s' n').1, (w.1.quantum s' n').inverse ((w.1.quantum s n).embed y))) (unitScalar d w.1 s n) (unitScalar d w.1 s' n') := by
      rw [e]; exact h7
    exact h8

/-- How the endpoints of two slots are shared: V is the window where the sources are shared. -/
structure Cpl (d : DepthReader) (w : ComparisonSample) (V U : Window) : Prop where
  near : ∀ s n s' n', Present d w.1 s n → Present d w.1 s' n' → SameDom d w.1 s n s' n' V → ((slotCaller d w.1 s n).kind = 0 ↔ (slotCaller d w.1 s' n').kind = 0) →
    sourcePoint w s n ∈ onSphere V → sourcePoint w s' n' ∈ onSphere V → sourcePoint w s n = sourcePoint w s' n'
  same : ∀ s n s' n', Present d w.1 s n → Present d w.1 s' n' → InternalCaller (slotCaller d w.1 s n) (points U) →
    SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 s' n') → sourcePoint w s n = sourcePoint w s' n' ∧ ∀ k, targetPoint w s n k = targetPoint w s' n' k
  apart : ∀ s n s' n', Present d w.1 s n → Present d w.1 s' n' → (∃ k l, targetPoint w s n k = targetPoint w s' n' l) → (s, n) = (s', n') ∨
    InternalCaller (slotCaller d w.1 s n) (points U) ∧ SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 s' n')

theorem exists_coupling (I : Inp) (hP : ComparisonLaw d K U p q P) {V : Window} (hVU : V ≤ U) :
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧ ∀ᵐ w ∂Q, Cpl d w V U := by
  have := hP.1
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily I.b I.h I.f
  have hB := ae_baseOK' I hP hLg
  obtain ⟨Q, q1, q2, q3⟩ := coupling_apart (V := onSphere V) (Pr := P223.Prs d L) (R₁ := P223.Eq₁ d L U) (R₂ := P223.Eq₂ d L V) P
    (P223.open_on V).measurableSet (P223.meas_prs I.a.1.2 I.h hL) (P223.meas_eq₁ I.a.1.2 I.h hL) (P223.meas_eq₂ I.a.1.2 I.h hL)
    (hB.mono fun b h => P223.shares h hVU)
  refine ⟨Q, q1, q2, ?_⟩
  filter_upwards [q3, ae_base q2 hB] with w c hb
  have pr : ∀ s n, Present d w.1 s n → P223.Prs d L w.1 (s, n) := fun s n h => (P223.present_iff hb.gb (s, n)).1 h
  have sl : ∀ s n, Present d w.1 s n → slotCaller d w.1 s n = P223.rd d L w.1 (s, n) := fun s n h => slot_rd hb.gb (s, n) (pr s n h)
  refine ⟨fun s n s' n' hp hp' hd hk h1 h2 => ?_, fun s n s' n' hp hp' hi hs => ?_, fun s n s' n' hp hp' ⟨k, l, he⟩ => ?_⟩
  · have hm := c.1.meets (s, n) (pr s n hp) h1
    refine c.1.near (s, n) (s', n') ⟨pr s n hp, pr s' n' hp', hm.2.2.1, P223.key_iff.2 ⟨(dom_iff (sl s n hp) (sl s' n' hp') V).2 hd, ?_⟩⟩ h1 h2
    rw [← sl s n hp, ← sl s' n' hp']; exact decide_eq_decide.2 hk
  · refine c.1.same (s, n) (s', n') ⟨pr s n hp, pr s' n' hp', ?_, ?_⟩
    · rw [← sl s n hp]; exact hi
    · rw [← sl s n hp, ← sl s' n' hp']; exact hs
  · by_cases hij : (s, n) = (s', n')
    · exact Or.inl hij
    · refine Or.inr (by_contra fun hn => c.2 (s, n) (s', n') (pr s n hp) (pr s' n' hp') hij (fun hR => hn ?_) k l he)
      have h1 := hR.2.2
      rw [← sl s n hp, ← sl s' n' hp'] at h1
      exact h1

end CriticalFK.P227
#print axioms CriticalFK.P227.sampled_ae
#print axioms CriticalFK.P227.exists_coupling
