import CriticalFK.P705Moved
import CriticalFK.P38Mobius

/-! P1917: moved tests compose. A test which goes into another one under w ↦ (z + a z') + a a' w goes through a third one near its
image under w ↦ z' + a' w (`region_split`, `test_split`). So moving a list of profiles twice is moving it once (`moved_twice`, for every
list), and a moved profile reads tests in one ball only (`moved_ball`, for the lists which grow under tighter tests, `Mono`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1917
open I01 P705

/-! ### Regions -/

theorem region_trans {z a z' a' : ℂ} {c d e : RegionCode} (h : RegionInto z' a' c d) (h' : RegionInto z a d e) :
    RegionInto (z + a * z') (a * a') c e := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  refine ⟨k, fun w hw => ?_⟩
  have h1 := hl _ (P571.region_mono d (slack_pos l).le (hk w hw))
  rwa [show z + a * (z' + a' * w) = z + a * z' + a * a' * w by ring] at h1

/-- The affine map on the sphere. -/
def aff (z a : ℂ) (ha : a ≠ 0) : ST1.Sphere ≃ₜ ST1.Sphere := P38.affineSphere a z ha

theorem aff_pt (z : ℂ) {a : ℂ} (ha : a ≠ 0) (w : ℂ) : aff z a ha (pt w) = pt (z + a * w) := by
  have := P38.affineSphere_some a z ha w
  rw [add_comm z]; exact this

theorem aff_infty (z : ℂ) {a : ℂ} (ha : a ≠ 0) : aff z a ha (OnePoint.infty : ST1.Sphere) = OnePoint.infty :=
  P38.affineSphere_infty a z ha

/-- Between the image of c under the first map and the preimage of e under the second one there is a code, near the image. -/
theorem region_split {z a z' a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) {c e : RegionCode}
    (h : RegionInto (z + a * z') (a * a') c e) {B : Set ST1.Sphere} (hB : IsOpen B)
    (hcB : ∃ k, aff z' a' ha' '' closedRegion c (slack k) ⊆ B) :
    ∃ (d : RegionCode) (l : ℕ), RegionInto z' a' c d ∧ RegionInto z a d e ∧ region d (slack l) ⊆ B := by
  obtain ⟨k0, h0⟩ := h
  obtain ⟨k1, h1⟩ := hcB
  set k := max (k0 + 1) k1
  have s1 : closedRegion c (slack k) ⊆ region c (slack k0) := iUnion₂_mono fun v _ =>
    Metric.closedBall_subset_ball (by linarith [slack_anti (le_max_left (k0+1) k1), slack_lt k0])
  have s2 : closedRegion c (slack k) ⊆ closedRegion c (slack k1) := iUnion₂_mono fun v _ =>
    Metric.closedBall_subset_closedBall (by linarith [slack_anti (le_max_right (k0+1) k1)])
  have hU : IsOpen (((aff z a ha) ⁻¹' region e 0 ∪ aff z' a' ha' '' region c (slack k0)) ∩ B) :=
    (((P571.region_open e 0).preimage (aff z a ha).continuous).union ((aff z' a' ha').isOpenMap _ (P571.region_open c _))).inter hB
  obtain ⟨d, l, d1, d2⟩ := P571.exists_code ((closedRegion_compact c (slack k)).image (aff z' a' ha').continuous) hU
    (subset_inter ((image_mono s1).trans subset_union_right) ((image_mono s2).trans h1))
  refine ⟨d, l, ⟨k, fun w hw => d1 ⟨pt w, ?_, aff_pt z' ha' w⟩⟩, ⟨l, fun w hw => ?_⟩, (d2 l le_rfl).trans inter_subset_right⟩
  · obtain ⟨v, hv, hv'⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨v, hv, Metric.ball_subset_closedBall hv'⟩
  · rcases (d2 l le_rfl hw).1 with h2 | ⟨u, hu, he⟩
    · rw [mem_preimage, aff_pt] at h2; exact h2
    · induction u using OnePoint.rec with
      | infty => rw [aff_infty] at he; exact absurd he.symm (OnePoint.coe_ne_infty w)
      | coe u =>
        have h3 := (aff_pt z' ha' u).symm.trans he
        have h4 : z' + a' * u = w := OnePoint.coe_injective h3
        have h5 := h0 u hu
        rwa [show z + a * z' + a * a' * u = z + a * w by rw [← h4]; ring] at h5

/-! ### Tests -/

theorem forall₂_trans {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} (h : ∀ a b c, R a b → S b c → T a c) :
    ∀ {l : List α} {m : List β} {n : List γ}, List.Forall₂ R l m → List.Forall₂ S m n → List.Forall₂ T l n
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 h2, .cons h3 h4 => .cons (h _ _ _ h1 h3) (forall₂_trans h h2 h4)

theorem forall₂_split {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} (h : ∀ a c, T a c → ∃ b, R a b ∧ S b c)
    {l : List α} {n : List γ} (H : List.Forall₂ T l n) : ∃ m, List.Forall₂ R l m ∧ List.Forall₂ S m n := by
  induction H with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons h1 _ ih =>
    obtain ⟨b, hb, hb'⟩ := h _ _ h1
    obtain ⟨m, hm, hm'⟩ := ih
    exact ⟨b :: m, .cons hb hm, .cons hb' hm'⟩

theorem test_trans {z a z' a' : ℂ} {c d e : TestCode} (h : TestInto z' a' c d) (h' : TestInto z a d e) :
    TestInto (z + a * z') (a * a') c e :=
  ⟨forall₂_trans (S := RegionInto z a) (T := RegionInto (z + a * z') (a * a')) (fun _ _ _ h1 h2 => region_trans h1 h2) h.1 h'.1, region_trans h.2.1 h'.2.1,
    forall₂_trans (fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, region_trans h1.2.2 h2.2.2⟩) h.2.2 h'.2.2⟩

/-- The support of a test in a ball: the closed buffers of its confinement lie in a larger ball in the end. -/
theorem image_bounded (z' : ℂ) {a' : ℂ} (ha' : a' ≠ 0) {q : ℕ} {ρ : ℝ} (h : testSupport q ⊆ Metric.closedBall 0 ρ) :
    ∃ k, aff z' a' ha' '' closedRegion (testCode q).2.1 (slack k) ⊆ pt '' Metric.ball (0:ℂ) (‖z'‖ + ‖a'‖ * (ρ + 1) + 1) := by
  obtain ⟨k, hk⟩ := (buffers_bounded (c := (testCode q).2.1) h).exists
  refine ⟨k, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hk hy
  refine ⟨z' + a' * w, mem_ball_zero_iff.2 ?_, (aff_pt z' ha' w).symm⟩
  rw [mem_ball_zero_iff] at hw
  have h4 := norm_add_le z' (a' * w)
  rw [norm_mul] at h4
  have := mul_le_mul_of_nonneg_left hw.le (norm_nonneg a')
  linarith

theorem support_ball {d : TestCode} {l : ℕ} {ρ : ℝ} (h : region d.2.1 (slack l) ⊆ pt '' Metric.ball (0:ℂ) ρ) :
    testSupport (Encodable.encode d) ⊆ Metric.closedBall 0 ρ := by
  refine (iInter_subset _ l).trans (closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall)
  rw [tests, testCode_encode] at hw
  obtain ⟨u, hu, he⟩ := h hw
  rw [← OnePoint.coe_injective he]
  exact Metric.ball_subset_closedBall hu

theorem test_split {z a z' a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) {q : ℕ} {e : TestCode} {ρ : ℝ}
    (hρ : testSupport q ⊆ Metric.closedBall 0 ρ) (h : TestInto (z + a * z') (a * a') (testCode q) e) :
    ∃ q' : ℕ, TestInto z' a' (testCode q) (testCode q') ∧ TestInto z a (testCode q') e ∧
      testSupport q' ⊆ Metric.closedBall 0 (‖z'‖ + ‖a'‖ * (ρ + 1) + 1) := by
  have free : ∀ c c', RegionInto (z + a * z') (a * a') c c' → ∃ d, RegionInto z' a' c d ∧ RegionInto z a d c' := fun c c' hc => by
    obtain ⟨d, _, h1, h2, _⟩ := region_split ha ha' hc isOpen_univ ⟨0, subset_univ _⟩
    exact ⟨d, h1, h2⟩
  obtain ⟨p, p1, p2⟩ := forall₂_split free h.1
  obtain ⟨d, l, d1, d2, d3⟩ := region_split ha ha' h.2.1 (OnePoint.isOpenMap_coe _ Metric.isOpen_ball) (image_bounded z' ha' hρ)
  obtain ⟨s, s1, s2⟩ := forall₂_split (R := fun t t' : ℕ × ℕ × RegionCode => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ RegionInto z' a' t.2.2 t'.2.2)
    (S := fun t t' : ℕ × ℕ × RegionCode => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ RegionInto z a t.2.2 t'.2.2) (fun t t' ht => by
      obtain ⟨b, b1, b2⟩ := free _ _ ht.2.2
      exact ⟨(t.1, t.2.1, b), ⟨rfl, rfl, b1⟩, ht.1, ht.2.1, b2⟩) h.2.2
  refine ⟨Encodable.encode ((p, d, s) : TestCode), ?_, ?_, support_ball (l := l) d3⟩
  · rw [testCode_encode]; exact ⟨p1, d1, s1⟩
  · rw [testCode_encode]; exact ⟨p2, d2, s2⟩

/-! ### Profiles -/

/-- A moved profile, the larger tests taken in K' only. -/
def movedIn (z a : ℂ) (K' : Set ℂ) (v : ℕ → ℝ≥0∞) (q : ℕ) : ℝ≥0∞ :=
  ⨆ (q' : ℕ) (_ : TestInto z a (testCode q) (testCode q')) (_ : testSupport q' ⊆ K'), v q'

/-- **Two moves are one move.** For every list v. -/
theorem moved_twice {z a z' a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) {q : ℕ} {ρ R : ℝ} (hρ : testSupport q ⊆ Metric.closedBall 0 ρ)
    (hR : ‖z'‖ + ‖a'‖ * (ρ + 1) + 1 ≤ R) (v : ℕ → ℝ≥0∞) :
    movedIn z' a' (Metric.closedBall 0 R) (movedTest z a v) q = movedTest (z + a * z') (a * a') v q := by
  refine le_antisymm (iSup_le fun q1 => iSup₂_le fun h1 _ => iSup₂_le fun q2 h2 => ?_) (iSup₂_le fun q2 h => ?_)
  · exact le_iSup₂_of_le q2 (test_trans h1 h2) le_rfl
  · obtain ⟨q1, h1, h2, h3⟩ := test_split ha ha' hρ h
    exact le_iSup_of_le q1 (le_iSup₂_of_le h1 (h3.trans (Metric.closedBall_subset_closedBall hR)) (le_iSup₂_of_le q2 h2 le_rfl))

/-- The test q' accepts fewer curves than q, up to the buffers. -/
def Tighter (q q' : ℕ) : Prop :=
  ∀ k, ∃ l, ∀ p, ((tests q' l).Accepts p → (tests q k).Accepts p) ∧ ((tests q' l).Reads p → (tests q k).Reads p)

/-- Tighter tests have larger profiles. -/
def Mono (v : ℕ → ℝ≥0∞) : Prop := ∀ q q', Tighter q q' → v q ≤ v q'

theorem mono_measurable : MeasurableSet {v : ℕ → ℝ≥0∞ | Mono v} := by
  have e : {v : ℕ → ℝ≥0∞ | Mono v} = ⋂ (q : ℕ) (q' : ℕ) (_ : Tighter q q'), {v | v q ≤ v q'} := by ext v; simp [Mono]
  rw [e]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply q) (measurable_pi_apply q')

/-- **A moved profile reads tests in one ball only.** -/
theorem moved_ball {z' a' : ℂ} {q : ℕ} {ρ R : ℝ} (hρ : testSupport q ⊆ Metric.closedBall 0 ρ)
    (hR : ‖z'‖ + ‖a'‖ * (ρ + 1) + 1 ≤ R) {v : ℕ → ℝ≥0∞} (hv : Mono v) :
    movedIn z' a' (Metric.closedBall 0 R) v q = movedTest z' a' v q := by
  refine le_antisymm (iSup_mono fun q' => iSup_mono fun _ => iSup_le fun _ => le_rfl) (iSup₂_le fun q' h => ?_)
  obtain ⟨d, m, h1, h2⟩ := region_between h.2.1 hρ
  let q2 := Encodable.encode (((testCode q').1,d,(testCode q').2.2) : TestCode)
  have hq2 : testCode q2 = ((testCode q').1,d,(testCode q').2.2) := testCode_encode _
  refine le_iSup_of_le q2 (le_iSup₂_of_le (by rw [hq2]; exact ⟨h.1, h1, h.2.2⟩) ?_ (hv _ _ fun k => ⟨max k m, fun p => ?_⟩))
  · refine ((iInter_subset _ m).trans (closure_minimal ?_ Metric.isClosed_closedBall)).trans (Metric.closedBall_subset_closedBall hR)
    rw [tests, hq2]
    exact (h2 m le_rfl).2
  · have key : ∀ p, (tests q2 (max k m)).Accepts p → (tests q' k).Accepts p := fun p hp => by
      rw [tests, hq2] at hp
      exact accepts_mono (le_max_left k m)
        ((h2 _ (le_max_right k m)).1.trans (P571.region_mono _ (slack_pos k).le)) hp
    exact ⟨key p, fun hp => ⟨key p hp.1, P546.loops_mono (slack_anti (le_max_left k m)) (by rw [hq2]) (by rw [hq2]) hp.2⟩⟩

/-- The profiles of an array of walks grow under tighter tests. -/
theorem array_mono (b : S12.ObservationArray (fun _ => WalkCode)) (g : ℕ → WalkCode → ℝ → ST1.Sphere) (V : ℕ → Set WalkCode)
    (c : ℕ → WalkCode → ℝ≥0∞) (hc : ∀ j q w, b.cost j q w = c j w)
    (ht : ∀ j q k, b.test j q k = {w | w ∈ V j ∧ (tests q k).Reads (g j w)}) : Mono b.lowerProfile ∧ Mono b.upperProfile := by
  have h1 (q q' : ℕ) (h : Tighter q q') (k : ℕ) : ∃ l, ∀ j, b.value j q k ≤ b.value j q' l := by
    obtain ⟨l, hl⟩ := h k
    refine ⟨l, fun j => le_iInf fun w => ?_⟩
    have hw : w.1 ∈ {w | w ∈ V j ∧ (tests q' l).Reads (g j w)} := by rw [← ht]; exact w.2
    refine iInf_le_of_le ⟨w.1, by rw [ht]; exact ⟨hw.1, (hl _).2 hw.2⟩⟩ ?_
    rw [hc, hc]
  exact ⟨fun q q' h => iSup_mono' fun k => (h1 q q' h k).imp fun l hl => liminf_le_liminf (Eventually.of_forall hl),
    fun q q' h => iSup_mono' fun k => (h1 q q' h k).imp fun l hl => limsup_le_limsup (Eventually.of_forall hl)⟩

theorem ordinary_mono {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : Ω) :
    Mono (ordinaryProfiles x ξ i ω).1 ∧ Mono (ordinaryProfiles x ξ i ω).2 :=
  array_mono (x.observations ξ i ω) (fun j w => walkPoint (x.finite i j ω).2.1 w) (fun j => {w | w.Valid (x.finite i j ω).2.1})
    (fun j w => ENNReal.ofReal ((w.steps.length : ℝ) / (x.unit j * S18.weight ξ i))) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end CriticalFK.P1917
#print axioms CriticalFK.P1917.moved_twice
#print axioms CriticalFK.P1917.moved_ball
#print axioms CriticalFK.P1917.ordinary_mono
