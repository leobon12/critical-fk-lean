import CriticalFK.P705Moved
import CriticalFK.P38Dilation

/-! P1914: moved tests. Moves compose (`moved_moved`, for every list of values), only tests near the image count
(`moved_near`), and for true profiles the trivial move changes nothing (`Regular`, `profilesOf_regular`,
`ordinary_regular`). So moving there and back gives the profile itself (`there_back`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1914
open I01 P705

/-! ### Regions -/

theorem region_slack (c : RegionCode) {k l : ℕ} (h : k ≤ l) : region c (slack l) ⊆ region c (slack k) :=
  P571.region_mono c (slack_anti h)

theorem region_zero (c : RegionCode) (k : ℕ) : region c 0 ⊆ region c (slack k) := P571.region_mono c (slack_pos k).le

theorem region_closed (c : RegionCode) (k : ℕ) : region c (slack k) ⊆ closedRegion c (slack k) :=
  iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall

theorem closed_region (c : RegionCode) {s t : ℝ} (h : s < t) : closedRegion c s ⊆ region c t :=
  iUnion₂_mono fun _ _ => Metric.closedBall_subset_ball (by linarith)

/-- The affine map on the sphere. -/
def aff (z a : ℂ) (ha : a ≠ 0) : ST1.Sphere ≃ₜ ST1.Sphere := P38.affineSphere a z ha

theorem aff_pt (z a : ℂ) (ha : a ≠ 0) (w : ℂ) : aff z a ha (pt w) = pt (z + a * w) :=
  (P38.affineSphere_some a z ha w).trans (by rw [add_comm]; rfl)

/-- A code between a region and a larger one, seen through two affine maps, inside a given open set V. -/
theorem region_mid {z a z' a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) {c c' : RegionCode}
    (h : RegionInto (z' + a' * z) (a' * a) c c') {V : Set ST1.Sphere} (hV : IsOpen V) {k1 : ℕ}
    (hc : aff z a ha '' closedRegion c (slack k1) ⊆ V) :
    ∃ d : RegionCode, RegionInto z a c d ∧ RegionInto z' a' d c' ∧ ∃ l, region d (slack l) ⊆ V := by
  obtain ⟨k0, h0⟩ := h
  let k := max k1 (k0 + 1)
  have hk : closedRegion c (slack k) ⊆ region c (slack k0) :=
    closed_region c ((slack_anti (le_max_right _ _)).trans_lt (slack_lt k0))
  have hk' : closedRegion c (slack k) ⊆ closedRegion c (slack k1) := iUnion₂_mono fun v _ =>
    Metric.closedBall_subset_closedBall (by linarith [slack_anti (le_max_left k1 (k0 + 1))])
  let U : Set ST1.Sphere := (aff z a ha '' region c (slack k0) ∪ aff z' a' ha' ⁻¹' region c' 0) ∩ V
  have hU : IsOpen U := (((aff z a ha).isOpenMap _ (P571.region_open _ _)).union
    ((P571.region_open _ _).preimage (aff z' a' ha').continuous)).inter hV
  obtain ⟨d, l, h1, h2⟩ := P571.exists_code ((closedRegion_compact c (slack k)).image (aff z a ha).continuous) hU
    (subset_inter ((image_mono hk).trans subset_union_left) ((image_mono hk').trans hc))
  refine ⟨d, ⟨k, fun w hw => ?_⟩, ⟨l, fun w hw => ?_⟩, l, fun y hy => (h2 l le_rfl hy).2⟩
  · rw [← aff_pt z a ha]
    exact h1 (mem_image_of_mem _ (region_closed c k hw))
  · obtain ⟨u, hu, he⟩ | h3 := (h2 l le_rfl hw).1
    · induction u using OnePoint.rec with
      | infty =>
        have h4 : aff z a ha pole = pole := P38.affineSphere_infty a z ha
        exact absurd (h4.symm.trans he) (OnePoint.infty_ne_coe w)
      | coe u =>
        have h4 : z + a * u = w := OnePoint.coe_injective ((aff_pt z a ha u).symm.trans he)
        have h5 := h0 u hu
        rw [← h4]
        convert h5 using 2
        ring
    · rw [← aff_pt z' a' ha']; exact h3

theorem region_comp {z a z' a' : ℂ} {c d c' : RegionCode} (h : RegionInto z a c d) (h' : RegionInto z' a' d c') :
    RegionInto (z' + a' * z) (a' * a) c c' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  refine ⟨k, fun w hw => ?_⟩
  convert hl _ (region_zero d l (hk w hw)) using 2
  ring

/-- The trivial move, with buffers. -/
theorem region_id {c c' : RegionCode} (h : RegionInto 0 1 c c') (k : ℕ) :
    ∃ l, ∀ m, l ≤ m → region c (slack m) ⊆ region c' (slack k) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l, fun m hm => (region_slack c hm).trans ?_⟩
  have h1 : region c (slack l) ∩ range pt ⊆ region c' 0 := by
    rintro _ ⟨hy, w, rfl⟩
    simpa using hl w hy
  have h2 : Dense (range (pt : ℂ → ST1.Sphere)) := OnePoint.denseRange_coe
  have h3 : region c' 0 ⊆ closedRegion c' 0 := iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
  exact (h2.open_subset_closure_inter (P571.region_open c _)).trans
    ((closure_minimal (h1.trans h3) (closedRegion_compact c' 0).isClosed).trans (closed_region c' (slack_pos k)))

/-- A code inside one buffer of c, which holds a smaller buffer of c. -/
theorem region_inner (c : RegionCode) (k : ℕ) :
    ∃ d : RegionCode, RegionInto 0 1 c d ∧ ∃ l, ∀ m, l ≤ m → region d (slack m) ⊆ region c (slack k) := by
  obtain ⟨d, l, h1, h2⟩ := P571.exists_code (closedRegion_compact c (slack (k + 1))) (P571.region_open c (slack k))
    (closed_region c (slack_lt k))
  exact ⟨d, ⟨k + 1, fun w hw => by simpa using h1 (region_closed c _ hw)⟩, l, h2⟩

/-- If the closed code, without slack, lies in the open set O of the plane, so do its closed buffers in the end. -/
theorem buffers_in {c : RegionCode} {L O : Set ℂ} (h : (⋂ k : ℕ, closure (pt ⁻¹' region c (slack k))) ⊆ L)
    (hL : Bornology.IsBounded L) (hO : IsOpen O) (hLO : L ⊆ O) : ∃ k, closedRegion c (slack k) ⊆ pt '' O := by
  obtain ⟨ρ, hρ⟩ := hL.subset_closedBall (0:ℂ)
  obtain ⟨k0, hk0⟩ := (buffers_bounded (h.trans hρ)).exists
  have hanti : Antitone fun k => closedRegion c (slack k) := fun k l hkl =>
    iUnion₂_mono fun v _ => Metric.closedBall_subset_closedBall (by linarith [slack_anti hkl])
  refine exists_subset_nhds_of_isCompact' (directed_of_isDirected_le hanti)
    (fun k => closedRegion_compact c _) (fun k => (closedRegion_compact c _).isClosed)
    ((OnePoint.isOpenMap_coe _ hO).mem_nhdsSet.2 fun y hy => ?_)
  obtain ⟨w, -, rfl⟩ := hk0 (mem_iInter.1 hy k0)
  exact ⟨w, hLO (h (mem_iInter.2 fun k => subset_closure
    (closed_region c (slack_lt k) (mem_iInter.1 hy (k + 1))))), rfl⟩

/-! ### Tests -/

theorem forall₂_mid {α β γ : Type*} {R : α → β → Prop} {P : α → γ → Prop} {Q : γ → β → Prop}
    (h : ∀ a b, R a b → ∃ c, P a c ∧ Q c b) {l : List α} {l' : List β} (hl : List.Forall₂ R l l') :
    ∃ m, List.Forall₂ P l m ∧ List.Forall₂ Q m l' := by
  induction hl with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons h1 _ ih =>
    obtain ⟨c, h2, h3⟩ := h _ _ h1
    obtain ⟨m, h4, h5⟩ := ih
    exact ⟨c :: m, .cons h2 h4, .cons h3 h5⟩

theorem forall₂_comp {α β γ : Type*} {R : α → β → Prop} {P : α → γ → Prop} {Q : γ → β → Prop}
    (h : ∀ a c b, P a c → Q c b → R a b) {l : List α} {m : List γ} {l' : List β} (h1 : List.Forall₂ P l m)
    (h2 : List.Forall₂ Q m l') : List.Forall₂ R l l' := by
  induction h1 generalizing l' with
  | nil => cases h2; exact .nil
  | cons h3 _ ih => cases h2 with | cons h4 h5 => exact .cons (h _ _ _ h3 h4) (ih h5)

theorem forall₂_end {α β : Type*} {P : ℕ → α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ (fun a b => ∃ n, ∀ m, n ≤ m → P m a b) l l') : ∃ n, ∀ m, n ≤ m → List.Forall₂ (P m) l l' := by
  induction h with
  | nil => exact ⟨0, fun _ _ => .nil⟩
  | cons h1 _ ih =>
    obtain ⟨n, hn⟩ := h1
    obtain ⟨n', hn'⟩ := ih
    exact ⟨max n n', fun m hm => .cons (hn m (le_of_max_le_left hm)) (hn' m (le_of_max_le_right hm))⟩

theorem forall₂_choose {α β : Type*} {P : α → β → Prop} (h : ∀ a, ∃ b, P a b) : ∀ l : List α, ∃ l', List.Forall₂ P l l'
  | [] => ⟨[], .nil⟩
  | a :: l => by
    obtain ⟨b, hb⟩ := h a
    obtain ⟨l', hl⟩ := forall₂_choose h l
    exact ⟨b :: l', .cons hb hl⟩

/-- A test between a test and a larger one, whose confinement in the end lies in V. -/
theorem test_mid {z a z' a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) {c c' : TestCode}
    (h : TestInto (z' + a' * z) (a' * a) c c') {V : Set ST1.Sphere} (hV : IsOpen V) {k1 : ℕ}
    (hc : aff z a ha '' closedRegion c.2.1 (slack k1) ⊆ V) :
    ∃ d : TestCode, TestInto z a c d ∧ TestInto z' a' d c' ∧ ∃ l, region d.2.1 (slack l) ⊆ V := by
  have mid : ∀ r r' : RegionCode, RegionInto (z' + a' * z) (a' * a) r r' → ∃ d, RegionInto z a r d ∧ RegionInto z' a' d r' :=
    fun r r' hr => by
      obtain ⟨d, h1, h2, -⟩ := region_mid ha ha' hr isOpen_univ (k1 := 0) (subset_univ _)
      exact ⟨d, h1, h2⟩
  obtain ⟨d1, a1, b1⟩ := forall₂_mid mid h.1
  obtain ⟨d2, a2, b2, hl⟩ := region_mid ha ha' h.2.1 hV hc
  obtain ⟨d3, a3, b3⟩ := forall₂_mid
    (P := fun t t' : ℕ × ℕ × RegionCode => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ RegionInto z a t.2.2 t'.2.2)
    (Q := fun t t' : ℕ × ℕ × RegionCode => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ RegionInto z' a' t.2.2 t'.2.2)
    (fun t t' ⟨e1, e2, e3⟩ => by
      obtain ⟨d, h1, h2⟩ := mid _ _ e3
      exact ⟨(t.1, t.2.1, d), ⟨rfl, rfl, h1⟩, e1, e2, h2⟩) h.2.2
  exact ⟨(d1, d2, d3), ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hl⟩

theorem test_comp {z a z' a' : ℂ} {c d c' : TestCode} (h : TestInto z a c d) (h' : TestInto z' a' d c') :
    TestInto (z' + a' * z) (a' * a) c c' :=
  ⟨forall₂_comp (R := RegionInto (z' + a' * z) (a' * a)) (P := RegionInto z a) (Q := RegionInto z' a')
      (fun _ _ _ e f => region_comp e f) h.1 h'.1,
    region_comp h.2.1 h'.2.1, forall₂_comp (R := fun t t' : ℕ × ℕ × RegionCode => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
      RegionInto (z' + a' * z) (a' * a) t.2.2 t'.2.2)
      (fun _ _ _ e f => ⟨e.1.trans f.1, e.2.1.trans f.2.1, region_comp e.2.2 f.2.2⟩) h.2.2 h'.2.2⟩

section Values
variable {β : Type} [CompleteLattice β]

/-- **Moves compose**, for every list of values. -/
theorem moved_moved {z a z' a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) (v : ℕ → β) (q : ℕ) :
    movedTest z a (movedTest z' a' v) q = movedTest (z' + a' * z) (a' * a) v q := by
  refine le_antisymm (iSup₂_le fun q' h => iSup₂_le fun q'' h' =>
    le_iSup₂_of_le q'' (test_comp h h') le_rfl) (iSup₂_le fun q'' h => ?_)
  obtain ⟨d, h1, h2, -⟩ := test_mid ha ha' h isOpen_univ (k1 := 0) (subset_univ _)
  refine le_iSup₂_of_le (Encodable.encode d) (by rwa [testCode_encode]) ?_
  exact le_iSup₂_of_le q'' (by rwa [testCode_encode]) le_rfl

/-- Larger tests have smaller values. -/
def Anti (v : ℕ → β) : Prop := ∀ q q', TestInto 0 1 (testCode q) (testCode q') → v q' ≤ v q

/-- The trivial move changes nothing. -/
def Regular (v : ℕ → β) : Prop := ∀ q, movedTest 0 1 v q = v q

theorem Regular.anti {v : ℕ → β} (h : Regular v) : Anti v := fun q q' hq => by
  rw [← h q]; exact le_iSup₂_of_le q' hq le_rfl

theorem moved_anti (z a : ℂ) (v : ℕ → β) : Anti (movedTest z a v) := fun q q' h =>
  iSup₂_le fun q'' h' => le_iSup₂_of_le q'' (by simpa using test_comp h h') le_rfl

/-- **There and back** gives the values themselves. -/
theorem there_back {z a : ℂ} (ha : a ≠ 0) {v : ℕ → β} (h : Regular v) (q : ℕ) :
    movedTest z a (movedTest (-z / a) a⁻¹ v) q = v q := by
  rw [moved_moved ha (inv_ne_zero ha), show -z / a + a⁻¹ * z = 0 by field_simp; ring, inv_mul_cancel₀ ha]
  exact h q

/-- **Only tests near the image count**: L holds the test, O is an open set around the image of L, K a closed one. -/
theorem moved_near {z a : ℂ} (ha : a ≠ 0) {v : ℕ → β} (hv : Anti v) {q : ℕ} {L O K : Set ℂ} (hq : testSupport q ⊆ L)
    (hL : Bornology.IsBounded L) (hO : IsOpen O) (hLO : ∀ w ∈ L, z + a * w ∈ O) (hK : IsClosed K) (hOK : O ⊆ K) :
    movedTest z a v q = ⨆ (q' : ℕ) (_ : TestInto z a (testCode q) (testCode q')) (_ : testSupport q' ⊆ K), v q' := by
  refine le_antisymm (iSup₂_le fun q' h => ?_) (iSup₂_mono fun q' _ => iSup_le fun _ => le_rfl)
  obtain ⟨k1, hk1⟩ := buffers_in (O := (fun w => z + a * w) ⁻¹' O) hq hL (hO.preimage (by fun_prop)) hLO
  obtain ⟨d, h1, h2, l, hl⟩ := test_mid (z' := 0) (a' := 1) ha one_ne_zero (by simpa using h)
    (OnePoint.isOpenMap_coe _ hO : IsOpen (pt '' O)) (k1 := k1) (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hk1 hy
      exact ⟨_, hw, (aff_pt z a ha w).symm⟩)
  have hd := testCode_encode d
  refine le_iSup₂_of_le (Encodable.encode d) (by rwa [hd]) (le_iSup_of_le ?_ (hv _ _ (by rwa [hd])))
  refine (iInter_subset _ l).trans (closure_minimal (fun w hw => hOK ?_) hK)
  rw [tests, hd] at hw
  obtain ⟨u, hu, he⟩ := hl hw
  rwa [← OnePoint.coe_injective he]

end Values

/-! ### The profiles are regular -/

/-- The regions of c with buffer l lie in those of c' with buffer k. -/
def Below (c : TestCode) (l : ℕ) (c' : TestCode) (k : ℕ) : Prop :=
  List.Forall₂ (fun r r' => region r (slack l) ⊆ region r' (slack k)) c.1 c'.1 ∧
  region c.2.1 (slack l) ⊆ region c'.2.1 (slack k) ∧
  List.Forall₂ (fun t t' : ℕ × ℕ × RegionCode => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
    region t.2.2 (slack l) ⊆ region t'.2.2 (slack k)) c.2.2 c'.2.2

theorem below_accepts {c c' : TestCode} {k l : ℕ} (h : Below c l c' k) {p : ℝ → ST1.Sphere}
    (hp : (bufferedTest c l).Accepts p) : (bufferedTest c' k).Accepts p := by
  obtain ⟨v, h1, h2, h3, h4⟩ := hp
  have hn : c'.1.length = c.1.length := h.1.length_eq.symm
  refine ⟨fun i => v (Fin.cast hn i), fun i j hij => h1 hij, fun i => ⟨(h2 _).1, ?_⟩, h3.trans h.2.1, fun q hq => ?_⟩
  · have h5 := h.1.get (i := i.1) (hn ▸ i.2) i.2
    exact h5 (h2 (Fin.cast hn i)).2
  · obtain ⟨t', ht', he⟩ := List.mem_filterMap.1 hq
    obtain ⟨t, ht, e1, e2, e3⟩ := P546.forall₂_right h.2.2 ht'
    by_cases hc : t'.1 < c'.1.length ∧ t'.2.1 < c'.1.length
    · rw [dite_eq_left hc] at he
      obtain rfl := Option.some.inj he
      have hc' : t.1 < c.1.length ∧ t.2.1 < c.1.length := by rw [e1, e2, ← hn]; exact hc
      have h5 := h4 (⟨t.1, hc'.1⟩, ⟨t.2.1, hc'.2⟩, region t.2.2 (slack l)) (List.mem_filterMap.2 ⟨t, ht, dite_eq_left hc'⟩)
      obtain ⟨n1, n2, R⟩ := t
      obtain ⟨n1', n2', R'⟩ := t'
      dsimp only at e1 e2 e3 h5
      subst e1 e2
      exact ⟨h5.1, h5.2.trans e3⟩
    · simp [hc] at he

theorem below_reads {c c' : TestCode} {k l : ℕ} (h : Below c l c' k) {p : ℝ → ST1.Sphere}
    (hp : (bufferedTest c l).Reads p) : (bufferedTest c' k).Reads p :=
  ⟨below_accepts h hp.1, P546.loops_move (Homeomorph.refl _) h.1.length_eq h.2.2 hp.2⟩

theorem below_of_into {c c' : TestCode} (h : TestInto 0 1 c c') (k : ℕ) : ∃ l, Below c l c' k := by
  obtain ⟨n1, h1⟩ := forall₂_end (P := fun m r r' => region r (slack m) ⊆ region r' (slack k))
    (h.1.imp fun _ _ hr => region_id hr k)
  obtain ⟨n2, h2⟩ := region_id h.2.1 k
  obtain ⟨n3, h3⟩ := forall₂_end (P := fun m (t t' : ℕ × ℕ × RegionCode) => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
      region t.2.2 (slack m) ⊆ region t'.2.2 (slack k)) (h.2.2.imp fun _ _ hr => by
    obtain ⟨n, hn⟩ := region_id hr.2.2 k
    exact ⟨n, fun m hm => ⟨hr.1, hr.2.1, hn m hm⟩⟩)
  exact ⟨max n1 (max n2 n3), h1 _ (by simp), h2 _ (by simp), h3 _ (by simp)⟩

theorem below_inner (c : TestCode) (k : ℕ) : ∃ d, TestInto 0 1 c d ∧ ∃ l, Below d l c k := by
  obtain ⟨d1, h1⟩ := forall₂_choose (fun r => region_inner r k) c.1
  obtain ⟨d2, a2, n2, b2⟩ := region_inner c.2.1 k
  obtain ⟨d3, h3⟩ := forall₂_choose (P := fun t t' : ℕ × ℕ × RegionCode => (t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
      RegionInto 0 1 t.2.2 t'.2.2) ∧ ∃ l, ∀ m, l ≤ m → region t'.2.2 (slack m) ⊆ region t.2.2 (slack k)) (fun t => by
    obtain ⟨d, a, b⟩ := region_inner t.2.2 k
    exact ⟨(t.1, t.2.1, d), ⟨rfl, rfl, a⟩, b⟩) c.2.2
  obtain ⟨n1, b1⟩ := forall₂_end (P := fun m r r' => region r (slack m) ⊆ region r' (slack k))
    ((h1.imp fun _ _ h => h.2).flip)
  obtain ⟨n3, b3⟩ := forall₂_end (P := fun m (t t' : ℕ × ℕ × RegionCode) => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
      region t.2.2 (slack m) ⊆ region t'.2.2 (slack k)) ((h3.imp fun t t' h =>
    (show ∃ l, ∀ m, l ≤ m → t'.1 = t.1 ∧ t'.2.1 = t.2.1 ∧ region t'.2.2 (slack m) ⊆ region t.2.2 (slack k) by
      obtain ⟨n, hn⟩ := h.2
      exact ⟨n, fun m hm => ⟨h.1.1.symm, h.1.2.1.symm, hn m hm⟩⟩)).flip)
  exact ⟨(d1, d2, d3), ⟨h1.imp fun _ _ h => h.1, a2, h3.imp fun _ _ h => h.1⟩, max n1 (max n2 n3),
    b1 _ (by simp), b2 _ (by simp), b3 _ (by simp)⟩

section Values
variable {β : Type} [CompleteLattice β]

/-- A supremum over buffers of values which only fall when a buffered test grows is regular. -/
theorem regular_of {u : ℕ → ℕ → β} (h : ∀ q q' k l, Below (testCode q) l (testCode q') k → u q' k ≤ u q l) :
    Regular fun q => ⨆ k, u q k := fun q => by
  refine le_antisymm (iSup₂_le fun q' hq => iSup_le fun k => ?_) (iSup_le fun k => ?_)
  · obtain ⟨l, hl⟩ := below_of_into hq k
    exact le_iSup_of_le l (h _ _ _ _ hl)
  · obtain ⟨d, h1, l, h2⟩ := below_inner (testCode q) k
    exact le_iSup₂_of_le (Encodable.encode d) (by rwa [testCode_encode])
      (le_iSup_of_le l (h _ _ _ _ (by rwa [testCode_encode])))

end Values

/-- The profiles of an array whose values fall when a buffered test grows. -/
theorem array_regular {W : ℕ → Type} {A : S12.ObservationArray W}
    (h : ∀ q q' k l, Below (testCode q) l (testCode q') k → ∀ j, A.value j q' k ≤ A.value j q l) :
    Regular A.lowerProfile ∧ Regular A.upperProfile :=
  ⟨regular_of (u := fun q k => liminf (fun j => A.value j q k) atTop) fun q q' k l hb =>
      liminf_le_liminf (Eventually.of_forall (h q q' k l hb)),
    regular_of (u := fun q k => limsup (fun j => A.value j q k) atTop) fun q q' k l hb =>
      limsup_le_limsup (Eventually.of_forall (h q q' k l hb))⟩

/-- **The passage profiles of finite maps in a chart are regular.** -/
theorem passage_regular (x : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere)) (T : CostUnits) (a : ℕ) :
    Regular (placedPassage x f (T.passage a)).lowerProfile ∧ Regular (placedPassage x f (T.passage a)).upperProfile :=
  array_regular fun _ _ _ _ h _ => le_iInf fun w => iInf_le_of_le ⟨w.1, w.2.1, below_reads h w.2.2⟩ le_rfl

/-- **The profiles of an ordinary extraction are regular.** -/
theorem ordinary_regular {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : Ω) :
    Regular (ordinaryProfiles x ξ i ω).1 ∧ Regular (ordinaryProfiles x ξ i ω).2 :=
  array_regular fun _ _ _ _ h _ => le_iInf fun w => iInf_le_of_le ⟨w.1, w.2.1, below_reads h w.2.2⟩ le_rfl

theorem surface_regular {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (y : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) :
    Regular (surfacePassage g y T ω).1 ∧ Regular (surfacePassage g y T ω).2 := passage_regular _ _ T 0

end CriticalFK.P1914
#print axioms CriticalFK.P1914.there_back
#print axioms CriticalFK.P1914.moved_near
#print axioms CriticalFK.P1914.ordinary_regular
