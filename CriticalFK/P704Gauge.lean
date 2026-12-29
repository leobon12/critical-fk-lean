import CriticalFK.P546Reads
import CriticalFK.P704Core
import CriticalFK.P502ObservationTopology
import CriticalFK.P30EL
import CriticalFK.P571Codes

/-! P704. The profiles in the chart A ∘ f are a Borel function of A and the profiles in the chart f (`gauge_read`). A test
moved by A is squeezed between tests from the list: finite unions of rational balls lie between a compact set and a
neighbourhood. This works for every homeomorphism A. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P704
open I01

/-! Two tables of values with squeezed tests have the same profiles, up to a choice of tests. -/

theorem squeeze {V W : ℕ → ℕ → ℕ → ℝ≥0∞} {D : ℕ → ℕ → Prop} (h1 : ∀ q r, D q r → ∃ m, ∀ j k, V j r k ≤ W j q m)
    (h2 : ∀ q k, ∃ r, D q r ∧ ∃ m, ∀ j, W j q k ≤ V j r m) (q : ℕ) :
    (⨆ k, liminf (fun j => W j q k) atTop) = ⨆ r, (if D q r then ⨆ k, liminf (fun j => V j r k) atTop else 0) ∧
    (⨆ k, limsup (fun j => W j q k) atTop) = ⨆ r, (if D q r then ⨆ k, limsup (fun j => V j r k) atTop else 0) := by
  constructor <;> refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun r => ?_)
  · obtain ⟨r, hr, m, hm⟩ := h2 q k
    refine le_iSup_of_le r ?_
    rw [ite_eq_left hr]
    exact le_iSup_of_le m (liminf_le_liminf (Eventually.of_forall hm))
  · split_ifs with hr
    · obtain ⟨m, hm⟩ := h1 q r hr
      exact iSup_le fun k => le_iSup_of_le m (liminf_le_liminf (Eventually.of_forall fun j => hm j k))
    · exact bot_le
  · obtain ⟨r, hr, m, hm⟩ := h2 q k
    refine le_iSup_of_le r ?_
    rw [ite_eq_left hr]
    exact le_iSup_of_le m (limsup_le_limsup (Eventually.of_forall hm))
  · split_ifs with hr
    · obtain ⟨m, hm⟩ := h1 q r hr
      exact iSup_le fun k => le_iSup_of_le m (limsup_le_limsup (Eventually.of_forall fun j => hm j k))
    · exact bot_le

/-! Regions. -/

theorem region_mono (c : RegionCode) {a b : ℝ} (h : a ≤ b) : region c a ⊆ region c b :=
  iUnion₂_mono fun v _ => Metric.ball_subset_ball (by linarith)

/-- Finite unions of rational balls lie between a compact set and an open neighbourhood, with some slack. -/
theorem region_between {K U : Set ST1.Sphere} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ c : RegionCode, K ⊆ region c 0 ∧ ∀ᶠ n : ℕ in atTop, region c (1 / ((n : ℝ) + 1)) ⊆ U := by
  refine hK.induction_on (p := fun S => ∃ c : RegionCode, S ⊆ region c 0 ∧
    ∀ᶠ n : ℕ in atTop, region c (1 / ((n : ℝ) + 1)) ⊆ U) ?_ ?_ ?_ ?_
  · exact ⟨[], empty_subset _, Eventually.of_forall fun n => by simp [region]⟩
  · rintro S T hST ⟨c, h1, h2⟩
    exact ⟨c, hST.trans h1, h2⟩
  · rintro S T ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    have ha (a : ℝ) : region (c ++ d) a = region c a ∪ region d a := by
      ext z; simp [region, or_and_right, exists_or]
    exact ⟨c ++ d, by rw [ha]; exact union_subset_union h1 h3, by
      filter_upwards [h2, h4] with n u v; rw [ha]; exact union_subset u v⟩
  · intro z hz
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU z (h hz)
    obtain ⟨v, hv⟩ := P571.center_dense.exists_dist_lt z (show 0 < r / 4 by positivity)
    obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show r / 4 < r / 2 by linarith)
    have e : rationalCenter (v.1,v.2.1,ρ) = rationalCenter v := rfl
    have hs (a : ℝ) : region [(v.1,v.2.1,ρ)] a = Metric.ball (rationalCenter v) (ρ + a) := by simp [region, e]
    refine ⟨Metric.ball (rationalCenter v) ρ, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (hv.trans h1)),
      [(v.1,v.2.1,ρ)], by rw [hs, add_zero], ?_⟩
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (show 0 < r / 4 by positivity))
    filter_upwards [ht] with n hn
    rw [hs]
    refine (fun y hy => hb ?_)
    have h3 : dist y (rationalCenter v) < ρ + 1 / ((n : ℝ) + 1) := hy
    have h4 := dist_triangle y (rationalCenter v) z
    rw [dist_comm (rationalCenter v) z] at h4
    exact Metric.mem_ball.2 (by linarith)

/-- The closure of a buffered region lies in the region with a larger buffer. -/
theorem region_closure (c : RegionCode) {a b : ℝ} (h : a < b) : closure (region c a) ⊆ region c b := by
  have hc : IsClosed (⋃ v ∈ c, Metric.closedBall (rationalCenter v) ((v.2.2 : ℝ) + a)) :=
    (List.finite_toSet c).isClosed_biUnion fun v _ => Metric.isClosed_closedBall
  refine (closure_minimal (iUnion₂_mono fun v _ => Metric.ball_subset_closedBall) hc).trans
    (iUnion₂_mono fun v _ => Metric.closedBall_subset_ball (show (v.2.2 : ℝ) + a < v.2.2 + b by linarith))

/-! Tests. -/

/-- A moves the test c with buffer a into the test d with buffer b. -/
def Fits (A : ST1.Sphere → ST1.Sphere) (c : TestCode) (a : ℝ) (d : TestCode) (b : ℝ) : Prop :=
  List.Forall₂ (fun r s => MapsTo A (region r a) (region s b)) c.1 d.1 ∧ MapsTo A (region c.2.1 a) (region d.2.1 b) ∧
    List.Forall₂ (fun r s => r.1 = s.1 ∧ r.2.1 = s.2.1 ∧ MapsTo A (region r.2.2 a) (region s.2.2 b)) c.2.2 d.2.2

/-- The test with an arbitrary buffer. -/
def slackTest (c : TestCode) (a : ℝ) : S12.BufferedTest ST1.Sphere where
  ports := c.1.length
  port i := region c.1[i] a
  confinement := region c.2.1 a
  subpaths := c.2.2.filterMap fun t =>
    if h : t.1 < c.1.length ∧ t.2.1 < c.1.length then some (⟨t.1, h.1⟩, ⟨t.2.1, h.2⟩, region t.2.2 a) else none
  loops := loopRegions c a

theorem fits_accepts {A : ST1.Sphere → ST1.Sphere} {c d : TestCode} {a b : ℝ} (h : Fits A c a d b) {p : ℝ → ST1.Sphere}
    (hp : (slackTest c a).Accepts p) : (slackTest d b).Accepts fun t => A (p t) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := hp
  have hl : d.1.length = c.1.length := h1.length_eq.symm
  refine ⟨fun i => v (Fin.cast hl i), fun i j hij => hv hij, fun i => ⟨(hv1 (Fin.cast hl i)).1, ?_⟩, ?_, ?_⟩
  · have := (List.forall₂_iff_get.1 h1).2 i.val (by have := i.isLt; change _ < d.1.length at this; omega) i.isLt
    exact this (hv1 (Fin.cast hl i)).2
  · rintro _ ⟨t, ht, rfl⟩
    exact h2 (hv2 ⟨t, ht, rfl⟩)
  · intro q hq
    obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 hq
    split_ifs at e with hsl
    cases e
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hs
    have hn' : n < c.2.2.length := by rw [h3.length_eq]; exact hn
    obtain ⟨e1, e2, e3⟩ := (List.forall₂_iff_get.1 h3).2 n hn' hn
    simp only [List.get_eq_getElem] at e1 e2 e3
    have hc : (c.2.2[n]).1 < c.1.length ∧ (c.2.2[n]).2.1 < c.1.length := by rw [e1, e2, ← hl]; exact hsl
    have := hv3 (⟨_, hc.1⟩, ⟨_, hc.2⟩, region (c.2.2[n]).2.2 a)
      (List.mem_filterMap.2 ⟨c.2.2[n], List.getElem_mem hn', dite_eq_left hc⟩)
    have c1 : (Fin.cast hl ⟨(d.2.2[n]).1, hsl.1⟩ : Fin c.1.length) = ⟨(c.2.2[n]).1, hc.1⟩ := Fin.ext e1.symm
    have c2 : (Fin.cast hl ⟨(d.2.2[n]).2.1, hsl.2⟩ : Fin c.1.length) = ⟨(c.2.2[n]).2.1, hc.2⟩ := Fin.ext e2.symm
    refine ⟨?_, ?_⟩
    · have h0 := this.1
      change (c.2.2[n]).1 ≤ (c.2.2[n]).2.1 at h0
      change (d.2.2[n]).1 ≤ (d.2.2[n]).2.1
      rwa [← e1, ← e2]
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ Icc (v ⟨(c.2.2[n]).1, hc.1⟩) (v ⟨(c.2.2[n]).2.1, hc.2⟩) :=
        ⟨(congrArg v c1).symm.trans_le ht.1, ht.2.trans_eq (congrArg v c2)⟩
      exact e3 (this.2 ⟨t, ht', rfl⟩)

theorem fits_reads (A : ST1.Sphere ≃ₜ ST1.Sphere) {c d : TestCode} {a b : ℝ} (h : Fits A c a d b) {p : ℝ → ST1.Sphere}
    (hp : (slackTest c a).Reads p) : (slackTest d b).Reads fun t => A (p t) :=
  ⟨fits_accepts h hp.1, P546.loops_move A h.1.length_eq h.2.2 hp.2⟩

theorem tests_slack (q k : ℕ) : tests q k = slackTest (testCode q) (1 / ((k : ℝ) + 1)) := rfl

/-- For every test there is one from the list, a bit larger after moving by A, and still inside a larger buffer. -/
theorem fits_between (A : ST1.Sphere ≃ₜ ST1.Sphere) (c : TestCode) {a b : ℝ} (h : a < b) :
    ∃ d : TestCode, Fits A.symm c a d 0 ∧ ∀ᶠ n : ℕ in atTop, Fits A d (1 / ((n : ℝ) + 1)) c b := by
  have one (r : RegionCode) : ∃ s : RegionCode, MapsTo A.symm (region r a) (region s 0) ∧
      ∀ᶠ n : ℕ in atTop, MapsTo A (region s (1 / ((n : ℝ) + 1))) (region r b) := by
    obtain ⟨s, h1, h2⟩ := region_between (K := A.symm '' closure (region r a)) (U := A ⁻¹' region r b)
      (isClosed_closure.isCompact.image A.symm.continuous) ((P502.region_open r b).preimage A.continuous) (by
        rintro _ ⟨z, hz, rfl⟩
        simpa using region_closure r h hz)
    exact ⟨s, fun z hz => h1 ⟨z, subset_closure hz, rfl⟩, h2.mono fun n hn z hz => hn hz⟩
  have ports (l : List RegionCode) : ∃ l' : List RegionCode,
      List.Forall₂ (fun r s => MapsTo A.symm (region r a) (region s 0)) l l' ∧
      ∀ᶠ n : ℕ in atTop, List.Forall₂ (fun r s => MapsTo A (region r (1 / ((n : ℝ) + 1))) (region s b)) l' l := by
    induction l with
    | nil => exact ⟨[], .nil, Eventually.of_forall fun _ => .nil⟩
    | cons r l ih =>
      obtain ⟨l', h1, h2⟩ := ih
      obtain ⟨s, h3, h4⟩ := one r
      exact ⟨s :: l', .cons h3 h1, by filter_upwards [h2, h4] with n u v using .cons v u⟩
  have subs (l : List (ℕ × ℕ × RegionCode)) : ∃ l' : List (ℕ × ℕ × RegionCode),
      List.Forall₂ (fun r s => r.1 = s.1 ∧ r.2.1 = s.2.1 ∧ MapsTo A.symm (region r.2.2 a) (region s.2.2 0)) l l' ∧
      ∀ᶠ n : ℕ in atTop, List.Forall₂ (fun r s => r.1 = s.1 ∧ r.2.1 = s.2.1 ∧
        MapsTo A (region r.2.2 (1 / ((n : ℝ) + 1))) (region s.2.2 b)) l' l := by
    induction l with
    | nil => exact ⟨[], .nil, Eventually.of_forall fun _ => .nil⟩
    | cons r l ih =>
      obtain ⟨l', h1, h2⟩ := ih
      obtain ⟨s, h3, h4⟩ := one r.2.2
      exact ⟨(r.1,r.2.1,s) :: l', .cons ⟨rfl, rfl, h3⟩ h1, by
        filter_upwards [h2, h4] with n u v using .cons ⟨rfl, rfl, v⟩ u⟩
  obtain ⟨l1, p1, p2⟩ := ports c.1
  obtain ⟨s, q1, q2⟩ := one c.2.1
  obtain ⟨l2, r1, r2⟩ := subs c.2.2
  exact ⟨(l1,s,l2), ⟨p1, q1, r1⟩, by filter_upwards [p2, q2, r2] with n u v w using ⟨u, v, w⟩⟩

/-! The Borel map. -/

/-- The test r of the list covers the test q moved back by A. -/
def Covers (A : ST1.Sphere ≃ₜ ST1.Sphere) (q r : ℕ) : Prop :=
  ∃ m : ℕ, Fits A.symm (testCode q) (1 / ((m : ℝ) + 1)) (testCode r) 0

theorem covers_measurable (q r : ℕ) : MeasurableSet {f : P589.HomeoCode | Covers f.homeo q r} := by
  have one (c d : RegionCode) (a : ℝ) :
      MeasurableSet {f : P589.HomeoCode | MapsTo f.homeo.symm (region c a) (region d 0)} := by
    have e : {f : P589.HomeoCode | MapsTo f.homeo.symm (region c a) (region d 0)} =
        ⋂ z ∈ (region d 0)ᶜ, {f : P589.HomeoCode | f.val z ∈ (region c a)ᶜ} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
      constructor
      · intro h z hz hc
        rw [← f.homeo_apply] at hc
        exact hz (by simpa using h hc)
      · intro h z hz
        by_contra hn
        have := h _ hn
        rw [← f.homeo_apply, Homeomorph.apply_symm_apply] at this
        exact this hz
    rw [e]
    refine (isClosed_biInter fun z _ => ?_).measurableSet
    exact (P502.region_open c a).isClosed_compl.preimage ((continuous_eval_const z).comp continuous_subtype_val)
  have all {α β : Type} (R : P589.HomeoCode → α → β → Prop) (hR : ∀ x y, MeasurableSet {f | R f x y}) (l : List α)
      (l' : List β) : MeasurableSet {f | List.Forall₂ (R f) l l'} := by
    induction l generalizing l' with
    | nil => cases l' <;> simp
    | cons x l ih =>
      cases l' with
      | nil => simp
      | cons y l' => simp only [List.forall₂_cons]; exact (hR x y).inter (ih l')
  simp only [Covers, Fits, ofPred_exists]
  refine MeasurableSet.iUnion fun m => (all _ (fun x y => one x y _) _ _).inter ((one _ _ _).inter (all _ (fun x y => ?_) _ _))
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (one _ _ _))

/-- The profiles after moving the chart by A. -/
def gaugeRead (p : P589.HomeoCode × SurfaceProfiles) : SurfaceProfiles := fun a q =>
  ((⨆ r, if Covers p.1.homeo q r then (p.2 a r).1.1 else 0,⨆ r, if Covers p.1.homeo q r then (p.2 a r).1.2 else 0),
    (⨆ r, if Covers p.1.homeo q r then (p.2 a r).2.1 else 0,⨆ r, if Covers p.1.homeo q r then (p.2 a r).2.2 else 0))

theorem gaugeRead_measurable : Measurable gaugeRead := by
  have h (q r : ℕ) : MeasurableSet {p : P589.HomeoCode × SurfaceProfiles | Covers p.1.homeo q r} :=
    measurable_fst (covers_measurable q r)
  refine Measurable.of_eval fun a => Measurable.of_eval fun q => ?_
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_) <;>
    exact Measurable.iSup fun r => Measurable.ite (h q r) (by fun_prop) measurable_const

theorem profiles_gauge (A : ST1.Sphere ≃ₜ ST1.Sphere) (x : ℕ → Σ k : ℕ, FiniteSample k)
    (f f' : ℕ → C(ST1.Sphere,ST1.Sphere)) (hf : ∀ j z, f' j z = A (f j z)) (T : CostUnits) :
    profilesOf x f' T = gaugeRead (P589.homeoCode A,profilesOf x f T) := by
  -- larger tests accept more, so their values are smaller
  have passage (a : ℕ) {q r k m : ℕ} {B : ST1.Sphere ≃ₜ ST1.Sphere} {g g' : ℕ → C(ST1.Sphere,ST1.Sphere)}
      (hg : ∀ j z, g' j z = B (g j z)) (h : Fits B (testCode q) (1 / ((k : ℝ) + 1)) (testCode r) (1 / ((m : ℝ) + 1)))
      (j : ℕ) : (placedPassage x g' (T.passage a)).value j r m ≤ (placedPassage x g (T.passage a)).value j q k := by
    refine le_iInf fun w => ?_
    refine iInf_le_of_le (⟨w.1, w.2.1, ?_⟩ : (placedPassage x g' (T.passage a)).test j r m) le_rfl
    have := fits_reads B h (p := fun t => g j (walkPoint (x j).2 w.1 t)) w.2.2
    simpa only [tests_slack, hg] using this
  have length (a : ℕ) {q r k m : ℕ} {B : ST1.Sphere → ST1.Sphere} {g g' : ℕ → C(ST1.Sphere,ST1.Sphere)}
      (hg : ∀ j z, g' j z = B (g j z)) (h : Fits B (testCode q) (1 / ((k : ℝ) + 1)) (testCode r) (1 / ((m : ℝ) + 1)))
      (j : ℕ) : (placedLength g' (T.length a)).value j r m ≤ (placedLength g (T.length a)).value j q k := by
    refine P30.extremalLength_anti _ fun γ hγ => ?_
    have := fits_accepts h (p := S12.curveRead ((g j).comp γ)) hγ
    have e : (fun t => B (S12.curveRead ((g j).comp γ) t)) = S12.curveRead ((g' j).comp γ) := by
      funext t
      unfold S12.curveRead
      split_ifs <;> simp [hg]
    rwa [e] at this
  have hf' (j : ℕ) (z : ST1.Sphere) : f j z = A.symm (f' j z) := by rw [hf]; simp
  -- the first condition of `squeeze`
  have fit1 {q r : ℕ} (h : Covers A q r) : ∃ m : ℕ, ∀ k : ℕ,
      Fits A.symm (testCode q) (1 / ((m : ℝ) + 1)) (testCode r) (1 / ((k : ℝ) + 1)) := by
    obtain ⟨m, h1, h2, h3⟩ := h
    refine ⟨m, fun k => ?_⟩
    have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨h1.imp fun _ _ h => h.mono_right (region_mono _ hk), h2.mono_right (region_mono _ hk),
      h3.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.mono_right (region_mono _ hk)⟩⟩
  -- the second one
  have fit2 (q k : ℕ) : ∃ r, Covers A q r ∧ ∃ m : ℕ,
      Fits A (testCode r) (1 / ((m : ℝ) + 1)) (testCode q) (1 / ((k : ℝ) + 1)) := by
    have hk : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨d, h1, h2⟩ := fits_between A (testCode q) hk
    have e : testCode (Encodable.encode d) = d := by simp [testCode]
    obtain ⟨m, hm⟩ := h2.exists
    exact ⟨Encodable.encode d, ⟨k + 1, by rw [e]; exact h1⟩, m, by rw [e]; exact hm⟩
  funext a q
  have P := squeeze (V := fun j r k => (placedPassage x f (T.passage a)).value j r k)
    (W := fun j r k => (placedPassage x f' (T.passage a)).value j r k) (D := Covers A)
    (fun q r h => (fit1 h).imp fun m hm j k => passage a hf' (hm k) j)
    (fun q k => (fit2 q k).imp fun r h => ⟨h.1, h.2.imp fun m hm j => passage a hf hm j⟩) q
  have L := squeeze (V := fun j r k => (placedLength f (T.length a)).value j r k)
    (W := fun j r k => (placedLength f' (T.length a)).value j r k) (D := Covers A)
    (fun q r h => (fit1 h).imp fun m hm j k => length a hf' (hm k) j)
    (fun q k => (fit2 q k).imp fun r h => ⟨h.1, h.2.imp fun m hm j => length a hf hm j⟩) q
  simp only [gaugeRead, P589.homeoCode_homeo]
  exact Prod.ext (Prod.ext P.1 P.2) (Prod.ext L.1 L.2)

end CriticalFK.P704
