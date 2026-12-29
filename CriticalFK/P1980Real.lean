import CriticalFK.P1980Tree
import CriticalFK.P955Geometry

/-! P1980: every legal caller, with all callers below it, occurs for all tapes in a box. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1980
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595 P1893
open P1302 (callers)

/-- There is a filling such that each copy of it in a map carries the callers below a, for all tapes in a box. -/
def Real (c : FiniteChartCode) (B : Blueprint) (W : Views) (a : S12.Address) (F : Filling) : Prop :=
  F.1 = (W.view a).length ∧ ∀ (k : ℕ) (y : ST1.Sample (ST4.size k)) (R : EmbeddedDisk (ST1.representative y.1)), R.filling = F →
    Function.Injective R.dart → Located R → Boxable (own (range R.dart) \ hk R.key) fun u =>
      ∀ d : FanCaller (ST1.representative y.1), d.disk = R → Ready (k:=k) B W u d a → Tree c B W (k:=k) (y,u) a d

variable {c : FiniteChartCode} {B : Blueprint} {W : Views}

/-- The same with the source and the list of a birth. -/
theorem Real.full (H : Legal c B W) {a : S12.Address} (ha : a ∈ callers c) {F : Filling} (h : Real c B W a F) {k : ℕ} {y : ST1.Sample (ST4.size k)}
    {R : EmbeddedDisk (ST1.representative y.1)} (hF : R.filling = F) (hi : Function.Injective R.dart) (hl : Located R) :
    Boxable (own (range R.dart)) fun u => (W.birth a = a → ∀ pos, Ready (k:=k) B W u (freshCaller (k:=k) (y,u) R pos) a) ∧
      ∀ d : FanCaller (ST1.representative y.1), d.disk = R → Ready (k:=k) B W u d a → Tree c B W (k:=k) (y,u) a d := by
  have h2 := h.2 k y R hF hi hl
  by_cases hb : W.birth a = a
  · obtain ⟨g1, g2, -⟩ := H.own a ha
    have hp : R.filling.1 = (W.view a).length := by rw [hF]; exact h.1
    have h1 := birth_box (k:=k) R hi hb (by rw [hp]; exact birth_view H ha hb) (by rw [hp]; exact (g2 hb).1)
      (fun v hv => by rw [hp]; exact (g2 hb).2 v hv)
    refine (h1.and h2 disjoint_sdiff_right).mono (union_subset ?_ sdiff_subset) fun u hu => ⟨fun _ => hu.1, hu.2⟩
    exact fun q hq => .inr ⟨R, by omega, subset_rfl, hq⟩
  · exact h2.mono sdiff_subset fun u hu => ⟨fun hh => absurd hh hb, hu⟩

theorem frame_lengths (l l' : List ℕ) (h : l.length = l'.length) (s t : ℕ) : (frameAt l s t).lengths = (frameAt l' s t).lengths := by
  simp [frameAt, SlotFrame.lengths, h]

/-- A caller without steps. -/
theorem real_nil (H : Legal c B W) {a : S12.Address} (ha : a ∈ callers c) (h0 : (B.sheet a).steps = []) : Real c B W a (B.sheet a).rest := by
  have hr := H.rest a ha
  rw [ite_eq_left h0] at hr
  refine ⟨hr, fun k y R hF hi hl => .triv fun u d hd hrd => ?_⟩
  have hno : ∀ b, ¬ Kid c b a := fun b hb => by
    obtain ⟨e, he, -⟩ := kid_data H hb
    simp [h0] at he
  suffices nd : Node c B W (k:=k) (y,u) a d from
    .mk (k:=k) (x := (y,u)) a d (fun _ => ⟨.bridge .left 0, .bridge .left 0 0, R, ⟨R, ⟨0, 0, [], []⟩⟩⟩) nd
      (fun b hb => (hno b hb).elim) fun b hb => (hno b hb).elim
  refine ⟨?_, hrd.fresh, slots_ready (y := y) (u := u) hrd, fun ht => ?_⟩
  · simp only [P1302.codeOf, h0, List.length_nil, List.take_zero, List.zipIdx_nil, List.map_nil, List.getLast?_nil, Option.map_none,
      Option.getD_none, true_and, Bool.false_eq_true, ite_false, hrd.source, hd, hF, hr]
  · obtain ⟨h1, h2⟩ := H.aim a ha ht
    obtain ⟨t, g1, g2, -⟩ := hrd.target h1 h2
    rw [g1, Option.getD_some, g2]

/-- **A caller with steps**, its children first. -/
theorem real_cons (H : Legal c B W) {a : S12.Address} (ha : a ∈ callers c) (h0 : (B.sheet a).steps ≠ [])
    (ih : ∀ b, Kid c b a → ∃ F, Real c B W b F) : ∃ F, Real c B W a F := by
  obtain ⟨hT, haim⟩ := H.aim a ha (.inl h0)
  have ih' : ∀ b, ∃ F, Kid c b a → Real c B W b F := fun b => by
    by_cases hb : Kid c b a
    · obtain ⟨F, hF⟩ := ih b hb; exact ⟨F, fun _ => hF⟩
    · exact ⟨(B.sheet a).rest, fun h => absurd h hb⟩
  choose Fb hFb using ih'
  set st := (B.sheet a).steps with hst
  set w := st.map Prod.fst with hw
  have hwl : w.length = st.length := by simp [hw]
  have hTl : W.target a < (W.view a).length := by
    obtain ⟨i, v, -, h2, -⟩ := haim; exact (List.getElem?_eq_some_iff.1 h2).1
  have hsl : (B.sheet a).source < (W.view a).length := by
    by_cases hb : W.birth a = a
    · exact ((H.own a ha).2.1 hb).1
    · rw [((H.own a ha).2.2 hb).1]; omega
  let fill : ℕ → Step × Filling → Filling := fun t e => if h : ∃ b, Kid c b a ∧ B.born b = t then Fb h.choose else e.2
  have fill_kid : ∀ b, Kid c b a → ∀ e, fill (B.born b) e = Fb b := by
    intro b hb e
    have h : ∃ b', Kid c b' a ∧ B.born b' = B.born b := ⟨b, hb, rfl⟩
    have h1 := h.choose_spec
    have : h.choose = b := H.apart _ h1.1.1 _ hb.1 h1.1.2.1 h1.1.2.2.1 hb.2.1 hb.2.2.1 (h1.1.2.2.2.trans hb.2.2.2.symm) h1.2
    simp only [fill, dite_eq_left h, this]
  let fs := st.zipIdx.map fun q => fill q.2 q.1
  have fs_get : ∀ (t : ℕ) (e : Step × Filling), st[t]? = some e → fs[t]? = some (fill t e) := fun t e he => by
    simp only [fs, List.getElem?_map, List.getElem?_zipIdx, he, Option.map_some, zero_add]
  have w_get : ∀ (t : ℕ) (x : Step), w[t]? = some x → ∃ e, st[t]? = some e ∧ e.1 = x := fun t x hx => by
    rw [hw, List.getElem?_map] at hx; exact Option.map_eq_some_iff.1 hx
  have hper : ∀ (t : ℕ) (e : Step × Filling), st[t]? = some e → (fill t e).1 = e.1.child := by
    intro t e he
    by_cases h : ∃ b, Kid c b a ∧ B.born b = t
    · obtain ⟨b, hb, rfl⟩ := h
      obtain ⟨e', he', h2, -⟩ := kid_data H hb
      obtain rfl := Option.some.inj (he.symm.trans he')
      rw [fill_kid b hb, (hFb b hb).1, h2]
    · have h1 := (H.walk a ha t e he).2.2
      rw [ite_eq_right fun hh => h (mem_enter.1 hh)] at h1
      simp only [fill, dite_eq_right h]; exact h1
  have hstep : ∀ (t : ℕ) (x : Step), w[t]? = some x → W.frame a (t+1) = survivor (W.frame a t) x := by
    intro t x hx
    obtain ⟨e, he, rfl⟩ := w_get t x hx
    exact (H.walk a ha t e he).2.1
  obtain ⟨E, hE, hrun⟩ := frun_build w fs (fun t => (W.frame a t).lengths) (B.sheet a).rest (by simp [fs, hwl]) (by
      intro t x hx
      obtain ⟨e, he, rfl⟩ := w_get t x hx
      obtain ⟨g1, g2, -⟩ := H.walk a ha t e he
      rw [g2]; exact survivor_lengths g1) (by
      intro t x D hx hD
      obtain ⟨e, he, rfl⟩ := w_get t x hx
      rw [fs_get t e he] at hD
      rw [← Option.some.inj hD]; exact hper t e he) (by
      have := H.rest a ha
      rw [ite_eq_right h0] at this
      rw [this, hwl]; rfl)
  rw [H.start a ha] at hE hrun
  rw [frame_perimeter _ hsl hTl hT.symm] at hE
  obtain ⟨F, r, hr⟩ := P480.rer_source (B.sheet a).source E
  refine ⟨F, hr.1.symm.trans hE, fun k y R hF hi hl => ?_⟩
  subst hF
  have hRl : R.boundary.length = (W.view a).length := by rw [boundary_length, ← hr.1, hE]
  set z : PeelState (ST1.representative y.1) := ⟨R, frameAt R.boundary (B.sheet a).source (W.target a)⟩ with hz
  have zv : z.Valid := first_valid hi (by omega) (by omega) hT.symm
  have zr : Rooted z E r := first_rooted (by omega) hr
  rw [← frame_lengths R.boundary _ hRl] at hrun
  obtain ⟨tr, t1, t2, t3⟩ := trace_box w z E r _ zv hl zr hrun
  obtain ⟨t4, t5⟩ := List.append_inj' t2 rfl
  have t5 : restOf tr E = (B.sheet a).rest := List.singleton_inj.1 t5
  have hN : w.length ≤ 6 * (k+1) + 1 := (frun_short hrun).trans (darts_fuel hi r)
  have trl : tr.length = st.length := by rw [← hwl, ← t1, List.length_map]
  have trne : tr ≠ [] := by rintro rfl; exact h0 (List.eq_nil_of_length_eq_zero trl.symm)
  have tr_get : ∀ (t : ℕ) (e : Step × Filling), st[t]? = some e → ∃ p, tr[t]? = some p ∧ p.step = e.1 ∧ p.child.filling = fill t e := by
    intro t e he
    have hlt : t < tr.length := by rw [trl]; exact (List.getElem?_eq_some_iff.1 he).1
    refine ⟨tr[t], List.getElem?_eq_getElem hlt, ?_, ?_⟩
    · have := congrArg (·[t]?) t1
      simp only [hw, List.getElem?_map, he, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at this
      exact this
    · have := congrArg (·[t]?) t4
      simp only [fs_get t e he, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at this
      exact this
  obtain ⟨u₀, hu₀⟩ := t3.exists
  have hu₀ := hu₀ _ hN
  have hmem : ∀ p ∈ tr, p ∈ peelTrace (k:=k) (y,u₀) (6*(k+1)+1) z := fun p hp => by
    rw [← hu₀] at hp; exact List.mem_of_mem_take hp
  have hP : ∀ b, ∃ p, Kid c b a → tr[B.born b]? = some p ∧ p.child.filling = Fb b := by
    intro b
    by_cases hb : Kid c b a
    · obtain ⟨e, he, -⟩ := kid_data H hb
      obtain ⟨p, h1, -, h2⟩ := tr_get _ e he
      exact ⟨p, fun _ => ⟨h1, h2.trans (fill_kid b hb e)⟩⟩
    · exact ⟨tr.head trne, fun h => absurd h hb⟩
  choose P hP using hP
  have hPm : ∀ b, Kid c b a → P b ∈ tr := fun b hb => List.mem_of_getElem? (hP b hb).1
  have hPl : ∀ b, Kid c b a → Located (P b).child ∧ range (P b).child.dart ⊆ range R.dart := by
    intro b hb
    obtain ⟨h1, h2⟩ := P955.trace_located (k:=k) (x := (y,u₀)) _ (z := z) hl _ (hmem _ (hPm b hb))
    refine ⟨h1, ?_⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := h2 v
    exact ⟨v', hv'.symm⟩
  have hPi : ∀ b, Kid c b a → Function.Injective (P b).child.dart := fun b hb => by
    obtain ⟨z', hz'⟩ := P505.peelTrace_certificate (k:=k) (y,u₀) _ _ (hmem _ (hPm b hb))
    exact (P505.isPeelEvent_injective hz').1
  let K : Finset S12.Address := (callers c).toFinset.filter fun b => Kid c b a
  have hK : ∀ {b}, b ∈ K ↔ Kid c b a := fun {b} => by
    simp only [K, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]; exact fun h => h.1
  have hdis : ∀ b ∈ K, ∀ b' ∈ K, b ≠ b' → Disjoint (own (range (P b).child.dart)) (own (range (P b').child.dart)) := by
    intro b hb b' hb' hne
    have hb := hK.1 hb
    have hb' := hK.1 hb'
    refine own_disj (located_wholeSet (hPl b hb).1) ?_
    have hbn : B.born b ≠ B.born b' := fun hh =>
      hne (H.apart b hb.1 b' hb'.1 hb.2.1 hb.2.2.1 hb'.2.1 hb'.2.2.1 (hb.2.2.2.trans hb'.2.2.2.symm) hh)
    have hpw : tr.Pairwise (fun a b => ∀ d e, a.child.dart d ≠ b.child.dart e) := by
      rw [← hu₀]; exact (P804.trace_disjoint (k:=k) (x := (y,u₀)) _ _).sublist (List.take_sublist _ _)
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨v', hv'⟩
    exact P804.pairwise_darts hpw (hP b hb).1 (hP b' hb').1 hbn v v' hv'.symm
  have hbox := Boxable.all K (fun b => own (range (P b).child.dart)) _ hdis fun b hb =>
    (hFb b (hK.1 hb)).full H (hK.1 hb).1 (k:=k) (hP b (hK.1 hb)).2 (hPi b (hK.1 hb)) (hPl b (hK.1 hb)).1
  refine (t3.and hbox ?_).mono (union_subset ?_ (iUnion₂_subset fun b hb => ?_)) ?_
  · rw [Set.disjoint_left]
    rintro q ⟨q1, q2⟩ q3
    obtain ⟨b, hb, q3⟩ := mem_iUnion₂.1 q3
    rcases q3 with q3 | ⟨D, -, -, q3⟩
    · exact q2 ⟨_, hPm b (hK.1 hb), q3⟩
    · exact Set.disjoint_left.1 lk_hk q1 q3
  · exact fun q hq => ⟨.inl hq.1, Set.disjoint_left.1 lk_hk hq.1⟩
  · have hb := hK.1 hb
    refine fun q hq => ⟨own_mono (hPl b hb).2 hq, Set.disjoint_left.1 (own_hk (R := R) (t := z.frame.active) (valid_active (x := (y,u₀)) zv) ?_) hq⟩
    rintro _ ⟨v, rfl⟩
    exact (P804.trace_misses_active _ (hmem _ (hPm b hb))).2 v
  rintro u ⟨hu1, hu2⟩ d hd hrd
  subst hd
  obtain ⟨t, g1, g2, -⟩ := hrd.target hT haim
  have htrace : callerTrace (k:=k) (y,u) d = peelTrace (k:=k) (y,u) (6*(k+1)+1) z := by
    simp only [callerTrace, g1, routeTrace, g2, hrd.source, hz]
  have htake : (callerTrace (k:=k) (y,u) d).take w.length = tr := by rw [htrace]; exact hu1 _ hN
  have hev : ∀ b, Kid c b a → (callerTrace (k:=k) (y,u) d)[B.born b]? = some (P b) := fun b hb => by
    have h1 := (hP b hb).1
    rw [← htake, List.getElem?_take] at h1
    exact (Option.ite_none_right_eq_some.1 h1).2
  have nd : Node c B W (k:=k) (y,u) a d := by
    refine ⟨?_, hrd.fresh, slots_ready (y := y) (u := u) hrd, fun _ => by rw [g1, Option.getD_some, g2]⟩
    simp only [P1302.codeOf, ← hst, ← hwl, htake, true_and, Bool.false_eq_true, ite_false, hrd.source]
    congr 1
    · rw [← boundary_length, hRl]
    · refine List.ext_getElem? fun t => ?_
      simp only [List.getElem?_map, List.getElem?_zipIdx]
      cases he : st[t]? with
      | none =>
        have : tr[t]? = none := by rw [List.getElem?_eq_none_iff] at he ⊢; omega
        simp [this]
      | some e =>
        obtain ⟨p, q1, q2, q3⟩ := tr_get t e he
        have q4 := (H.walk a ha t e he).2.2
        rw [q1]
        simp only [Option.map_some, zero_add, Option.some.injEq]
        by_cases hh : t ∈ enteredOf c B a
        · rw [ite_eq_left hh] at q4 ⊢
          rw [q2, ← q4]
        · rw [ite_eq_right hh, q2, q3]
          have : ¬ ∃ b, Kid c b a ∧ B.born b = t := fun h => hh (mem_enter.2 h)
          simp only [fill, dite_eq_right this]
    · rw [← t5, restOf, List.getLast?_eq_getLast_of_ne_nil trne]; rfl
  refine .mk (k:=k) (x := (y,u)) a d P nd hev fun b hb => ?_
  · obtain ⟨e, he, h1, -⟩ := kid_data H hb
    obtain ⟨p, q1, q2, -⟩ := tr_get _ e he
    obtain rfl := Option.some.inj (q1.symm.trans (hP b hb).1)
    obtain ⟨k1, k2⟩ := hu2 b (hK.2 hb)
    refine k2 _ (P843.detached_disk (k:=k) (y,u) d _) (kid_ready H hrd hb (List.mem_of_getElem? (hev b hb)) he q2 (by rw [(hP b hb).2]; exact (hFb b hb).1) ?_ k1)
    refine trace_map (x := (y,u)) (e := d.eligible) (f := lab d) (fun t ht => by simp [lab, ht]) (6*(k+1)+1) z (W.frame a) w
      (P799.oldBoundary_of_subset hi hrd.valid.2.1) ?_ hstep (by rw [hu1 _ hN]; exact t1) _ _ (by rw [hu1 _ hN]; exact q1)
    rw [H.start a ha, ← hrd.view]
    exact frameAt_map (lab d) _ _ _ (by omega)

/-- **Every legal caller is real.** -/
theorem real_all (H : Legal c B W) : ∀ a ∈ callers c, ∃ F, Real c B W a F := by
  have main : ∀ m : ℕ, ∀ a ∈ callers c, (callers c).toFinset.sup List.length < a.length + m → ∃ F, Real c B W a F := by
    intro m
    induction m with
    | zero =>
      intro a ha hm
      exact absurd (Finset.le_sup (f := List.length) (List.mem_toFinset.2 ha)) (by omega)
    | succ m ih =>
      intro a ha hm
      by_cases h0 : (B.sheet a).steps = []
      · exact ⟨_, real_nil H ha h0⟩
      · refine real_cons H ha h0 fun b hb => ih b hb.1 ?_
        obtain ⟨-, h1, -, h2⟩ := hb
        have := List.length_pos_of_ne_nil h1
        have := congrArg List.length h2
        rw [List.length_dropLast] at this
        omega
  exact fun a ha => main ((callers c).toFinset.sup List.length + 1) a ha (by omega)

end CriticalFK.P1980
