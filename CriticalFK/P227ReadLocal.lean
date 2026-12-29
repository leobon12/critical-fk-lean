import CriticalFK.P227FanLocal
import CriticalFK.S11DefsFamilies

/-! The anchored readout of a branch which ends outside the window is read on
any prefix which contains all its markers. -/
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical Pointwise
namespace CriticalFK.P227
open S11

/-- Two simple curves with a common prefix, in the clock of the prefix. -/
structure Shared (P Q : Curve) (r q : ℝ) : Prop where
  left : P.Simple
  right : Q.Simple
  hr : r ∈ unitInterval
  hq : q ∈ unitInterval
  eq : P.part 0 r = Q.part 0 q

namespace Shared
variable {P Q : Curve} {r q : ℝ}

theorem run (h : Shared P Q r q) {x : ℝ} (hx : x ∈ unitInterval) :
    P.run (r * x) = Q.run (q * x) := P222.prefix_run h.hr h.hq h.eq hx

theorem symm (h : Shared P Q r q) : Shared Q P q r := ⟨h.right, h.left, h.hq, h.hr, h.eq.symm⟩

theorem mul_mem {a x : ℝ} (ha : a ∈ unitInterval) (hx : x ∈ unitInterval) :
    a * x ∈ unitInterval := ⟨mul_nonneg ha.1 hx.1, (mul_le_of_le_one_left hx.1 ha.2).trans hx.2⟩

theorem pos_of_pos (h : Shared P Q r q) (hr : 0 < r) : 0 < q := by
  refine lt_of_le_of_ne h.hq.1 fun h0 => ?_
  have h1 := h.run (x := 0) ⟨le_rfl, zero_le_one⟩
  have h2 := h.run (x := 1) ⟨zero_le_one, le_rfl⟩
  rw [← h0, zero_mul, mul_zero] at h1
  rw [← h0, zero_mul, mul_one, ← h1] at h2
  exact hr.ne' (h.left h.hr ⟨le_rfl, zero_le_one⟩ h2)

theorem pos_iff (h : Shared P Q r q) : 0 < r ↔ 0 < q := ⟨h.pos_of_pos, h.symm.pos_of_pos⟩

theorem mem (h : Shared P Q r q) {z : Sph} (hz : z ∈ (P.part 0 r).trace) :
    ∃ x ∈ unitInterval, P.run (r * x) = z ∧ Q.run (q * x) = z := by
  obtain ⟨x, hx, rfl⟩ := hz
  have h1 : (P.part 0 r).run x = P.run (r * x) := N1_1.part_run P h.hr hx
  exact ⟨x, hx, h1.symm, by rw [h1]; exact (h.run hx).symm⟩

theorem time_left (h : Shared P Q r q) {x : ℝ} (hx : x ∈ unitInterval) :
    P.firstTime {P.run (r * x)} = r * x := P222.firstTime_run h.left (mul_mem h.hr hx)

theorem between (h : Shared P Q r q) {a b : Sph} (ha : a ∈ (P.part 0 r).trace)
    (hb : b ∈ (P.part 0 r).trace) : P.between a b = Q.between a b := by
  obtain ⟨x, hx, hxa, hxa'⟩ := h.mem ha
  obtain ⟨y, hy, hyb, hyb'⟩ := h.mem hb
  unfold Curve.between
  rw [← hxa, ← hyb, h.time_left hx, h.time_left hy, h.run hx, h.run hy,
    h.symm.time_left hx, h.symm.time_left hy, ← P222.prefix_part P h.hr hx hy,
    ← P222.prefix_part Q h.hq hx hy, h.eq]

theorem order (h : Shared P Q r q) {a b : Sph} (ha : a ∈ (P.part 0 r).trace)
    (hb : b ∈ (P.part 0 r).trace) :
    P.firstTime {a} ≤ P.firstTime {b} ↔ Q.firstTime {a} ≤ Q.firstTime {b} := by
  obtain ⟨x, hx, hxa, hxa'⟩ := h.mem ha
  obtain ⟨y, hy, hyb, hyb'⟩ := h.mem hb
  rw [← hxa, ← hyb, h.time_left hx, h.time_left hy, h.run hx, h.run hy,
    h.symm.time_left hx, h.symm.time_left hy]
  rcases h.hr.1.eq_or_lt with h0 | h0
  · have hq0 : q = 0 := by
      by_contra hn
      exact absurd (h.symm.pos_of_pos (lt_of_le_of_ne h.hq.1 (Ne.symm hn))) (by rw [← h0]; simp)
    rw [← h0, hq0]
  · rw [mul_le_mul_iff_right₀ h0, mul_le_mul_iff_right₀ (h.pos_of_pos h0)]

end Shared

/-- The first contact in a time interval of a prefix, in the clock of the prefix. -/
def contactClock (R : Set Sph) (c : Curve) (x y : ℝ) : ℝ :=
  sInf (insert y {w | w ∈ Ioc x y ∧ c.run w ∈ frontier R})

theorem contacts_scale {P : Curve} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (R : Set Sph)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    {u | u ∈ Ioc (r * x) (r * y) ∧ P.run u ∈ frontier R} =
      r • {w | w ∈ Ioc x y ∧ (P.part 0 r).run w ∈ frontier R} := by
  ext u
  rw [mem_smul_set]
  constructor
  · rintro ⟨hu, hc⟩
    have hw : u / r ∈ Ioc x y := ⟨(lt_div_iff₀ hr).2 (by linarith [hu.1]),
      (div_le_iff₀ hr).2 (by linarith [hu.2])⟩
    refine ⟨u / r, ⟨hw, ?_⟩, by rw [smul_eq_mul, mul_div_cancel₀ _ hr.ne']⟩
    rw [N1_1.part_run P ⟨hr.le, hr1⟩ ⟨hx.1.trans hw.1.le, hw.2.trans hy.2⟩,
      mul_div_cancel₀ _ hr.ne']
    exact hc
  · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
    rw [smul_eq_mul]
    refine ⟨⟨mul_lt_mul_of_pos_left hw.1 hr, mul_le_mul_of_nonneg_left hw.2 hr.le⟩, ?_⟩
    rwa [N1_1.part_run P ⟨hr.le, hr1⟩ ⟨hx.1.trans hw.1.le, hw.2.trans hy.2⟩] at hc

theorem contactClock_mem {R : Set Sph} {c : Curve} {x y : ℝ} (hx : x ∈ unitInterval)
    (hy : y ∈ unitInterval) (h : ∃ w ∈ Ioc x y, c.run w ∈ frontier R) :
    contactClock R c x y ∈ unitInterval ∧ c.run (contactClock R c x y) ∈ frontier R := by
  obtain ⟨w, hw, hwc⟩ := h
  set S := {w | w ∈ Ioc x y ∧ c.run w ∈ frontier R} with hS
  have hne : S.Nonempty := ⟨w, hw, hwc⟩
  have hbS : BddBelow S := ⟨x, fun u hu => hu.1.1.le⟩
  have he : contactClock R c x y = sInf S := by
    unfold contactClock
    rw [csInf_insert hbS hne]
    exact inf_eq_right.2 ((csInf_le hbS ⟨hw, hwc⟩).trans hw.2)
  rw [he]
  have hcl : IsClosed {u | c.run u ∈ frontier R} :=
    isClosed_frontier.preimage (P222.continuous_run c)
  refine ⟨⟨hx.1.trans (le_csInf hne fun u hu => hu.1.1.le),
    (csInf_le hbS ⟨hw, hwc⟩).trans (hw.2.trans hy.2)⟩, ?_⟩
  exact hcl.closure_subset_iff.2 (fun u hu => hu.2) (csInf_mem_closure hne hbS)

/-- The direction tag of a portion of a prefix. -/
theorem direction_scale {P : Curve} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (R : Set Sph)
    (f : SphereMap) {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    firstDirectionIn R f P (r * x) (r * y) =
      if ∃ w ∈ Ioc x y, (P.part 0 r).run w ∈ frontier R then
        some (decide (0 < (value (InverseOn f (closure half)
          ((P.part 0 r).run (contactClock R (P.part 0 r) x y)))).re))
      else none := by
  have hs := contacts_scale (P := P) hr hr1 R hx hy
  have hiff : (∃ u ∈ Ioc (r * x) (r * y), P.run u ∈ frontier R) ↔
      ∃ w ∈ Ioc x y, (P.part 0 r).run w ∈ frontier R := by
    constructor
    · rintro ⟨u, hu, hc⟩
      have : u ∈ r • {w | w ∈ Ioc x y ∧ (P.part 0 r).run w ∈ frontier R} := hs ▸ ⟨hu, hc⟩
      obtain ⟨w, hw, _⟩ := this
      exact ⟨w, hw.1, hw.2⟩
    · rintro ⟨w, hw, hc⟩
      have : r • w ∈ {u | u ∈ Ioc (r * x) (r * y) ∧ P.run u ∈ frontier R} :=
        hs ▸ smul_mem_smul_set ⟨hw, hc⟩
      exact ⟨_, this.1, this.2⟩
  unfold firstDirectionIn
  by_cases h : ∃ w ∈ Ioc x y, (P.part 0 r).run w ∈ frontier R
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    have he : sInf (insert (r * y) {u | u ∈ Ioc (r * x) (r * y) ∧ P.run u ∈ frontier R}) =
        r * contactClock R (P.part 0 r) x y := by
      have hi : insert (r * y) (r • {w | w ∈ Ioc x y ∧ (P.part 0 r).run w ∈ frontier R}) =
          r • insert y {w | w ∈ Ioc x y ∧ (P.part 0 r).run w ∈ frontier R} := by
        rw [smul_set_insert, smul_eq_mul]
      rw [hs, hi, Real.sInf_smul_of_nonneg hr.le]
      rfl
    rw [he, N1_1.part_run P ⟨hr.le, hr1⟩ (contactClock_mem hx hy h).1]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]

/-- The chart signs of the contacts on a set of boundary points agree. -/
def SameSigns (R : Set Sph) (f g : SphereMap) (T : Set Sph) : Prop :=
  ∀ z ∈ T, z ∈ frontier R → (0 < (value (InverseOn f (closure half) z)).re ↔
    0 < (value (InverseOn g (closure half) z)).re)

theorem Shared.direction {P Q : Curve} {r q : ℝ} (h : Shared P Q r q) {R : Set Sph}
    {f g : SphereMap} (hs : SameSigns R f g (P.part 0 r).trace) {a b : Sph}
    (ha : a ∈ (P.part 0 r).trace) (hb : b ∈ (P.part 0 r).trace) :
    firstDirectionIn R f P (P.firstTime {a}) (P.firstTime {b}) =
      firstDirectionIn R g Q (Q.firstTime {a}) (Q.firstTime {b}) := by
  obtain ⟨x, hx, hxa, hxa'⟩ := h.mem ha
  obtain ⟨y, hy, hyb, hyb'⟩ := h.mem hb
  rw [← hxa, ← hyb, h.time_left hx, h.time_left hy, h.run hx, h.run hy,
    h.symm.time_left hx, h.symm.time_left hy]
  rcases h.hr.1.eq_or_lt with h0 | h0
  · have hq0 : q = 0 := by
      by_contra hn
      exact absurd (h.symm.pos_of_pos (lt_of_le_of_ne h.hq.1 (Ne.symm hn))) (by rw [← h0]; simp)
    rw [← h0, hq0]; simp [firstDirectionIn]
  · rw [direction_scale h0 h.hr.2 R f hx hy, direction_scale (h.pos_of_pos h0) h.hq.2 R g hx hy,
      ← h.eq]
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := contactClock_mem hx hy hc
      rw [decide_eq_decide.2 (hs _ (mem_image_of_mem _ h1) h2)]
    · rfl

theorem filter_map_congr {α β : Type*} (l : List α) (f g : α → β) (p : β → Bool)
    (h : ∀ a ∈ l, f a = g a ∨ (p (f a) = false ∧ p (g a) = false)) :
    (l.map f).filter p = (l.map g).filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hi := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rcases h a List.mem_cons_self with ha | ⟨h1, h2⟩
    · simp only [List.map_cons, ha, List.filter_cons, hi]
    · simp only [List.map_cons, List.filter_cons, h1, h2, hi, Bool.false_eq_true, ite_false]

/-- A portion with an end outside the window is not read. -/
theorem between_outside {P : Curve} {V : Window} {a b : Sph} (ha : a ∈ P.trace) (hb : b ∈ P.trace)
    (hP : P.Simple) (h : a ∉ onSphere V ∨ b ∉ onSphere V) :
    ¬ (P.between a b).trace ⊆ onSphere V := by
  intro hs
  obtain ⟨s, hs1, rfl⟩ := ha
  obtain ⟨t, ht1, rfl⟩ := hb
  have h1 : (P.between (P.run s) (P.run t)).start = P.run s := by
    unfold Curve.between
    rw [N31_6.start_part, P222.firstTime_run hP hs1]
  have h2 : (P.between (P.run s) (P.run t)).finish = P.run t := by
    unfold Curve.between
    rw [N31_6.finish_part, P222.firstTime_run hP ht1]
  rcases h with h | h
  · exact h (h1 ▸ hs (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
  · exact h (h2 ▸ hs (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩))

/-- **The readout is a function of the common prefix.** -/
theorem Shared.readout {P Q : Curve} {r q : ℝ} (h : Shared P Q r q) (K : Set Sph) (V : Window)
    {R : Set Sph} {f g : SphereMap} (hs : SameSigns R f g (P.part 0 r).trace)
    (A : List DirectedPortion)
    (hP : ∀ a ∈ A, markerPoint a ∈ P.trace → markerPoint a ∈ (P.part 0 r).trace)
    (hQ : ∀ a ∈ A, markerPoint a ∈ Q.trace → markerPoint a ∈ (P.part 0 r).trace)
    (hPf : P.finish ∉ (P.part 0 r).trace) (hQf : Q.finish ∉ (P.part 0 r).trace)
    (hPV : P.finish ∉ onSphere V) (hQV : Q.finish ∉ onSphere V) :
    anchoredReadout K V R f A P = anchoredReadout K V R g A Q := by
  have hsubP : (P.part 0 r).trace ⊆ P.trace :=
    prefix_trace_subset ⟨r, h.hr, rfl⟩
  have hsubQ : (P.part 0 r).trace ⊆ Q.trace := by
    rw [h.eq]; exact prefix_trace_subset ⟨q, h.hq, rfl⟩
  have hstart : P.start = Q.start := by
    have := h.run (x := 0) ⟨le_rfl, zero_le_one⟩
    simpa [Curve.start] using this
  have hst : P.start ∈ (P.part 0 r).trace :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, N31_6.start_part P 0 r⟩
  let B : List (Endpoint Sph × Sph) := [(Endpoint.source P.start, P.start)] ++
    (A.filter fun a => markerPoint a ∈ P.trace).map fun a => (Endpoint.marker a, markerPoint a)
  have hBQ : [(Endpoint.source Q.start, Q.start)] ++
      ((A.filter fun a => markerPoint a ∈ Q.trace).map
        fun a => ((Endpoint.marker a : Endpoint Sph), markerPoint a)) = B := by
    rw [← hstart]
    congr 2
    apply List.filter_congr
    intro a ha
    rw [decide_eq_decide]
    exact ⟨fun hh => hsubP (hQ a ha hh), fun hh => hsubQ (hP a ha hh)⟩
  have hB : ∀ e ∈ B, e.2 ∈ (P.part 0 r).trace := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · rw [List.mem_singleton.1 he]; exact hst
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      exact hP a h1 (of_decide_eq_true h2)
  let TP : Endpoint Sph × Sph := (Endpoint.target P.finish, P.finish)
  let TQ : Endpoint Sph × Sph := (Endpoint.target Q.finish, Q.finish)
  let φ : Endpoint Sph × Sph → Endpoint Sph × Sph := fun e => if e = TP then TQ else e
  have hφT : φ TP = TQ := ite_eq_left rfl
  have hφB : ∀ e ∈ B, φ e = e := fun e he => ite_eq_right fun h0 => by
    have := hB e he
    rw [h0] at this
    exact hPf this
  have hmap : (B ++ [TP]).map φ = B ++ [TQ] := by
    rw [List.map_append, List.map_cons, List.map_nil, hφT]
    congr 1
    exact (List.map_congr_left hφB).trans (List.map_id _)
  have htop : ∀ {C : Curve}, C.Simple → C.firstTime {C.finish} = 1 := fun hC =>
    P222.firstTime_run hC ⟨zero_le_one, le_rfl⟩
  have hlow : ∀ {C : Curve} {z : Sph}, C.Simple → z ∈ C.trace → z ≠ C.finish →
      C.firstTime {z} < 1 := by
    rintro C z hC ⟨t, ht, rfl⟩ hz
    rw [P222.firstTime_run hC ht]
    exact lt_of_le_of_ne ht.2 fun h1 => hz (by rw [h1]; rfl)
  have hle1 : ∀ (C : Curve) (z : Sph), C.firstTime {z} ≤ 1 := fun C z => N6_1C.firstTime_le_one C _
  have hends : orderedEnds A Q = (orderedEnds A P).map φ := by
    unfold orderedEnds
    rw [hBQ, List.map_mergeSort (s := fun a b : Endpoint Sph × Sph =>
      decide (Q.firstTime {a.2} ≤ Q.firstTime {b.2}))]
    · exact congrArg (fun l => List.mergeSort l _) hmap.symm
    · intro a ha b hb
      rw [decide_eq_decide]
      rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
      · rw [hφB a ha, hφB b hb]; exact h.order (hB a ha) (hB b hb)
      · rw [List.mem_singleton.1 hb, hφB a ha, hφT]
        exact iff_of_true (by rw [htop h.left]; exact hle1 _ _)
          (by rw [htop h.right]; exact hle1 _ _)
      · rw [List.mem_singleton.1 ha, hφB b hb, hφT]
        refine iff_of_false ?_ ?_
        · rw [htop h.left, not_le]
          exact hlow h.left (hsubP (hB b hb)) fun h0 => hPf (h0 ▸ hB b hb)
        · rw [htop h.right, not_le]
          exact hlow h.right (hsubQ (hB b hb)) fun h0 => hQf (h0 ▸ hB b hb)
      · rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
        exact iff_of_true le_rfl le_rfl
  have hmem : ∀ e ∈ orderedEnds A P, e ∈ B ∨ e = TP := by
    intro e he
    have := List.mem_mergeSort.1 he
    rcases List.mem_append.1 this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (List.mem_singleton.1 h1)
  unfold anchoredReadout
  simp only [hends]
  rw [← List.map_tail, List.zip_map, List.map_map]
  apply filter_map_congr
  rintro ⟨a, b⟩ hab
  have haE : a ∈ orderedEnds A P := (List.of_mem_zip hab).1
  have hbE : b ∈ orderedEnds A P := List.mem_of_mem_tail (List.of_mem_zip hab).2
  have hPT : P.finish ∈ P.trace := finish_mem P
  have hQT : Q.finish ∈ Q.trace := finish_mem Q
  have hinP : ∀ e ∈ orderedEnds A P, e.2 ∈ P.trace := by
    intro e he
    rcases hmem e he with h1 | rfl
    · exact hsubP (hB e h1)
    · exact hPT
  have hinQ : ∀ e ∈ orderedEnds A P, (φ e).2 ∈ Q.trace := by
    intro e he
    rcases hmem e he with h1 | rfl
    · rw [hφB e h1]; exact hsubQ (hB e h1)
    · rw [hφT]; exact hQT
  by_cases hboth : a ∈ B ∧ b ∈ B
  · left
    simp only [Function.comp_apply, Prod.map_apply, hφB a hboth.1, hφB b hboth.2,
      DirectedRecord.mk.injEq, true_and]
    exact ⟨h.between (hB a hboth.1) (hB b hboth.2),
      h.direction hs (hB a hboth.1) (hB b hboth.2)⟩
  · right
    have hT : a = TP ∨ b = TP := by
      rcases hmem a haE with h1 | h1
      · rcases hmem b hbE with h2 | h2
        · exact absurd ⟨h1, h2⟩ hboth
        · exact Or.inr h2
      · exact Or.inl h1
    have h1 : a.2 ∉ onSphere V ∨ b.2 ∉ onSphere V := by
      rcases hT with rfl | rfl
      · exact Or.inl hPV
      · exact Or.inr hPV
    have h2 : (φ a).2 ∉ onSphere V ∨ (φ b).2 ∉ onSphere V := by
      rcases hT with h0 | h0
      · left; rw [h0, hφT]; exact hQV
      · right; rw [h0, hφT]; exact hQV
    exact ⟨decide_eq_false fun hh => between_outside (hinP a haE) (hinP b hbE) h.left h1 hh.2,
      decide_eq_false fun hh => between_outside (hinQ a haE) (hinQ b hbE) h.right h2 hh.2⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.Shared.readout
