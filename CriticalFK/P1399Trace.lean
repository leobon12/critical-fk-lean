import CriticalFK.P1399Cond
import CriticalFK.P1399Ring
import CriticalFK.P577Plan

/-! P1399: the main contents of a record read from the cells of the segment. Positions of the
blocks, of the ring and of the label in it are functions of the raw moves alone. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 F14 S08

abbrev Contents := P577.MainContents

theorem path_step (T : SegmentTrace) {u : ℕ} {x : Cell} (h : T.steps[u]? = some x) (a : Fin 2) :
    T.path ((u + 1 : ℕ) : ℤ) a = T.path (u : ℤ) a +
      if (rawOf x).1 = (if a = 0 then .left else .right) then (rawOf x).2 else 0 := by
  simp only [SegmentTrace.path, Int.toNat_natCast, List.take_add_one, h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero, rawOf]
  congr

theorem path_raw {T T' : SegmentTrace} (h : raws T.steps = raws T'.steps) : T.path = T'.path := by
  funext t a
  have he : ∀ S : SegmentTrace, S.path t a = (((raws S.steps).take t.toNat).map fun x =>
      if x.1 = (if a = 0 then .left else .right) then x.2 else 0).sum := fun S => by
    rw [raws, ← List.map_take, List.map_map]; rfl
  rw [he, he, h]

theorem reads_raw {T T' : SegmentTrace} (hp : T.perimeter = T'.perimeter)
    (h : raws T.steps = raws T'.steps) :
    T.height = T'.height ∧ T.floor = T'.floor ∧ T.label = T'.label ∧ T.aperture = T'.aperture := by
  have h1 := path_raw h
  have h2 : T.height = T'.height := by funext u; simp only [SegmentTrace.height, h1]
  have h3 : T.floor = T'.floor := by funext u; simp only [SegmentTrace.floor, h1, hp]
  have hl : T.steps.length = T'.steps.length := by simpa [raws] using congrArg List.length h
  have hi : T.Inside = T'.Inside := by funext H u; simp only [SegmentTrace.Inside, h2, h3]
  refine ⟨h2, h3, by funext u a; simp only [SegmentTrace.label, h2, h3], ?_⟩
  funext H past u
  unfold SegmentTrace.aperture
  rw [hi, hl]

section level
variable (e : PassageCase) (r P : ℝ)

def cells (p : ℕ) (l : List Cell) : SegmentTrace := ⟨p, l, pointFilling⟩

def labelOf (T : SegmentTrace) (t : ℕ) : ℤ := T.label t e.half.coordinate

def apOf (T : SegmentTrace) (t : ℕ) : Aperture :=
  let cut := outerCut e r e.half.forward
  if e.kind = .none then ⟨.none, 0⟩ else
    T.aperture (labelOf e T t) (!e.half.forward) (if e.half.forward then t + cut else t - cut)

def contents (T : SegmentTrace) (t : ℕ) : Contents :=
  P577.mainContents (passageRecord e r P ⟨T, t, apOf e r T t, none⟩)

theorem contents_actual {d : ℕ} (a : Fin d) (x : HelperSample × (Fin d → ℤ)) :
    P577.mainContents (passageRecord e r P (actualView e r a x)) =
      contents e r P (cells x.1.trace.perimeter x.1.trace.steps) (x.2 a).toNat := rfl

abbrev nB : ℕ := outerCut e r false - innerCut e r
abbrev nA : ℕ := outerCut e r true - innerCut e r
abbrev nS : ℕ := seamFar e P - seamNear e P + 1

/-- Omitted-data conditions which read the main segment only. -/
def Good (T : SegmentTrace) (t : ℕ) : Prop :=
  0 < r ∧ 0 < P ∧ outerCut e r false ≤ t ∧ t + outerCut e r true ≤ T.steps.length ∧
  (e.kind = .positive → (apOf e r T t).kind = .positive ∧
    (∀ v, v = (apOf e r T t).step ∨ v = (apOf e r T t).step + 1 → (e.regime.exterior : ℝ) * P <
      ((min |labelOf e T t - T.height v| |labelOf e T t - T.floor v| : ℤ) : ℝ)) ∧
    ∃ x y, (contents e r P T t).2.2.2.1 = some (x, y) ∧ x.runs.length = nS e P)

theorem good_of {d : ℕ} (a : Fin d) (grid : ℕ) (x : HelperSample × (Fin d → ℤ)) (hr : 0 < r)
    (hc : 0 ≤ e.regime.outerBefore ∧ 0 ≤ e.regime.outerAfter)
    (hx : 0 ≤ e.regime.exterior ∧ 0 ≤ e.regime.inset)
    (hb : S20.Buffered e.regime r P (buffersOf e r P grid (actualView e r a x))
      e.hasHelper (decide (e.kind ≠ .none)) false)
    (hR : RegularRecord e r P (passageRecord e r P (actualView e r a x))) :
    Good e r P (cells x.1.trace.perimeter x.1.trace.steps) (x.2 a).toNat := by
  have hP : 0 < P := hb.2.1
  have hfit : (actualView e r a x).Fits e := by
    by_contra hf
    rw [buffersOf, ite_eq_left hf] at hb
    exact failedBuffers_fail e.regime hx.1 hx.2 r P hP _ _ _ hb
  have hbuf := hb
  rw [buffersOf, ite_eq_right (not_not.2 hfit)] at hb
  obtain ⟨-, -, -, -, h4, -, -, h6, h7⟩ := hb
  simp only [Nat.cast_zero, zero_add, add_zero, Int.cast_natCast] at h6 h7
  refine ⟨hr, hP, ?_, ?_, fun hk => ⟨?_, ?_, ?_⟩⟩
  · have h1 : ((outerCut e r false : ℕ) : ℝ) ≤ (e.regime.outerBefore : ℝ) * r :=
      Nat.floor_le (mul_nonneg (by exact_mod_cast hc.1) hr.le)
    exact_mod_cast (h1.trans h6.le)
  · have h1 : ((outerCut e r true : ℕ) : ℝ) ≤ (e.regime.outerAfter : ℝ) * r :=
      Nat.floor_le (mul_nonneg (by exact_mod_cast hc.2) hr.le)
    have h2 : (((x.2 a).toNat : ℕ) : ℝ) + (outerCut e r true : ℕ) ≤ (x.1.trace.steps.length : ℕ) :=
      (add_le_add_right h1 _).trans h7.le
    exact_mod_cast h2
  · have h1 := hfit.1
    have h2 : (actualView e r a x).aperture =
      apOf e r (cells x.1.trace.perimeter x.1.trace.steps) (x.2 a).toNat := rfl
    rw [h2, hk] at h1
    split_ifs at h1 with h3
    exact h1
  · have h1 := hfit.1
    have h8 := h4 2
    rw [hk] at h1
    have hka : (actualView e r a x).aperture.kind = .positive := by
      split_ifs at h1 with h3
      exact h1
    simp only [hk, hka] at h8
    simp only [reduceCtorEq, ite_false, or_self, Bool.false_eq_true, add_zero, Fin.reduceEq] at h8
    intro v hv
    have h9 : (e.regime.exterior : ℝ) * P < ((min
        (min |labelOf e (cells x.1.trace.perimeter x.1.trace.steps) (x.2 a).toNat -
            (cells x.1.trace.perimeter x.1.trace.steps).height (actualView e r a x).aperture.step|
          |labelOf e (cells x.1.trace.perimeter x.1.trace.steps) (x.2 a).toNat -
            (cells x.1.trace.perimeter x.1.trace.steps).floor (actualView e r a x).aperture.step|)
        (min |labelOf e (cells x.1.trace.perimeter x.1.trace.steps) (x.2 a).toNat -
            (cells x.1.trace.perimeter x.1.trace.steps).height ((actualView e r a x).aperture.step + 1)|
          |labelOf e (cells x.1.trace.perimeter x.1.trace.steps) (x.2 a).toNat -
            (cells x.1.trace.perimeter x.1.trace.steps).floor ((actualView e r a x).aperture.step + 1)|)
        : ℤ) : ℝ) := h8
    rcases hv with rfl | rfl
    · exact h9.trans_le (Int.cast_le.2 (min_le_left _ _))
    · exact h9.trans_le (Int.cast_le.2 (min_le_right _ _))
  · have h1 := hR.2.2.2.2.2.2.2.2.2.2.1
    rw [ite_eq_left hk] at h1
    obtain ⟨g, g', h2, h3⟩ := h1
    exact ⟨g, g', h2, (h3 g (by simp)).2.1⟩

/-- Number of the corner of the label, from the raw move of the ring. -/
def cornerOf (T : SegmentTrace) (u : ℕ) (H : ℤ) (a : RawMove) : ℕ :=
  (if a.1 = .left then T.height u + a.2 + 1 - H else T.floor u - H).toNat

theorem seam_facts {T : SegmentTrace} {t : ℕ} (h : Good e r P T t) (hk : e.kind = .positive)
    (hf : e.half.forward = false) (hD : 0 ≤ e.regime.D ∧ 10 * e.regime.D < e.regime.exterior) :
    ∃ x, T.steps[(apOf e r T t).step]? = some x ∧
      (apOf e r T t).step + outerCut e r false < t ∧
      T.seam (apOf e r T t).step (labelOf e T t) =
        (runsOf x, cornerOf T (apOf e r T t).step (labelOf e T t) (rawOf x)) ∧
      ((rawOf x).2 + 2).toNat = (runsOf x).length ∧ (rawOf x).2 = ((runsOf x).length : ℤ) - 2 ∧
      10 * seamFar e P + 1 ≤ cornerOf T (apOf e r T t).step (labelOf e T t) (rawOf x) ∧
      cornerOf T (apOf e r T t).step (labelOf e T t) (rawOf x) + 10 * seamFar e P + 2 ≤
        (runsOf x).length := by
  obtain ⟨hr, hP, -, -, h⟩ := h
  obtain ⟨h1, h2, g, g', h3, h4⟩ := h hk
  set H := labelOf e T t
  set A := apOf e r T t with hA
  have hAe : A = T.aperture H true (t - outerCut e r false) := by
    rw [hA, apOf, ite_eq_right (by rw [hk]; decide), hf]; rfl
  have hap : A.step < t - outerCut e r false ∧ ¬ T.Inside H A.step ∧ T.Inside H (A.step + 1) := by
    rw [hAe] at h1 ⊢
    unfold SegmentTrace.aperture at h1 ⊢
    simp only [ite_true] at h1 ⊢
    split_ifs at h1 ⊢ with c1 c2
    have hm := Finset.max'_mem _ c2
    have hm2 := Finset.mem_filter.1 hm
    have hlt := Finset.mem_range.1 hm2.1
    refine ⟨hlt, hm2.2, ?_⟩
    by_contra hn
    change ¬ T.Inside H (Finset.max' _ c2 + 1) at hn
    rcases Nat.lt_or_ge (Finset.max' _ c2 + 1) (t - outerCut e r false) with c3 | c3
    · have := Finset.le_max' _ _ (Finset.mem_filter (p := fun v => ¬ T.Inside H v) |>.2 ⟨Finset.mem_range.2 c3, hn⟩)
      omega
    · have : Finset.max' _ c2 + 1 = t - outerCut e r false := by omega
      rw [this] at hn
      exact c1 (Or.inl hn)
  obtain ⟨hu, hout, hin⟩ := hap
  set u := A.step
  have hclear : ∀ z : ℤ, (e.regime.exterior : ℝ) * P < ((|z| : ℤ) : ℝ) →
      (10 * seamFar e P + 1 : ℤ) ≤ |z| := by
    intro z hz
    have h5 : ((seamFar e P : ℕ) : ℝ) ≤ (e.regime.D : ℝ) * P :=
      Nat.floor_le (mul_nonneg (by exact_mod_cast hD.1) hP.le)
    have h6 : 10 * (e.regime.D : ℝ) < e.regime.exterior := by exact_mod_cast hD.2
    have h7 : (10 * (seamFar e P : ℕ) : ℝ) < ((|z| : ℤ) : ℝ) := by nlinarith
    have h8 : (10 * (seamFar e P : ℕ) : ℤ) < |z| := by exact_mod_cast h7
    omega
  have hcl := fun v hv => h2 v hv
  have hu1 := hcl u (Or.inl rfl)
  have hu2 := hcl (u+1) (Or.inr rfl)
  have hmin : ∀ a b : ℤ, (e.regime.exterior : ℝ) * P < ((min |a| |b| : ℤ) : ℝ) →
      (10 * seamFar e P + 1 : ℤ) ≤ |a| ∧ (10 * seamFar e P + 1 : ℤ) ≤ |b| := fun a b hab =>
    ⟨hclear a (hab.trans_le (Int.cast_le.2 (min_le_left _ _))),
      hclear b (hab.trans_le (Int.cast_le.2 (min_le_right _ _)))⟩
  obtain ⟨c1, c2⟩ := hmin _ _ hu1
  obtain ⟨c3, c4⟩ := hmin _ _ hu2
  have hseam : (contents e r P T t).2.2.2.1 = some
      (seamChunk (T.seam u H).1 ((T.seam u H).2 - seamFar e P) (nS e P) (-(seamFar e P : ℤ)),
        seamChunk (T.seam u H).1 ((T.seam u H).2 + seamNear e P) (nS e P) (seamNear e P)) := by
    simp only [contents, P577.mainContents, passageRecord, hk, ite_true]; rfl
  rw [hseam] at h3
  have hg : (seamChunk (T.seam u H).1 ((T.seam u H).2 - seamFar e P) (nS e P)
      (-(seamFar e P : ℤ))).runs.length = nS e P := by
    rw [(Prod.mk.inj (Option.some.inj h3)).1]; exact h4
  have hlen : 1 ≤ (T.seam u H).1.length := by
    simp only [seamChunk, List.length_take, List.length_drop] at hg
    have : 1 ≤ nS e P := by simp [nS]
    omega
  cases hx : T.steps[u]? with
  | none => simp [SegmentTrace.seam, hx] at hlen
  | some x =>
    refine ⟨x, rfl, by omega, ?_⟩
    have p0 := path_step T hx 0
    have p1 := path_step T hx 1
    simp only [SegmentTrace.Inside, SegmentTrace.height, SegmentTrace.floor] at hout hin c1 c2 c3 c4
    push_cast at hin c3 c4
    obtain ⟨st, F⟩ := x
    cases st with
    | bridge side j => cases side <;> simp [SegmentTrace.seam, hx] at hlen
    | face side runs =>
      cases side
      · simp [rawOf, forgetStep, Step.side, Step.increment] at p0 p1
        rw [p0, p1] at hin
        rw [p1] at c4
        rw [p0] at c3
        have e1 : ((runs.length : ℤ) - 2 + 2).toNat = runs.length := by omega
        have key : (10 * seamFar e P + 1 : ℤ) ≤ T.path u 0 + runs.length - 1 - H ∧
            T.path u 0 + runs.length - 1 - H + 10 * seamFar e P + 2 ≤ runs.length := by
          rcases abs_cases (H - T.path u 0) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
          rcases abs_cases (H - (T.path u 0 + (runs.length - 2))) with ⟨d3, d4⟩ | ⟨d3, d4⟩ <;> omega
        refine ⟨?_, by simpa [rawOf, forgetStep, Step.increment, runsOf] using e1,
          by simp [rawOf, forgetStep, Step.increment, runsOf], ?_, ?_⟩
        · simp only [SegmentTrace.seam, hx, Option.map_some, runsOf, cornerOf, rawOf, forgetStep,
            Step.side, Step.increment, ite_true, Prod.mk.injEq, true_and]
          congr 1; ring
        · simp only [cornerOf, rawOf, forgetStep, Step.side, Step.increment, ite_true, SegmentTrace.height]
          omega
        · simp only [cornerOf, rawOf, forgetStep, Step.side, Step.increment, ite_true,
            SegmentTrace.height, runsOf]
          omega
      · simp [rawOf, forgetStep, Step.side, Step.increment] at p0 p1
        rw [p0, p1] at hin
        rw [p1] at c4
        have e1 : ((runs.length : ℤ) - 2 + 2).toNat = runs.length := by omega
        have key : (10 * seamFar e P + 1 : ℤ) ≤ -T.path u 1 - (T.perimeter - 1) - H ∧
            -T.path u 1 - (T.perimeter - 1) - H + 10 * seamFar e P + 2 ≤ runs.length := by
          rcases abs_cases (H - (-T.path u 1 - (T.perimeter - 1))) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
          rcases abs_cases (H - (-(T.path u 1 + (runs.length - 2)) - (T.perimeter - 1))) with
            ⟨d3, d4⟩ | ⟨d3, d4⟩ <;> omega
        refine ⟨?_, by simpa [rawOf, forgetStep, Step.increment, runsOf] using e1,
          by simp [rawOf, forgetStep, Step.increment, runsOf], ?_, ?_⟩
        · simp [SegmentTrace.seam, hx, runsOf, cornerOf, rawOf, forgetStep, Step.side]
        · simp only [cornerOf, rawOf, forgetStep, Step.side, reduceCtorEq, ite_false, SegmentTrace.floor]
          omega
        · simp only [cornerOf, rawOf, forgetStep, Step.side, reduceCtorEq, ite_false,
            SegmentTrace.floor, runsOf, List.length_reverse]
          omega

end level
end CriticalFK.P1399
