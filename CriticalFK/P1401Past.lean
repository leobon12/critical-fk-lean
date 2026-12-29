import CriticalFK.P1401Level

/-! P1401: the past of a run in the actual sample. A later window of the run is fresh given the
past, and the past at one scale determines the records of all smaller scales. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 F14 S19 P577

variable {d p : ℕ}

/-- Main word, other children with their coins, earlier runs in child `u`, and of run `k` the raw
word and the first `m` marked steps. -/
def Past (t : Fin d → ℤ) (u k m : ℕ) (x₀ x : HelperSample) : Prop :=
  OuterSame d u x₀ x ∧ (∀ i < k, P587.earlier x₀ t u i = P587.earlier x t u i) ∧
  (scheduledRun x₀ t u k).map (fun r => (prim r.trace.steps, r.trace.steps.take m)) =
    (scheduledRun x t u k).map fun r => (prim r.trace.steps, r.trace.steps.take m)

variable {t : Fin d → ℤ} {u k m : ℕ} {x y z : HelperSample}

lemma past_refl : Past t u k m x x := ⟨⟨⟨rfl,rfl,rfl⟩,fun _ _ _ _ _ _ _ => rfl⟩,fun _ _ => rfl,rfl⟩

lemma outside_length {T T' : SegmentTrace} (h : P1449.Outside u T T') :
    T.steps.length = T'.steps.length := by simpa using congrArg List.length h.2.1

lemma past_symm (h : Past t u k m x y) : Past t u k m y x := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  refine ⟨⟨⟨h1.1.symm,h1.2.1.symm,h1.2.2.symm⟩,fun v hv hu i hi j hj => ?_⟩,
    fun i hi => (h3 i hi).symm,h4.symm⟩
  have hv' : v < x.trace.steps.length := by rw [outside_length h1]; exact hv
  rw [← other_fillingAt h1 hv' hu] at hj
  exact (h2 v hv' hu i hi j hj).symm

lemma past_trans (h : Past t u k m x y) (h' : Past t u k m y z) : Past t u k m x z := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  obtain ⟨⟨h1',h2'⟩,h3',h4'⟩ := h'
  refine ⟨⟨⟨h1.1.trans h1'.1,h1.2.1.trans h1'.2.1,h1.2.2.trans h1'.2.2⟩,fun v hv hu i hi j hj => ?_⟩,
    fun i hi => (h3 i hi).trans (h3' i hi),h4.trans h4'⟩
  refine (h2 v hv hu i hi j hj).trans (h2' v (by rw [← outside_length h1]; exact hv) hu i hi j ?_)
  rw [← other_fillingAt h1 hv hu]; exact hj

theorem actual_slice (hp : 0 < p) (hk : k < 2*d) (x₀ : HelperSample) {r₀ : HelperRun}
    (hr₀ : scheduledRun x₀ t u k = some r₀) (hm : m ≤ r₀.trace.steps.length) (n : ℕ)
    (B : List Content) :
    helperLaw d p {x | Past t u k m x₀ x ∧ (scheduledRun x t u k).map
        (fun r => (r.trace.steps.drop m).take n) = some B} =
      helperLaw d p {x | Past t u k m x₀ x} *
        given (((prim r₀.trace.steps).drop m).take n) B := by
  obtain ⟨c,hc⟩ := outer_transfer (d := d) hp u x₀
  let seed := P1449.seedT x₀.trace t u
  let v := prim r₀.trace.steps
  let A := r₀.trace.steps.take m
  have hrun : ∀ z ω, P1449.Outside u x₀.trace (balancedTrace z.code) → ∀ j < 2*d,
      scheduledRun (P574.withTapes d z ω) t u j =
        P573.localRun (P1449.child (d := d) z ω u) seed j := fun z ω ho j hj => by
    rw [P1449.run_agree z ω t u hj, P1449.outer_seed, ← P1449.outside_seed ho t]
  have hE : ∀ z ω, P1449.Outside u x₀.trace (balancedTrace z.code) → ∀ i < k,
      P587.earlier (P574.withTapes d z ω) t u i =
        P1447.word seed (P1449.child (d := d) z ω u) i := fun z ω ho i hi => by
    unfold P587.earlier
    rw [hrun z ω ho i (hi.trans hk)]; rfl
  have h1 := hc (fun x => (∀ i < k, P587.earlier x₀ t u i = P587.earlier x t u i) ∧
      (scheduledRun x₀ t u k).map (fun r => (prim r.trace.steps, r.trace.steps.take m)) =
        (scheduledRun x t u k).map fun r => (prim r.trace.steps, r.trace.steps.take m))
    (fun y => (∀ i < k, P1447.word seed y i = P587.earlier x₀ t u i) ∧
      RunIs (P573.localRun y seed k) v fun L => L.take m = A) (fun z ω ho => by
      refine and_congr (forall_congr' fun i => forall_congr' fun hi => ?_) ?_
      · rw [hE z ω ho i hi, eq_comm]
      · rw [hr₀, hrun z ω ho k hk]
        unfold RunIs
        cases P573.localRun (P1449.child (d := d) z ω u) seed k with
        | none => simp
        | some r => simp [v, A, eq_comm])
  have h2 := hc (fun x => ((∀ i < k, P587.earlier x₀ t u i = P587.earlier x t u i) ∧
      (scheduledRun x₀ t u k).map (fun r => (prim r.trace.steps, r.trace.steps.take m)) =
        (scheduledRun x t u k).map fun r => (prim r.trace.steps, r.trace.steps.take m)) ∧
      (scheduledRun x t u k).map (fun r => (r.trace.steps.drop m).take n) = some B)
    (fun y => (∀ i < k, P1447.word seed y i = P587.earlier x₀ t u i) ∧
      RunIs (P573.localRun y seed k) v fun L => L.take m = A ∧ (L.drop m).take n = B)
    (fun z ω ho => by
      rw [and_assoc]
      refine and_congr (forall_congr' fun i => forall_congr' fun hi => ?_) ?_
      · rw [hE z ω ho i hi, eq_comm]
      · rw [hr₀, hrun z ω ho k hk]
        unfold RunIs
        cases P573.localRun (P1449.child (d := d) z ω u) seed k with
        | none => simp
        | some r => simp [v, A, eq_comm, and_assoc])
  have h3 := local_slice (d := d) (q := (x₀.trace.fillingAt u).1) (seed := seed) hk
    (P587.earlier x₀ t u) v m n (by rw [prim_length]; exact hm) A B
  have e1 : {x | Past t u k m x₀ x ∧ (scheduledRun x t u k).map
      (fun r => (r.trace.steps.drop m).take n) = some B} = {x | OuterSame d u x₀ x ∧
      ((∀ i < k, P587.earlier x₀ t u i = P587.earlier x t u i) ∧
      (scheduledRun x₀ t u k).map (fun r => (prim r.trace.steps, r.trace.steps.take m)) =
        (scheduledRun x t u k).map fun r => (prim r.trace.steps, r.trace.steps.take m)) ∧
      (scheduledRun x t u k).map (fun r => (r.trace.steps.drop m).take n) = some B} := by
    ext x; exact and_assoc
  rw [e1, h2, h3]
  unfold Past
  rw [h1, mul_assoc]

/-- The present child and the runs in it when only another child was hidden. -/
lemma other_run (h : OuterSame d u x y) {v i : ℕ} (hv : v < x.trace.steps.length) (hu : v ≠ u)
    (hi : i < 2*d) : scheduledRun x t v i = scheduledRun y t v i := by
  have hp' : x.main.1 = y.main.1 :=
    (P574.main_perimeter _).symm.trans (h.1.1.trans (P574.main_perimeter _))
  have hw' : x.main.word = y.main.word :=
    (P587.steps_word x).symm.trans (h.1.2.1.trans (P587.steps_word y))
  unfold scheduledRun
  rw [P587.seed_eq hp' hw', other_fillingAt h.1 hv hu]
  refine P574.helperRun_congr _ _ i fun j hj l hl => ?_
  rw [← other_fillingAt h.1 hv hu] at hl
  exact h.2 v hv hu j (by omega) l hl

/-! ### The reader of one scale -/

variable {e : PassageCase} {a : Fin d} {r r' P P' : ℝ} {g : ℕ}

variable (e a t r) in
/-- The class of a sample: its past, or the sample itself when no child is reached. -/
def reader (x : HelperSample) : Set HelperSample :=
  if Good e a t r x then {y | Past t (reach e a t r x) e.prescription (helperInner e r) x y} else {x}

lemma good_past (hh : e.hasHelper = true) (h : P1449.Outside u x.trace y.trace) :
    (view e a t r x).aperture = (view e a t r y).aperture := by
  rw [view_aperture hh, view_aperture hh, P574.aperture_congr h.1 h.2.1,
    (P574.label_congr h.1 h.2.1).2.2]

lemma reader_eq (hh : e.hasHelper = true) (hx : Good e a t r x) :
    reader t e a r y = reader t e a r x ↔
      Past t (reach e a t r x) e.prescription (helperInner e r) x y := by
  constructor
  · intro h
    by_cases hy : Good e a t r y
    · have h1 : y ∈ reader t e a r y := by
        unfold reader; rw [ite_eq_left hy]; exact past_refl
      rw [h] at h1
      unfold reader at h1
      rwa [ite_eq_left hx] at h1
    · have h1 : x ∈ reader t e a r x := by
        unfold reader; rw [ite_eq_left hx]; exact past_refl
      rw [← h] at h1
      unfold reader at h1
      rw [ite_eq_right hy] at h1
      obtain rfl : x = y := h1
      exact past_refl
  · intro h
    have h1 := good_past (e := e) (a := a) (t := t) (r := r) hh h.1.1
    have hy : Good e a t r y := by unfold Good at hx ⊢; rwa [← h1]
    have h2 : reach e a t r y = reach e a t r x := by unfold reach; rw [h1]
    unfold reader
    rw [ite_eq_left hx, ite_eq_left hy, h2]
    ext w
    exact ⟨fun hw => past_trans h hw, fun hw => past_trans (past_symm h) hw⟩

lemma reader_bad (hx : ¬ Good e a t r x) : reader t e a r y = reader t e a r x ↔ y = x := by
  constructor
  · intro h
    have h0 : reader t e a r x = {x} := by unfold reader; rw [ite_eq_right hx]
    have h1 : y ∈ reader t e a r y := by
      unfold reader
      split_ifs
      · exact past_refl
      · rfl
    rw [h, h0] at h1
    exact h1
  · rintro rfl; rfl

/-- One scale is a function of its past, up to the marks in its window. -/
theorem past_same (hv : e.Valid d) (hh : e.hasHelper = true) (hm : Mask e a t r P g x)
    (h : Past t (reach e a t r x) e.prescription (helperInner e r) x y) :
    Mask e a t r P g y ∧ helperWords (record e a t r P x) = helperWords (record e a t r P y) := by
  have h1 := mask_transfer hv hh h.1.1
    (fun v h1 h2 => reach_outside hh (fun _ => le_rfl) (mask_good hv hh hm) h1 h2)
    h.2.1 (by simpa [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.fst) h.2.2) hm
  exact ⟨h1.1,h1.2.1⟩

/-- Smaller scales are functions of the past of a larger one. -/
theorem past_smaller (hv : e.Valid d) (hh : e.hasHelper = true)
    (hc : ∀ b, outerCut e r' b ≤ outerCut e r b) (hi : helperInner e r' ≤ helperInner e r)
    (ho : helperOuterCut e r' ≤ helperInner e r) (hx : Good e a t r x) (hm : Mask e a t r' P' g x)
    (h : Past t (reach e a t r x) e.prescription (helperInner e r) x y) :
    Mask e a t r' P' g y ∧ record e a t r' P' x = record e a t r' P' y := by
  have hk : e.prescription < 2*d := hv.2.2.2.1
  have hu := fun v h1 h2 => reach_outside (r' := r') hh hc hx (v := v) h1 h2
  rcases reach_order hh (hc _) hx (mask_good hv hh hm) with h1 | h1
  · have h2 := mask_transfer hv hh h.1.1 hu (by rw [h1]; exact h.2.1)
      (by rw [h1]; simpa [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.fst) h.2.2) hm
    refine ⟨h2.1,h2.2.2 ?_⟩
    rw [h1]
    have h3 := congrArg (Option.map fun q : List S08.RawMove × List Content =>
      (q.2.drop (helperInner e r')).take (helperOuterCut e r' - helperInner e r')) h.2.2
    have h4 : ∀ L : List Content, ((L.take (helperInner e r)).drop (helperInner e r')).take
        (helperOuterCut e r' - helperInner e r') =
        (L.drop (helperInner e r')).take (helperOuterCut e r' - helperInner e r') := fun L => by
      rw [List.drop_take, List.take_take]
      congr 1
      omega
    simpa only [Option.map_map, Function.comp_def, h4] using h3
  · by_cases h0 : reach e a t r' x = reach e a t r x
    · have h2 := mask_transfer hv hh h.1.1 hu (by rw [h0]; exact h.2.1)
        (by rw [h0]; simpa [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.fst) h.2.2) hm
      refine ⟨h2.1,h2.2.2 ?_⟩
      rw [h0]
      have h3 := congrArg (Option.map fun q : List S08.RawMove × List Content =>
        (q.2.drop (helperInner e r')).take (helperOuterCut e r' - helperInner e r')) h.2.2
      have h4 : ∀ L : List Content, ((L.take (helperInner e r)).drop (helperInner e r')).take
          (helperOuterCut e r' - helperInner e r') =
          (L.drop (helperInner e r')).take (helperOuterCut e r' - helperInner e r') := fun L => by
        rw [List.drop_take, List.take_take]
        congr 1
        omega
      simpa only [Option.map_map, Function.comp_def, h4] using h3
    · have h2 : ∀ i < 2*d, scheduledRun x t (reach e a t r' x) i =
          scheduledRun y t (reach e a t r' x) i := fun i hi => other_run h.1 h1 h0 hi
      have h3 := mask_transfer hv hh h.1.1 hu
        (fun j hj => by unfold P587.earlier; rw [h2 j (hj.trans hk)]) (by rw [h2 _ hk]) hm
      exact ⟨h3.1,h3.2.2 (by rw [h2 _ hk])⟩

end CriticalFK.P1401
