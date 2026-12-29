import CriticalFK.P1930Reads
import CriticalFK.P1930Aperture
import CriticalFK.P1930Draw

/-! P1930: an ordinary buffered sample whose source is a slot of its offspring disk is a stage. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01 S03 ST1 P506 P579 P1488

variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {q : Charge} {J : JoinedDisk y.main.1 y.main.2} {d : ℕ}

theorem past_stage (h : Raw e r P y q) (he : e.Valid d) (hk : e.kind = .positive) :
    (y.aperture e r).step + 1 ≤ y.base - outerCut e r false ∧
      ¬ y.trace.Inside (y.trace.label y.base e.half.coordinate) (y.aperture e r).step ∧
      ∀ u, (y.aperture e r).step < u → u ≤ y.base - outerCut e r false →
        y.trace.Inside (y.trace.label y.base e.half.coordinate) u := by
  have hf : e.half.forward = false := he.2.2.2.2.1 (.inl hk)
  have hA : y.aperture e r = y.trace.aperture (y.trace.label y.base e.half.coordinate) true (y.base - outerCut e r false) := by
    unfold TargetedSample.aperture
    rw [ite_eq_right (by rw [hk]; decide), hf]; rfl
  have h1 : (y.aperture e r).kind = .positive := by
    rcases h.kind with h | h
    · rw [h, hk]
    · rw [hk] at h; exact absurd h.1 (by decide)
  rw [hA] at h1 ⊢
  obtain ⟨g1, -, g3, g4⟩ := past_facts h1
  exact ⟨g1, g3, g4⟩

theorem future_stage (h : Raw e r P y q) (he : e.Valid d) (hk : e.kind = .negative) :
    y.base + outerCut e r true ≤ (y.aperture e r).step ∧ (y.aperture e r).step ≤ y.trace.steps.length ∧
      (∀ u, y.base + outerCut e r true ≤ u → u ≤ (y.aperture e r).step →
        y.trace.Inside (y.trace.label y.base e.half.coordinate) u) ∧
      ((y.aperture e r).kind = .survivor → (y.aperture e r).step = y.trace.steps.length) ∧
      ((y.aperture e r).step < y.trace.steps.length →
        ¬ y.trace.Inside (y.trace.label y.base e.half.coordinate) ((y.aperture e r).step + 1)) := by
  have hf : e.half.forward = true := he.2.2.2.2.2 hk
  have hA : y.aperture e r = y.trace.aperture (y.trace.label y.base e.half.coordinate) false (y.base + outerCut e r true) := by
    unfold TargetedSample.aperture
    rw [ite_eq_right (by rw [hk]; decide), hf]; rfl
  have h1 : (y.aperture e r).kind = .negative ∨ (y.aperture e r).kind = .survivor := by
    rcases h.kind with h | h
    · rw [h]; exact .inl hk
    · exact .inr h.2
  rw [hA] at h1 ⊢
  exact future_facts h1

theorem step_le (h : Raw e r P y q) (he : e.Valid d) (hh : e.hasHelper = true) :
    (y.aperture e r).step ≤ y.trace.steps.length := by
  rcases (kind_ne hh).1 with hk | hk
  · have := (past_stage h he hk).1
    have := h.cuts he.1
    omega
  · exact (future_stage h he hk).2.1

theorem turn_of {n : ℕ+} {M : ST1.Decorated n} {K : EmbeddedDisk M} (hK : DiskGeometry K) {F : S08.Filling} (hF : K.filling = F)
    {i : ℕ} {E : Disk F.1} (hE : reroot F.2 i = some E) :
    (∃ T, EmbeddedReroot K T i) ∧ ∀ T, EmbeddedReroot K T i → T.filling = ⟨F.1, E⟩ := by
  subst hF
  exact ⟨(reroot_exists hK hE).imp fun _ h => h.1, fun _ h => reroot_filling h hE⟩

/-- The offspring disk in use, and the same disk read from the source. -/
structure Disks (red : Bool) (e : PassageCase) (r : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2) (q : Charge) : Prop where
  geo : DiskGeometry (Coloured.interiorAt red J)
  used : DiskGeometry (stageOf red e r y J q).used
  filling : (stageOf red e r y J q).used.filling = y.offspring e r
  pos : (stageOf red e r y J q).used.filling.1 ≠ 0
  turn : EmbeddedReroot (stageOf red e r y J q).used (stageOf red e r y J q).poly y.source
  runs : Runs (stageOf red e r y J q).poly.filling q.run.trace.steps q.run.trace.survivor
  perimeter : q.run.trace.perimeter = (stageOf red e r y J q).poly.filling.1

theorem disks (hJ : Coloured.joinedAt red y.main.2 = some J) (h : Raw e r P y q) (he : e.Valid d) (hh : e.hasHelper = true) :
    Disks red e r y J q := by
  have g0 : DiskGeometry (Coloured.interiorAt red J) := P1281.Gap1_of red _ _ J (exact_of hJ)
  have g1 : Runs (Coloured.interiorAt red J).filling y.trace.steps y.trace.survivor := trace_runs y.main y.target y.coins
  obtain ⟨g2, g3⟩ := child_facts g0 g1 (step_le h he hh)
  change DiskGeometry (stageOf red e r y J q).used at g2
  change (stageOf red e r y J q).used.filling = y.offspring e r at g3
  obtain ⟨x, E, -, hE, hp, rfl⟩ := charge_read h.charge
  obtain ⟨hex, hfill⟩ := turn_of g2 g3 hE
  have hpoly : drawnOffspring red e r y J = hex.choose := dite_eq_left hex
  have turn : EmbeddedReroot ((drawnMain red y J).child (y.aperture e r).step) (drawnOffspring red e r y J) y.source :=
    hpoly ▸ hex.choose_spec
  have hfill := hfill _ turn
  refine ⟨g0, g2, g3, by rw [g3]; exact hp, turn, ?_, ?_⟩
  · change Runs (drawnOffspring red e r y J).filling _ _
    rw [hfill]
    exact trace_runs _ _ _
  · change _ = (drawnOffspring red e r y J).filling.1
    rw [hfill]; rfl

theorem turn_slot (D : Disks red e r y J q) (h : Raw e r P y q) (he : e.regime.Valid) (hs : y.source < (y.offspring e r).1) (k : ℤ) :
    slotAt (stageOf red e r y J q).poly (q.offset + k) = slotAt (stageOf red e r y J q).used (q.slot + k) := by
  refine reroot_slot D.turn D.pos ?_
  rw [D.filling]
  have h1 := ((offset_mod h.charge hs (slot_lt h.charge (h.intact he))).add_right (k + y.source)).symm
  rw [show (q.slot : ℤ) - y.source + (k + y.source) = q.slot + k by ring, ← add_assoc] at h1
  exact h1

theorem ok_of (D : Disks red e r y J q) (h : Raw e r P y q) (he : e.Valid d) (hh : e.hasHelper = true)
    (hs : y.source < (y.offspring e r).1) : (stageOf red e r y J q).Ok e r P := by
  have hf1 : e.kind = .positive → e.half.forward = false := fun hk => he.2.2.2.2.1 (.inl hk)
  have hf2 : e.kind = .negative → e.half.forward = true := he.2.2.2.2.2
  have hsame := reroot_same D.used D.turn D.pos
  exact {
    geo := D.geo
    runs := trace_runs y.main y.target y.coins
    perimeter := rfl
    cuts := h.cuts he.1
    kind := (kind_ne hh).1
    past := past_stage h he
    future := fun hk => by
      obtain ⟨a, b, c, -, f⟩ := future_stage h he hk
      exact ⟨a, b, c, f⟩
    slot := by
      obtain ⟨x, E, hx, -, -, rfl⟩ := charge_read h.charge
      exact hx
    clear := fun u h1 h2 => by
      refine h.clear he.1 hh u ?_ ?_ <;> rcases (kind_ne hh).1 with hk | hk
      · rw [hf1 hk]; exact (h1 hk).1
      · rw [hf2 hk]; exact (h2 hk).1
      · rw [hf1 hk]; exact (h1 hk).2
      · rw [hf2 hk]; exact (h2 hk).2
    ends := fun u h1 h2 => by
      refine h.ends he.1 hh u (h1.imp_right fun h3 => ⟨h3, fun h4 => ?_⟩)
      rcases (kind_ne hh).1 with hk | hk
      · rcases h.kind with h5 | h5
        · rw [h4, hk] at h5; exact absurd h5 (by decide)
        · rw [hk] at h5; exact absurd h5.1 (by decide)
      · have h5 := (future_stage h he hk).2.2.2.1 h4
        have h6 : u = (y.aperture e r).step + 1 := h3
        have h7 : u ≤ y.trace.steps.length := h2
        omega
    width := h.width he.1
    central := h.central he.1
    polyGeo := (P1284.reroot_inheritance _ _ _ _ _ D.turn D.used).1
    polyFlags := hsame.1.le
    polyCell := hsame.2.le
    polyBlue := D.turn.2.2.1
    polyRuns := D.runs
    polyPerimeter := D.perimeter
    long := h.long he.1
    polyWidth := h.helperWidth he.1
    polyCentral := h.helper he.1
    offset := h.shift he.1
    arc := fun k _ => turn_slot D h he.1 hs k }

/-- `P1488.GapOrdinary` for one sample whose source is a slot of the offspring disk in use. -/
theorem ordinary_stage (he : e.Valid d) (hh : e.hasHelper = true) (hi : 1 ≤ innerCut e r) (hv : 1 ≤ (e.regime.v : ℝ)*P)
    (hy : y ∈ targetedBuffered e r P) (hs : y.source < (y.offspring e r).1)
    (hR : RegularRecord e r P (passageRecord e r P (targetedView e r y))) (hJ : Coloured.joinedAt red y.main.2 = some J) :
    TipEnds red e r P y J ∧ ∃ W, Draws red e r P y J W := by
  obtain ⟨q, h⟩ := raw_of he.1 hh hy
  have hk := (kind_ne hh).2.2
  have D := disks hJ h he hh
  have hsame := reroot_same D.used D.turn D.pos
  exact ⟨tip_ends he.1 h.hr hi h hh hk, stageOf red e r y J q, {
    disk := rfl
    trace := rfl
    base := rfl
    ok := ok_of D h he hh hs
    whole := ⟨hsame.1, hsame.2, turn_slot D h he.1 hs⟩
    reads := reads_of h he.1 hh hv hs D.filling hR
    near := near_sub h.charge hh hk
    far := far_sub h.charge hh hk }⟩

/-- The sizes. -/
theorem size_bound (he : e.Valid d) : ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P → 1 ≤ innerCut e r ∧ 1 ≤ (e.regime.v : ℝ)*P := by
  obtain ⟨L, hL⟩ := cut_large he.1
  have hv := (reals he.1).1
  refine ⟨max L (1/(e.regime.v : ℝ)), fun r P hr hP => ⟨(hL r ((le_max_left _ _).trans hr)).2.1, ?_⟩⟩
  have := (le_max_right _ _).trans hP
  rwa [div_le_iff₀ hv, mul_comm] at this

/-- `P1488.GapOrdinary` with the one condition which is missing in `I01.targetedView`. -/
theorem GapOrdinary_sourced : ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.hasHelper = true → ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P →
    ∀ (red : Bool), ∀ y ∈ targetedBuffered e r P, y.source < (y.offspring e r).1 →
      RegularRecord e r P (passageRecord e r P (targetedView e r y)) →
      ∀ J, Coloured.joinedAt red y.main.2 = some J → TipEnds red e r P y J ∧ ∃ W, Draws red e r P y J W := by
  intro e d he hh
  obtain ⟨L, hL⟩ := size_bound he
  refine ⟨L, fun r P hr hP red y hy hs hR J hJ => ?_⟩
  obtain ⟨hi, hv⟩ := hL r P hr hP
  exact ordinary_stage he hh hi hv hy hs hR hJ

end CriticalFK.P1930
