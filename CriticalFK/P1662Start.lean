import CriticalFK.P1662Cap
import CriticalFK.P1662Hit
import CriticalFK.P1662Word
import CriticalFK.P952Start

/-! P1662: target, trace and children of a start caller. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P657 P659 F14 P842 P957 P959

section chains
variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

theorem chain_put {K : List ℕ} {r : ℕ → ℝ} {u : Seeds} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'},
    Chain y (put K r u) z l z' ↔ Chain y u z l z' := by
  have h (z : PeelState (ST1.representative y.1)) : nextPeel (y,put K r u) z = nextPeel (y,u) z :=
    P912.nextPeel_congr y _ _ (fun t => by simp only [physicalDirection,loopSign,put_low K r u (q := (0,[],_)) (by simp)]) z
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih => intro z z'; simp only [Chain,h,ih]

theorem chain_last {u : Seeds} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'}, Chain y u z l z' →
    z' = ((l.getLast?).map (·.after)).getD z := by
  induction l with
  | nil => rintro z z' rfl; rfl
  | cons a l ih =>
    rintro z z' ⟨ha,h⟩
    rw [ih h,List.getLast?_cons]
    cases l.getLast? <;> rfl

theorem chain_lengths {u : Seeds} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'}, Chain y u z l z' →
    runLengths z.frame.lengths (l.map (·.step)) = some z'.frame.lengths := by
  induction l with
  | nil => rintro z z' rfl; rfl
  | cons a l ih =>
    rintro z z' ⟨ha,h⟩
    rw [List.map_cons,runLengths,(nextPeel_some ha).2.2.2.1]
    exact ih h

/-- The boundary of the last disk, from its rim. -/
theorem rim_back {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (hz : z.Valid) :
    z.disk.boundary.idxOf z.frame.active < z.disk.filling.1 ∧
    z.disk.boundary = (frameRim z.frame).rotate ((frameRim z.frame).length - z.disk.boundary.idxOf z.frame.active) := by
  obtain ⟨i,hi⟩ := valid_frameRim hz
  have hnd := boundary_nodup _ hz.1
  have hl : (frameRim z.frame).length = z.disk.boundary.length := by rw [← hi,List.length_rotate]
  have hp : 0 < z.disk.boundary.length := by rw [← hl]; simp [frameRim]
  have hm := Nat.mod_lt i hp
  have h0 : z.disk.boundary[i % z.disk.boundary.length]? = some z.frame.active := by
    have h := congrArg (fun l : List ℕ => l[0]?) hi
    rw [List.getElem?_rotate hp,Nat.zero_add] at h
    exact h
  have h1 : z.disk.boundary.idxOf z.frame.active = i % z.disk.boundary.length := by
    obtain ⟨h2,h3⟩ := List.getElem?_eq_some_iff.1 h0
    rw [← h3,hnd.idxOf_getElem]
  rw [h1,← boundary_length]
  refine ⟨hm,?_⟩
  rw [hl,← hi,List.rotate_rotate,← List.rotate_mod _ (i + _)]
  have h4 := Nat.div_add_mod i z.disk.boundary.length
  have h5 := Nat.mul_add z.disk.boundary.length (i / z.disk.boundary.length) 1
  have h6 : i + (z.disk.boundary.length - i % z.disk.boundary.length) =
    z.disk.boundary.length * (i / z.disk.boundary.length + 1) := by omega
  rw [h6,Nat.mul_mod_right,List.rotate_zero]

end chains

/-- The deterministic target slot. -/
def aim (k ρ s : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) : Option ℕ :=
  if h : ∃ j, named k ρ r j ∈ Z ∧ named k ρ r j ≠ s then some (named k ρ r (Nat.find h)) else none

/-- Labels of the first frame. -/
def frame0 (k s g : ℕ) : SlotFrame := frameAt ((List.range k).map (· + 1)) s g

/-- Labels on the last disk, whose active slot has number `i`. -/
def lastLabels (k s g : ℕ) (w : List Step) (i : ℕ) : List ℕ :=
  (frameRim (symRun (frame0 k s g) w)).rotate ((frameRim (symRun (frame0 k s g) w)).length - i)

variable {D : Filling} {J : JoinedDisk D.1 D.2}

def state0 (J : JoinedDisk D.1 D.2) (s g : ℕ) : PeelState (ST1.representative J.sample.1) :=
  ⟨J.interior,frameAt J.interior.boundary s g⟩

theorem lab_rim (J : JoinedDisk D.1 D.2) (s g : ℕ) (hD : 0 < D.1) :
    frameMap (lab J.interior.boundary) (state0 J s g).frame = frame0 D.1 s g := by
  have h : J.interior.boundary.map (lab J.interior.boundary) = (List.range D.1).map (· + 1) := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    rcases lt_or_ge i D.1 with hi | hi
    · have hi' : i < J.interior.boundary.length := by rwa [bd_length]
      rw [List.getElem?_eq_getElem hi',List.getElem?_range hi]
      simp only [Option.map_some,Option.some.injEq]
      exact lab_eq.2 ⟨List.getElem?_eq_getElem hi',(bd_nodup J).idxOf_getElem _ hi'⟩
    · rw [List.getElem?_eq_none (by rwa [bd_length]),List.getElem?_eq_none (by simpa)]
      rfl
  rw [frame0,← h,P659.frameAt_map (by rw [bd_length]; exact hD)]
  rfl

theorem aim_spec {k ρ s g : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (h : aim k ρ s Z r = some g) (hk : 0 < k) :
    g ∈ Z ∧ g ≠ s ∧ g < k := by
  unfold aim at h
  split_ifs at h with he
  obtain rfl := Option.some.inj h
  exact ⟨(Nat.find_spec he).1,(Nat.find_spec he).2,named_lt hk _ _⟩

theorem start_target {ρ s : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hs : s < D.1) (u : Seeds) :
    (start J ρ s Z).target (seeded J (put J.interior.key r u)) =
      (aim D.1 ρ s Z r).bind fun g => J.interior.boundary[g]? := by
  have hD : 0 < D.1 := by omega
  have hat (j : ℕ) := start_at hD r u (c := start J ρ s Z) (ρ := ρ) rfl rfl j
  have hs' : s < J.interior.boundary.length := by rwa [bd_length]
  have hact : (start J ρ s Z).active = J.interior.boundary[s] := by
    change J.interior.boundary[s]?.getD 0 = _
    rw [List.getElem?_eq_getElem hs']; rfl
  have hp (j : ℕ) : (∃ t, (start J ρ s Z).targetAt (seeded J (put J.interior.key r u)) j = some t ∧
      t ∈ (start J ρ s Z).eligible ∧ t ≠ (start J ρ s Z).active) ↔ named D.1 ρ r j ∈ Z ∧ named D.1 ρ r j ≠ s := by
    obtain ⟨w,hw,h1,h2⟩ := named_get (J := J) hD ρ r j
    rw [hat,h1]
    simp only [Option.some.injEq,exists_eq_left']
    rw [mem_start,h2,hact]
    refine ⟨fun ⟨h3,h4⟩ => ⟨h3.2,fun h => h4 ?_⟩,fun ⟨h3,h4⟩ => ⟨⟨hw,h3⟩,fun h => h4 ?_⟩⟩
    · rw [h,List.getElem?_eq_getElem hs'] at h1; exact (Option.some.inj h1).symm
    · rw [← h2,h,(bd_nodup J).idxOf_getElem]
  unfold FanCaller.target aim
  by_cases h : ∃ j, named D.1 ρ r j ∈ Z ∧ named D.1 ρ r j ≠ s
  · have h' := (exists_congr hp).2 h
    rw [dite_eq_left h,dite_eq_left h',hat]
    have : Nat.find h' = Nat.find h := Nat.find_congr' (fun {j} => hp j)
    rw [this]; rfl
  · rw [dite_eq_right h,dite_eq_right (fun h' => h ((exists_congr hp).1 h'))]; rfl

/-- Everything about the route of a start caller with target slot `g`. -/
structure Run (J : JoinedDisk D.1 D.2) (ρ s g : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) (u : Seeds)
    (l : List (PeelEvent (ST1.representative J.sample.1))) (z : PeelState (ST1.representative J.sample.1)) : Prop where
  chain : Chain J.sample u (state0 J s g) l z
  stop : nextPeel (J.sample,u) z = none
  trace : callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z) = l
  split : callerSplit (seeded J (put J.interior.key r u)) (start J ρ s Z) = P800.canonicalSplit D.1 s g

theorem start_run {ρ s g : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hs : s < D.1) (hg : aim D.1 ρ s Z r = some g) (u : Seeds) :
    ∃ t l z, J.interior.boundary[g]? = some t ∧ J.interior.boundary.idxOf t = g ∧
      (start J ρ s Z).target (seeded J (put J.interior.key r u)) = some t ∧ Run J ρ s g Z r u l z := by
  have hD : 0 < D.1 := by omega
  have hg' : g < J.interior.boundary.length := by rw [bd_length]; exact (aim_spec hg hD).2.2
  have hidx := (bd_nodup J).idxOf_getElem _ hg'
  have ht : (start J ρ s Z).target (seeded J (put J.interior.key r u)) = some J.interior.boundary[g] := by
    rw [start_target hs,hg]
    exact List.getElem?_eq_getElem hg'
  let N := 6 * (J.index + 1) + 1
  have htr : callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z) =
      peelTrace (J.sample,put J.interior.key r u) N (state0 J s g) := by
    unfold callerTrace
    rw [ht]
    change peelTrace (seeded J (put J.interior.key r u)) N ⟨J.interior,frameAt J.interior.boundary s (J.interior.boundary.idxOf J.interior.boundary[g])⟩ = _
    rw [hidx]; rfl
  have hch := chain_of_trace (y := J.sample) (u := put J.interior.key r u) N (state0 J s g)
  have hcard : Fintype.card (DiskDart (state0 J s g).disk.filling.2) < N := P952.start_fuel J
  refine ⟨_,_,finalState (J.sample,put J.interior.key r u) N (state0 J s g),List.getElem?_eq_getElem hg',hidx,ht,
    chain_put.1 hch,?_,htr,?_⟩
  · have h := trace_exhausted (J.sample,put J.interior.key r u) N (state0 J s g) hcard
    rwa [P912.nextPeel_congr J.sample _ u (fun t => by
      simp only [physicalDirection,loopSign,put_low J.interior.key r u (q := (0,[],_)) (by simp)])] at h
  · unfold callerSplit
    rw [ht]
    change (frameAt J.interior.boundary s (J.interior.boundary.idxOf J.interior.boundary[g])).lengths = _
    rw [hidx,frame_lengths,bd_length]

end CriticalFK.P1662
