import CriticalFK.P650Reduce
import CriticalFK.P487Mobius
import CriticalFK.P494Scale

/-! P650, on one sample: the loops of the disk are the boundaries of the positive pieces and the loops of the pieces, with their lengths
(`S48.LoopsSplit`), from the traces and the insides of the loops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P650
open S48 (StepData LoopDisk CutDisk LoopsSplit cutLength)
open S04 (CircleLength diskState boundaryLabel)
open S09 (GoodReading unitChart)

/-- The piece `n` as a part of the disk: its chart `cht w n` and its disk `dsk w n`. -/
structure Fits (w : Smp) (n : ℕ) (c : S05.PinchDisk S05.D) : Prop where
  per : 0 < c.perimeter
  conf : MoT.Conf (cht w n) dWin dWin
  cont : ContinuousOn (cht w n) (Metric.closedBall 0 1)
  cut : CutDisk w.1.1.1 (cht w n) (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1)
  label : ∀ t ∈ Icc (0 : ℝ) 1, cht w n (boundaryLabel ((dsk w n).1.2.2 : Measure ℂ) (dsk w n).2 (if S48.forward c then t else -t)) =
    c.image (t * c.perimeter)
  area : (w.1.1.1.2.1 : Measure ℂ).restrict (cht w n '' Metric.ball 0 1) =
    ENNReal.ofReal (c.perimeter ^ 2) • (((dsk w n).1.2.1 : Measure ℂ).restrict (Metric.ball 0 1)).map (cht w n)

/-- What is used of the disk of a piece, and of its loops. -/
structure KidOK (w : Smp) (n : ℕ) : Prop where
  read : GoodReading (dsk w n).1.1
  form : (dsk w n).1 = diskState 2 (dsk w n).1.1
  len : CircleLength ((dsk w n).1.2.2 : Measure ℂ) 1
  loops : (nst (fld w n)).IsSimpleDisjoint
  ball : ∀ i : ST3.Occurrence (nst (fld w n)), (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1

/-- **The loops of the disk and the loops of the pieces**, by traces and insides. -/
structure Loops (w : Smp) : Prop where
  all : ∀ i : ST3.Occurrence (nst w.1.2.2), (∃ n c, pc w n = some c ∧ c.positive = true ∧
      (ST3.occurrenceLoop i).trace = OnePoint.some '' (c.image '' Icc 0 c.perimeter)) ∨
    ∃ n c, pc w n = some c ∧ ∃ j : ST3.Occurrence (nst (fld w n)), (ST3.occurrenceLoop i).trace =
      (fun z => OnePoint.some (cht w n z)) '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop j).trace}
  pos : ∀ n c, pc w n = some c → c.positive = true → ∃ i : ST3.Occurrence (nst w.1.2.2),
    (ST3.occurrenceLoop i).trace = OnePoint.some '' (c.image '' Icc 0 c.perimeter) ∧
    ST3.loopInterior (ST3.occurrenceLoop i) = (fun z => OnePoint.some (cht w n z)) '' Metric.ball 0 1
  kid : ∀ n c, pc w n = some c → ∀ j : ST3.Occurrence (nst (fld w n)), ∃ i : ST3.Occurrence (nst w.1.2.2),
    (ST3.occurrenceLoop i).trace = (fun z => OnePoint.some (cht w n z)) '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop j).trace} ∧
    ST3.loopInterior (ST3.occurrenceLoop i) =
      (fun z => OnePoint.some (cht w n z)) '' {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop j)}

variable {w : Smp} {n : ℕ} {c : S05.PinchDisk S05.D}

/-- The field of the disk in the chart of the piece. -/
theorem Fits.unit (h : Fits w n c) : chg 2 dWin (cht w n) (unitChart w.1.1.1.1) = shift (unitChart (dsk w n).1.1) (Real.log c.perimeter) := by
  have h1 := h.cut.2.2.1
  rw [← P484.unitChart_cut h.conf, ← h1]
  have e : (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1).1 = shift (dsk w n).1.1 (Real.log c.perimeter) := by
    show shift _ (Real.log (c.perimeter ^ 2) / 2) = _
    congr 1; rw [Real.log_pow]; push_cast; ring
  rw [e]
  exact P65.chg_shift 2 P189.conf_logUncayley _ _

theorem KidOK.mass_one (h : KidOK w n) : P484.mass (unitChart (dsk w n).1.1) = 1 := by
  rw [← P484.reading_mass h.read, ← h.form, h.len.2.1]; simp

/-- The length of the boundary of a positive piece. -/
theorem length_pos (h : Fits w n c) (hk : KidOK w n) {η : ST3.Loop}
    (e : ST3.loopInterior η = (fun z => OnePoint.some (cht w n z)) '' Metric.ball 0 1) : cutLength w.1.1.1 η = c.perimeter := by
  rw [P484.cutLength_eq _ h.conf e.symm, h.unit, P487.mass_shift, hk.mass_one, mul_one, Real.exp_log h.per]

/-- The length of a loop inside of a piece. -/
theorem length_kid (h : Fits w n c) (hk : KidOK w n) (j : ST3.Occurrence (nst (fld w n))) {η : ST3.Loop}
    (e : ST3.loopInterior η = (fun z => OnePoint.some (cht w n z)) '' {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop j)}) :
    cutLength w.1.1.1 η = c.perimeter * cutLength (dsk w n).1 (ST3.occurrenceLoop j) := by
  have hs := hk.loops.1 j
  have hb := hk.ball j
  obtain ⟨m, hm⟩ := P484.exists_chartOk hs hb
  obtain ⟨hi, -⟩ := P484.inside_ball hs hb
  set ψ := P484.chartMap m (ST3.occurrenceLoop j)
  have cψ : MoT.Conf ψ dWin dWin := P484.chartMap_conf m _
  have hψ : (fun z => (OnePoint.some (ψ z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior (ST3.occurrenceLoop j) := by
    have e0 : ψ = S05M2.rmap (P39.complementWindow (ST3.occurrenceLoop j)) (TopologicalSpace.denseSeq ℂ m) := ite_eq_left hm
    rw [e0, ← P39.inside_eq_loopInterior hs hi,
      ← (P39.interiorMap_spec (P39.planeTrace_jordan hs hi) hm.1).1.2.image_eq, image_image]
  have hc : (fun z => (OnePoint.some ((cht w n ∘ ψ) z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior η := by
    rw [e, ← hψ]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨ψ z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, e'⟩, rfl⟩
      obtain rfl := OnePoint.coe_injective e'
      exact ⟨z, hz, rfl⟩
  rw [P484.cutLength_eq _ (h.conf.comp cψ) hc, P484.cutLength_eq _ cψ hψ, ← chg_comp 2 h.conf cψ, h.unit, P65.chg_shift 2 cψ,
    P487.mass_shift, Real.exp_log h.per]

theorem inner_off (a : ST3.Loop) {z : ST3.Sphere} (h : z ∈ a.trace) : z ∉ ST3.loopInterior a := fun h' => h' (Or.inl h)

/-- **`LoopsSplit`**, on one sample. -/
theorem loops_split (hF : ∀ n c, pc w n = some c → Fits w n c) (hK : ∀ n, KidOK w n) (hS : (nst w.1.2.2).IsSimpleDisjoint) (hL : Loops w)
    (hD : ∀ n m, n ≠ m → (pc w n).isSome → (pc w m).isSome → Disjoint (cht w n '' Metric.ball 0 1) (cht w m '' Metric.ball 0 1)) :
    LoopsSplit (step w) := by
  have pt : Function.Injective (OnePoint.some : ℂ → ST3.Sphere) := OnePoint.coe_injective
  have hB : ∀ (n : ℕ) (j : ST3.Occurrence (nst (fld w n))), {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop j).trace} ⊆ Metric.ball 0 1 := by
    intro n j z hz
    obtain ⟨y, hy, e⟩ := (hK n).ball j hz
    rwa [← pt e]
  have hne : ∀ (n : ℕ) (j : ST3.Occurrence (nst (fld w n))), {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop j).trace}.Nonempty := by
    intro n j
    obtain ⟨x, hx⟩ := P170.trace_nonempty (ST3.occurrenceLoop j)
    obtain ⟨y, hy, rfl⟩ := (hK n).ball j hx
    exact ⟨y, hx⟩
  -- the loop with this trace is unique
  have uq : ∀ i i' : ST3.Occurrence (nst w.1.2.2), (ST3.occurrenceLoop i).trace = (ST3.occurrenceLoop i').trace → i = i' := by
    intro i i' e
    by_contra h
    obtain ⟨x, hx⟩ := P170.trace_nonempty (ST3.occurrenceLoop i)
    exact disjoint_left.1 (hS.2 i i' h) hx (e ▸ hx)
  let A := {n : ℕ // ∃ c, pc w n = some c ∧ c.positive = true}
  let B := Σ n : {n : ℕ // (pc w n).isSome}, ST3.Occurrence (nst (fld w n.val))
  let R : A ⊕ B → ST3.Occurrence (nst w.1.2.2) → Prop := fun p i => match p with
    | .inl n => (∀ c, pc w n.1 = some c → (ST3.occurrenceLoop i).trace = OnePoint.some '' (c.image '' Icc 0 c.perimeter)) ∧
        ST3.loopInterior (ST3.occurrenceLoop i) = (fun z => OnePoint.some (cht w n.1 z)) '' Metric.ball 0 1
    | .inr ⟨n, j⟩ => (ST3.occurrenceLoop i).trace = (fun z => OnePoint.some (cht w n.1 z)) '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop j).trace} ∧
        ST3.loopInterior (ST3.occurrenceLoop i) =
          (fun z => OnePoint.some (cht w n.1 z)) '' {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop j)}
  have hR : ∀ p, ∃ i, R p i := by
    rintro (⟨n, c, hc, hp⟩ | ⟨⟨n, hn⟩, j⟩)
    · obtain ⟨i, h1, h2⟩ := hL.pos n c hc hp
      refine ⟨i, fun c' hc' => ?_, h2⟩
      obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
      exact h1
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨i, h1, h2⟩ := hL.kid n c hc j
      exact ⟨i, h1, h2⟩
  choose F hF' using hR
  have hsm : ∀ n : A, (pc w n.1).isSome := fun n => by obtain ⟨c, hc, -⟩ := n.2; rw [hc]; rfl
  -- a loop in one piece is not in another one
  have sep : ∀ n m : ℕ, (pc w n).isSome → (pc w m).isSome → ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      (OnePoint.some (cht w n z) : ST3.Sphere) = OnePoint.some (cht w m y) → n = m := by
    intro n m hn hm z hz y hy e
    by_contra h
    exact disjoint_left.1 (hD n m h hn hm) (mem_image_of_mem _ hz) (by rw [pt e]; exact mem_image_of_mem _ hy)
  have inj : ∀ n, (pc w n).isSome → InjOn (cht w n) (Metric.ball 0 1) := fun n hn => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
    have := (hF n c hc).conf.inj; rwa [P189.points_disk] at this
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have mix : ∀ (n : A) (m : {n : ℕ // (pc w n).isSome}) (j : ST3.Occurrence (nst (fld w m.1))), F (.inl n) ≠ F (.inr ⟨m, j⟩) := by
    intro n m j e
    have h1 := (hF' (.inl n)).2
    have h2 := (hF' (.inr ⟨m, j⟩))
    rw [← e] at h2
    obtain ⟨z, hz⟩ := hne m.1 j
    have hzb := hB m.1 j hz
    -- the trace point is in the image of the ball of the piece `m`, which is the piece `n`
    have h3 : (fun z => (OnePoint.some (cht w n.1 z) : ST3.Sphere)) '' Metric.ball 0 1 =
        (fun z => OnePoint.some (cht w m.1 z)) '' {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop j)} := h1.symm.trans h2.2
    have hib : {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop j)} ⊆ Metric.ball 0 1 := by
      intro y hy
      obtain ⟨g1, g2⟩ := P484.inside_ball ((hK m.1).loops.1 j) ((hK m.1).ball j)
      have hy' : OnePoint.some y ∈ ST3.loopInterior (ST3.occurrenceLoop j) := hy
      rw [← P39.inside_eq_loopInterior ((hK m.1).loops.1 j) g1] at hy'
      obtain ⟨x, hx, e⟩ := hy'
      rw [← pt e]; exact g2 hx
    obtain ⟨y, hy, ey⟩ : (OnePoint.some (cht w n.1 0) : ST3.Sphere) ∈ (fun z => OnePoint.some (cht w m.1 z)) ''
        {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop j)} := h3 ▸ ⟨0, z0, rfl⟩
    have hnm : n.1 = m.1 := sep n.1 m.1 (hsm n) m.2 0 z0 y (hib hy) ey.symm
    rw [hnm] at h3
    obtain ⟨x, hx, ex⟩ : (OnePoint.some (cht w m.1 z) : ST3.Sphere) ∈ (fun z => OnePoint.some (cht w m.1 z)) ''
        {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop j)} := h3 ▸ ⟨z, hzb, rfl⟩
    have := inj m.1 m.2 (hib hx) hzb (pt ex)
    subst this
    exact inner_off _ hz hx
  have hFi : Function.Injective F := by
    rintro (n | ⟨n, j⟩) (m | ⟨m, k⟩) e
    · have h1 := (hF' (.inl n)).2
      have h2 := (hF' (.inl m)).2
      rw [e] at h1
      obtain ⟨y, hy, ey⟩ : (OnePoint.some (cht w n.1 0) : ST3.Sphere) ∈ (fun z => OnePoint.some (cht w m.1 z)) '' Metric.ball 0 1 :=
        (h1.symm.trans h2) ▸ ⟨0, z0, rfl⟩
      exact congrArg _ (Subtype.ext (sep n.1 m.1 (hsm n) (hsm m) 0 z0 y hy ey.symm))
    · exact absurd e (mix _ _ _)
    · exact absurd e.symm (mix _ _ _)
    · have h1 := (hF' (.inr ⟨n, j⟩)).1
      have h2 := (hF' (.inr ⟨m, k⟩)).1
      rw [e] at h1
      obtain ⟨z, hz⟩ := hne n.1 j
      have h3 := h1.symm.trans h2
      obtain ⟨y, hy, ey⟩ : (OnePoint.some (cht w n.1 z) : ST3.Sphere) ∈ (fun z => OnePoint.some (cht w m.1 z)) ''
        {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop k).trace} := h3 ▸ ⟨z, hz, rfl⟩
      have hnm : n = m := Subtype.ext (sep n.1 m.1 n.2 m.2 z (hB _ _ hz) y (hB _ _ hy) ey.symm)
      subst hnm
      have hzy := inj n.1 n.2 (hB _ _ hy) (hB _ _ hz) (pt ey)
      subst hzy
      by_cases hjk : j = k
      · rw [hjk]
      · exact absurd hy (disjoint_left.1 ((hK n.1).loops.2 j k hjk) hz)
  have hFs : Function.Surjective F := by
    intro i
    rcases hL.all i with ⟨n, c, hc, hp, e⟩ | ⟨n, c, hc, j, e⟩
    · exact ⟨.inl ⟨n, c, hc, hp⟩, uq _ _ (((hF' (.inl ⟨n, c, hc, hp⟩)).1 c hc).trans e.symm)⟩
    · have hn : (pc w n).isSome := by rw [hc]; rfl
      exact ⟨.inr ⟨⟨n, hn⟩, j⟩, uq _ _ ((hF' (.inr ⟨⟨n, hn⟩, j⟩)).1.trans e.symm)⟩
  refine ⟨Equiv.ofBijective F ⟨hFi, hFs⟩, fun n c hc => ?_, fun n j c hc => ?_⟩
  · have h := hF' (.inl n)
    exact ⟨h.1 c hc, length_pos (hF _ c hc) (hK _) h.2⟩
  · have h := hF' (.inr ⟨n, j⟩)
    refine ⟨h.1.trans (image_congr fun z hz => ?_), length_kid (hF _ c hc) (hK _) j h.2⟩
    show OnePoint.some _ = OnePoint.some _
    rw [step_map (hF _ c hc).cont (Metric.ball_subset_closedBall (hB _ _ hz))]

end CriticalFK.P650
