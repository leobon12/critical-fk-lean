import CriticalFK.P552PlanDefs
import CriticalFK.P502Observations
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! P1314: a finite path decoder on placed raw flags, and its measurability.
A code is a starting address and a list of pairs of addresses; every pair is
the two half edges of one primal edge. All gluings are read from the positions
of the placed flags, so nothing is asked about the piece of a flag. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1314
open I01

/-- Piece of the block, side of the piece, which of the two flags. -/
abbrev Addr := ℕ × ℕ × Bool
abbrev Raw := ℕ → PieceRaw
abbrev Code := Addr × List (Addr × Addr)

def pres (R : Raw) (a : Addr) : Prop := ((R a.1).2.1 a.2.1).1 = true

def pos (R : Raw) (a : Addr) (t : ℝ) : ST1.Sphere :=
  (R a.1).2.2 a.2.1 a.2.2 (edgeTriangle t)

def edge (R : Raw) (e : Addr × Addr) (t : ℝ) : ST1.Sphere :=
  if t ≤ 1/2 then pos R e.1 (2*t) else pos R e.2 (2-2*t)

def fl (s : Code) (i : ℕ) : Addr × Addr :=
  (s.2[i]?).getD ((s.2.getLast?).map Prod.swap |>.getD (s.1,s.1))

def curve (R : Raw) (s : Code) (t : ℝ) : ST1.Sphere :=
  if s.2.isEmpty ∨ t ≤ 0 then edge R (fl s 0) 0
  else if 1 ≤ t then edge R (fl s s.2.length) 0
  else edge R (fl s ⌊t * s.2.length⌋₊) (t * s.2.length - ⌊t * s.2.length⌋₊)

/-- The two halves meet at the midpoint and are different; consecutive edges
meet at a vertex. -/
def Good (R : Raw) (s : Code) : Prop :=
  pres R s.1 ∧
  (∀ e ∈ s.2, pres R e.1 ∧ pres R e.2 ∧ pos R e.1 1 = pos R e.2 1 ∧
    ¬ pos R e.1 (1/2) = pos R e.2 (1/2)) ∧
  ∀ i, i < s.2.length → pos R (fl s i).2 0 = pos R (fl s (i+1)).1 0

theorem pos_measurable (a : Addr) (t : ℝ) : Measurable fun R : Raw => pos R a t := by
  have h1 : Measurable fun R : Raw => (R a.1).2.2 :=
    (measurable_snd.comp measurable_snd).comp (measurable_pi_apply a.1)
  exact (measurable_pi_apply (edgeTriangle t)).comp ((measurable_pi_apply a.2.2).comp
    ((measurable_pi_apply a.2.1).comp h1))

theorem pres_measurable (a : Addr) : MeasurableSet {R : Raw | pres R a} := by
  have h1 : Measurable fun R : Raw => (R a.1).2.1 :=
    (measurable_fst.comp measurable_snd).comp (measurable_pi_apply a.1)
  have h2 : Measurable fun R : Raw => ((R a.1).2.1 a.2.1).1 :=
    measurable_fst.comp ((measurable_pi_apply a.2.1).comp h1)
  exact h2 (measurableSet_singleton true)

theorem edge_measurable (e : Addr × Addr) (t : ℝ) : Measurable fun R : Raw => edge R e t := by
  unfold edge
  split_ifs
  · exact pos_measurable _ _
  · exact pos_measurable _ _

theorem curve_measurable (s : Code) (t : ℝ) : Measurable fun R : Raw => curve R s t := by
  unfold curve
  split_ifs <;> exact edge_measurable _ _

theorem eq_measurable (a b : Addr) (t u : ℝ) :
    MeasurableSet {R : Raw | pos R a t = pos R b u} :=
  measurableSet_eq_fun (pos_measurable a t) (pos_measurable b u)

theorem good_measurable (s : Code) : MeasurableSet {R : Raw | Good R s} := by
  unfold Good
  refine (pres_measurable _).inter (MeasurableSet.inter ?_ ?_)
  · have : {R : Raw | ∀ e ∈ s.2, pres R e.1 ∧ pres R e.2 ∧ pos R e.1 1 = pos R e.2 1 ∧
        ¬ pos R e.1 (1/2) = pos R e.2 (1/2)} = ⋂ e : Addr × Addr, ⋂ _ : e ∈ s.2,
        {R : Raw | pres R e.1 ∧ pres R e.2 ∧ pos R e.1 1 = pos R e.2 1 ∧
        ¬ pos R e.1 (1/2) = pos R e.2 (1/2)} := by
      ext R; simp
    change MeasurableSet {R : Raw | ∀ e ∈ s.2, _}
    rw [this]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
      (pres_measurable _).inter ((pres_measurable _).inter
        ((eq_measurable _ _ _ _).inter (eq_measurable _ _ _ _).compl))
  · have : {R : Raw | ∀ i, i < s.2.length → pos R (fl s i).2 0 = pos R (fl s (i+1)).1 0} =
        ⋂ i : ℕ, ⋂ _ : i < s.2.length,
          {R : Raw | pos R (fl s i).2 0 = pos R (fl s (i+1)).1 0} := by
      ext R; simp
    change MeasurableSet {R : Raw | ∀ i, i < s.2.length → _}
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => eq_measurable _ _ _ _

/-! ### Acceptance is read at rational times -/

def clamp : C(ℝ, unitInterval) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩

def trace (p : C(unitInterval, ST1.Sphere)) : ℚ → ST1.Sphere := fun q => p (clamp (q : ℝ))

theorem trace_continuous : Continuous trace :=
  continuous_pi fun _ => continuous_eval_const _

theorem trace_injective : Function.Injective trace := by
  intro p p' h
  have hd : DenseRange fun q : ℚ => clamp (q : ℝ) :=
    (projIcc_surjective (zero_le_one' ℝ)).denseRange.comp Rat.denseRange_cast clamp.continuous
  exact ContinuousMap.coe_injective (hd.equalizer p.continuous p'.continuous h)

def accepted (t : S12.BufferedTest ST1.Sphere) : Set (C(unitInterval, ST1.Sphere)) :=
  {p | t.Reads (p.comp clamp)}

instance : MeasurableSpace C(unitInterval, ST1.Sphere) := borel _
instance : BorelSpace C(unitInterval, ST1.Sphere) := ⟨rfl⟩

theorem accepted_measurable (q k : ℕ) : MeasurableSet (accepted (tests q k)) := by
  let _ : MeasurableSpace C(ℝ, ST1.Sphere) := borel _
  have : BorelSpace C(ℝ, ST1.Sphere) := ⟨rfl⟩
  exact (ContinuousMap.continuous_precomp clamp).measurable (P502.reads_measurableSet q k)

theorem trace_image_measurable (q k : ℕ) :
    MeasurableSet (trace '' accepted (tests q k)) :=
  (accepted_measurable q k).image_of_continuousOn_injOn
    trace_continuous.continuousOn trace_injective.injOn

theorem accepts_congr {X : Type*} (t : S12.BufferedTest X) {p p' : ℝ → X}
    (h : EqOn p p' (Icc 0 1)) (hp : t.Accepts p) : t.Accepts p' := by
  obtain ⟨v, hv, h1, h2, h3⟩ := hp
  refine ⟨v, hv, fun i => ⟨(h1 i).1, h (h1 i).1 ▸ (h1 i).2⟩, h.image_eq ▸ h2, fun q hq =>
    ⟨(h3 q hq).1, ?_⟩⟩
  have hs : EqOn p p' (Icc (v q.1) (v q.2.1)) :=
    h.mono (Icc_subset_Icc (h1 _).1.1 (h1 _).1.2)
  exact hs.image_eq ▸ (h3 q hq).2

theorem reads_congr {X : Type*} [TopologicalSpace X] (t : S12.BufferedTest X) {p p' : ℝ → X}
    (h : EqOn p p' (Icc 0 1)) (hp : t.Reads p) : t.Reads p' :=
  P546.reads_congr h (accepts_congr t h hp.1) hp

/-- For a continuous curve the rational trace decides acceptance. -/
theorem trace_mem_iff (q k : ℕ) (p : ℝ → ST1.Sphere) (hp : Continuous p) :
    (fun r : ℚ => p (clamp (r : ℝ))) ∈ trace '' accepted (tests q k) ↔
      (tests q k).Reads p := by
  let P : C(unitInterval, ST1.Sphere) := ⟨fun x => p x, hp.comp continuous_subtype_val⟩
  have hP : (fun r : ℚ => p (clamp (r : ℝ))) = trace P := rfl
  have he : EqOn (P.comp clamp) p (Icc 0 1) := by
    intro x hx
    change p (projIcc 0 1 zero_le_one x) = p x
    rw [projIcc_of_mem _ hx]
  rw [hP, trace_injective.mem_set_image]
  exact ⟨reads_congr _ he, reads_congr _ he.symm⟩

def Admitted (q k : ℕ) (R : Raw) (s : Code) : Prop :=
  Good R s ∧ (fun r : ℚ => curve R s (clamp (r : ℝ))) ∈ trace '' accepted (tests q k)

theorem admitted_measurable (q k : ℕ) (s : Code) : MeasurableSet {R | Admitted q k R s} :=
  (good_measurable s).inter
    ((trace_image_measurable q k).preimage (Measurable.of_eval fun _ => curve_measurable s _))

/-- The decoder: least number of edges of an admitted raw path. -/
def rawCost (q k : ℕ) (R : Raw) : ℝ≥0∞ :=
  ⨅ s : Code, ⨅ _ : Admitted q k R s, (s.2.length : ℝ≥0∞)

theorem rawCost_measurable (q k : ℕ) : Measurable (rawCost q k) :=
  Measurable.iInf fun s => P502.measurable_iInf_prop (admitted_measurable q k s) measurable_const

def decoder (c : FiniteChartCode) (K : Fin c.blocks → Set ST1.Sphere) : P552.Decoder c :=
  fun x b k =>
    if closure (tests k.unpair.1 k.unpair.2.unpair.1).confinement ⊆ K b then
      rawCost k.unpair.1 k.unpair.2.unpair.1 (x.1 b).2 else 0

theorem decoder_measurable (c : FiniteChartCode) (K : Fin c.blocks → Set ST1.Sphere) :
    Measurable (decoder c K) := by
  apply Measurable.of_eval
  intro b
  apply Measurable.of_eval
  intro k
  unfold decoder
  split_ifs
  · exact (rawCost_measurable _ _).comp
      (measurable_snd.comp ((measurable_pi_apply b).comp measurable_fst))
  · exact measurable_const

end CriticalFK.P1314
