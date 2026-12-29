import CriticalFK.P938Chart
import CriticalFK.P938Loops
import CriticalFK.P792
import CriticalFK.P613Exterior
import CriticalFK.P601Basic
import CriticalFK.P91Marking
import CriticalFK.P91Unif

/-! P938, 4: the cut of the sphere at a loop and a root is a Borel function. The outside is read as the inside of the inverted loop. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P938
open S49 ST3 P615 P792

local instance : PolishSpace Loop := loop_polish
local instance : PolishSpace LoopCollection := collection_polish

/-! ## Charts for all parameters -/

theorem root_mem {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ} (ha : RingChart r U K p a) : p ∈ K := by
  rw [← ha.edge, ← ha.root]
  exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)

/-- The chart, replaced by the identity where there is none. -/
def safe (x : Loop × ℂ) (z : ℂ) : ℂ := if x ∈ dom then ext (chartOf x) z else z

theorem safe_eq {x : Loop × ℂ} (h : x ∈ dom) : safe x = ext (chartOf x) := funext fun _ => ite_eq_left h

theorem measurable_safe (z : ℂ) : Measurable fun x => safe x z :=
  Measurable.ite measurableSet_dom ((measurable_ext z).comp measurable_chartOf) measurable_const

theorem safe_conf (x : Loop × ℂ) : Conf (safe x) pWin deletedPlane := by
  by_cases h : x ∈ dom
  · rw [safe_eq h]
    obtain ⟨L, p⟩ := x
    have hr := graph_ring (chartOf_mem h)
    refine ⟨?_, ?_, fun z hz => MoT.S08K.mem_del.2 ?_⟩
    · rw [points_ringWin]; exact hr.hol
    · rw [points_ringWin]; exact hr.inj.mono subset_union_left
    · rw [points_ringWin] at hz
      have : ext (chartOf (L, p)) z ∈ connectedComponentIn (flat L.trace)ᶜ 0 \ {0} := hr.image ▸ mem_image_of_mem _ hz
      exact this.2
  · have : safe x = fun z => z := funext fun _ => ite_eq_right h
    rw [this]
    refine ⟨differentiableOn_id, injOn_id _, fun z hz => MoT.S08K.mem_del.2 ?_⟩
    rw [points_ringWin] at hz
    exact norm_pos_iff.1 hz.1

theorem id_conf (n : ℕ) : Conf id (ringWin (radius n)) pWin := ⟨differentiableOn_id, injOn_id _, P617.ring_le_pWin n⟩

theorem out_conf (x : Loop × ℂ) (n : ℕ) : Conf (fun z => (safe x z)⁻¹) (ringWin (radius n)) deletedPlane :=
  ((conf_inv.comp (safe_conf x)).comp (id_conf n) : Conf ((S49.inv ∘ safe x) ∘ id) _ _)

/-! ## The cut -/

abbrev Pt := ((CField × LoopCollection) × Loop) × ℂ

def inPart (q : Pt) : Core := (chg 2 pWin (safe (q.1.2, q.2)) q.1.1.1, Lp.loopsOf (q.1.1.2, q.1.2, chartOf (q.1.2, q.2)))
/-- Loop and root after the inversion. -/
def far (q : Pt) : Loop × ℂ := (flipLoop q.1.2, q.2⁻¹)
def farField (n : ℕ) (q : CField × (Loop × ℂ)) : Fld (ringWin (radius n)) := chg 2 (ringWin (radius n)) (fun z => (safe q.2 z)⁻¹) q.1
def outField (q : Pt) (n : ℕ) : Fld (ringWin (radius n)) := farField n (q.1.1.1, far q)
def outLoops (q : Pt) : LoopCollection := Lp.loopsOf (P617.flipLoops q.1.1.2, flipLoop q.1.2, chartOf (far q))
def outPart (q : Pt) : Rim := (0, outField q, outLoops q)
def cut (q : Pt) : Rim × Core := (outPart q, inPart q)

theorem measurable_far : Measurable far := (measurable_flipLoop.comp measurable_fst.snd).prodMk measurable_snd.inv

theorem measurable_inField : Measurable fun q : CField × (Loop × ℂ) => chg 2 pWin (safe q.2) q.1 :=
  MoT.S05M6.measurable_chg_family (U := deletedPlane) (V := pWin) (F := safe) 2 safe_conf fun z _ => measurable_safe z

theorem measurable_inPart : Measurable inPart := by
  have m : Measurable fun q : Pt => (q.1.2, q.2) := measurable_fst.snd.prodMk measurable_snd
  have m1 : Measurable fun q : Pt => (q.1.1.1, (q.1.2, q.2)) := measurable_fst.fst.fst.prodMk m
  have m2 : Measurable fun q : Pt => (q.1.1.2, q.1.2, chartOf (q.1.2, q.2)) :=
    measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk (measurable_chartOf.comp m))
  refine Measurable.prodMk ?_ ?_
  · exact measurable_inField.comp m1
  · exact Lp.measurable_loopsOf.comp m2

theorem measurable_farField (n : ℕ) : Measurable (farField n) :=
  MoT.S05M6.measurable_chg_family (U := deletedPlane) (V := ringWin (radius n)) (F := fun x z => (safe x z)⁻¹) 2 (fun x => out_conf x n)
    fun z _ => (measurable_safe z).inv

theorem measurable_farPair : Measurable fun q : Pt => (q.1.1.1, far q) := measurable_fst.fst.fst.prodMk measurable_far

theorem measurable_outField_at (n : ℕ) : Measurable fun q : Pt => outField q n := (measurable_farField n).comp measurable_farPair

theorem measurable_outField : Measurable outField := Measurable.of_eval measurable_outField_at

theorem measurable_outLoops : Measurable outLoops := by
  have m1 : Measurable fun q : Pt => P617.flipLoops q.1.1.2 := measurable_flipLoops.comp measurable_fst.fst.snd
  have m2 : Measurable fun q : Pt => flipLoop q.1.2 := measurable_flipLoop.comp measurable_fst.snd
  have m3 : Measurable fun q : Pt => chartOf (far q) := measurable_chartOf.comp measurable_far
  exact Lp.measurable_loopsOf.comp (m1.prodMk (m2.prodMk m3))

theorem measurable_outPart : Measurable outPart := measurable_const.prodMk (measurable_outField.prodMk measurable_outLoops)

theorem measurable_cut : Measurable cut := measurable_outPart.prodMk measurable_inPart

/-- Loops outside `L` are loops inside the inverted `L`. -/
theorem loops_flip {Γ Δ : LoopCollection} {U V : Set ℂ} {a c : ℂ → ℂ} (hU0 : (0 : ℂ) ∉ U) (hV0 : (0 : ℂ) ∉ V)
    (hUV : (fun z : ℂ => z⁻¹) ⁻¹' V = U) (ha : MapsTo a (ring 0) U) (hc : EqOn c (fun z => (a z)⁻¹) (ring 0))
    (h : LoopsThrough a (ring 0) (pt '' U) Γ Δ) : LoopsThrough c (ring 0) (pt '' V) (P617.flipLoops Γ) Δ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := mapCollection_spec ih Γ
  have hV : ih ⁻¹' (pt '' V) = pt '' U := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine iff_of_false ?_ ?_
      · change ih pole ∉ pt '' V
        rw [ih_pole]; rintro ⟨w, hw, e⟩
        exact hV0 (OnePoint.coe_injective e ▸ hw)
      · rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e
    | coe z =>
      change ih (pt z) ∈ pt '' V ↔ pt z ∈ pt '' U
      by_cases hz : z = 0
      · subst hz
        refine iff_of_false ?_ ?_
        · rw [ih_zero]; rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e
        · rintro ⟨w, hw, e⟩; exact hU0 (OnePoint.coe_injective e ▸ hw)
      · rw [ih_pt hz, ← hUV]
        exact (OnePoint.coe_injective.mem_set_image (s := V) (a := z⁻¹)).trans
          (OnePoint.coe_injective.mem_set_image (s := (fun z : ℂ => z⁻¹) ⁻¹' V) (a := z)).symm
  have hi : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' U ↔ (occurrenceLoop (f i)).trace ⊆ pt '' V := fun i => by
    rw [hf i, P38.loop_map_trace, image_subset_iff, hV]
  refine ⟨e.trans (f.subtypeEquiv hi), fun j => ⟨(he j).1, (he j).2.1, ?_⟩⟩
  change (occurrenceLoop (f (e j).1)).trace = _
  rw [hf, P38.loop_map_trace, (he j).2.2, image_image]
  refine image_congr fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := (he j).2.1 hx
  change ih (pt (a z)) = pt (c z)
  rw [hc hz, ih_pt fun h0 => hU0 (h0 ▸ ha hz)]

/-- **The cut is read by the Borel function.** -/
theorem cut_eq {h : CField} {Γ : LoopCollection} {L : Loop} {p : ℂ} {O : Rim} {I : Core} (hΓ : Γ.IsSimpleDisjoint)
    (H : LoopHole deletedPlane pole h Γ L p O I) : cut (((h, Γ), L), p) = (O, I) := by
  have hp := valid_pole H
  have hs := H.simple
  have h0 := H.around
  have hz := zero_notMem h0
  refine Prod.ext ?_ ?_
  · -- outside
    obtain ⟨a, ha, -, hf, hl, -⟩ := H.outer
    have hpL : p ∈ flat L.trace := root_mem ha
    have hq0 := (P613.inverse_edge_sphere hs hp h0 ha).1
    obtain ⟨q, f, Δ⟩ := O
    change ‖q‖ = 0 at hq0
    obtain rfl : q = 0 := norm_eq_zero.1 hq0
    change f = rimFields a 0 h at hf
    change RingChart ‖(0 : ℂ)‖ _ _ p a at ha
    change LoopsThrough a (ring ‖(0 : ℂ)‖) _ Γ Δ at hl
    rw [norm_zero] at ha hl
    have hs' : (flipLoop L).IsSimple := P38.loop_map_simple ih hs
    have h0' : S08.surroundsZero (flipLoop L) := surrounds_flip h0 hp
    have hp' : pole ∉ (flipLoop L).trace := by rw [← ih_zero, mem_flip]; exact hz
    have hU : (0 : ℂ) ∉ outside deletedPlane L := fun hh => MoT.S08K.mem_del.1 hh.1 rfl
    have hin := inside_flip hs hp h0
    have hg := P613.ringChart_inv ha hU hz
    have e1 : (fun z : ℂ => z⁻¹) ⁻¹' outside deletedPlane L = inside (flipLoop L) := by
      rw [← hin]; ext z; simp only [mem_preimage, inv_inv]
    have e2 : (fun z : ℂ => z⁻¹) ⁻¹' flat L.trace = flat (flipLoop L).trace := by
      rw [← trace_flip hp hz]; ext z; simp only [mem_preimage, inv_inv]
    rw [e1, e2] at hg
    have hpL' := root_mem hg
    have hd := mem_dom hs' hp' h0' hpL'
    have hE : EqOn (ext (chartOf (flipLoop L, p⁻¹))) (fun z => (a z)⁻¹) (ring 0) :=
      (P612.inner_chart_unique hs' hp' h0' (chart_inner hs' hp' h0' hpL') hg).mono subset_union_left
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (fun n => chg 2 (ringWin (radius n)) (fun z => (safe (flipLoop L, p⁻¹) z)⁻¹) h) = f
      rw [hf]
      funext n
      rw [rimFields, ite_eq_left (by rw [norm_zero]; exact (radius_mem n).1)]
      apply S03S2.chg_congr'
      intro z hz
      rw [points_ringWin] at hz
      change (safe (flipLoop L, p⁻¹) z)⁻¹ = a z
      rw [safe_eq hd, hE ⟨(radius_mem n).1.trans_lt hz.1, hz.2⟩, inv_inv]
    · exact Lp.loopsOf_eq (chartOf_mem hd).1 (P38.mapCollection_simple_disjoint ih hΓ).1
        (loops_flip hU (fun hh => hh.2 rfl) hin (fun z hz => ha.image ▸ mem_image_of_mem a hz) hE hl)
  · -- inside
    obtain ⟨b, hb, hf, hl, -⟩ := H.inner
    have hpL : p ∈ flat L.trace := root_mem hb
    have hd := mem_dom hs hp h0 hpL
    have hE : EqOn b (ext (chartOf (L, p))) (ring 0) :=
      (P612.inner_chart_unique hs hp h0 hb (chart_inner hs hp h0 hpL)).mono subset_union_left
    refine Prod.ext ?_ ?_
    · change chg 2 pWin (safe (L, p)) h = I.1
      rw [hf, safe_eq hd]
      apply S03S2.chg_congr'
      rw [points_ringWin]
      exact hE.symm
    · exact Lp.loopsOf_eq (chartOf_mem hd).1 hΓ.1 (P612.loopsBy_congr (P612.atInfinity_eqOn hE) hl)

/-! ## The points of the loop -/

def clamp : C(ℂ, Kc) := Lp.fold.comp Lp.ptC
theorem clamp_of {z : ℂ} (hz : z ∈ Kc) : clamp z = ⟨z, hz⟩ := Lp.fold_pt ⟨z, hz⟩

/-- The point at the fraction `t` of the length from the root. -/
def posOf (q : Pt × ℝ) : ℂ :=
  chartOf (q.1.1.2, q.1.2) (clamp (S04.boundaryLabel (S04.finiteVersion (circleLen 2 (inPart q.1).1) : Measure ℂ) 1 q.2))

theorem measurable_posOf : Measurable posOf := by
  have m1 : Measurable fun q : Pt × ℝ => chartOf (q.1.1.2, q.1.2) :=
    measurable_chartOf.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)
  have m2 : Measurable fun q : Pt × ℝ => S04.boundaryLabel (S04.finiteVersion (circleLen 2 (inPart q.1).1) : Measure ℂ) 1 q.2 :=
    P91.measurable_label.comp ((P91.measurable_finiteVersion.comp
      (P601.measurable_circleLen.comp (measurable_inPart.fst.comp measurable_fst))).prodMk (measurable_const.prodMk measurable_snd))
  have m3 : Measurable fun w : Cmap × Kc => w.1 w.2 := ContinuousEval.continuous_eval.measurable
  exact m3.comp (m1.prodMk (clamp.continuous.measurable.comp m2))

theorem posOf_eq {h : CField} {Γ : LoopCollection} {L : Loop} {p : ℂ} {O : Rim} {I : Core} (hΓ : Γ.IsSimpleDisjoint)
    (H : LoopHole deletedPlane pole h Γ L p O I) {b : ℂ → ℂ} (hb : RingChart 0 (inside L) (flat L.trace) p b) (t : ℝ) :
    posOf ((((h, Γ), L), p), t) = b (label 2 I.1 t) ∧ b (label 2 I.1 t) ∈ flat L.trace := by
  have hp := valid_pole H
  have hpL : p ∈ flat L.trace := root_mem hb
  have hI : inPart (((h, Γ), L), p) = I := congrArg Prod.snd (cut_eq hΓ H)
  have hm : label 2 I.1 t ∈ S04.boundaryCircle := P91.label_mem _ (by show ‖(1 : ℂ)‖ = 1; simp) t
  have hmK : label 2 I.1 t ∈ Kc := mem_closedBall_zero_iff.2 (show ‖label 2 I.1 t‖ = 1 from hm).le
  have : IsFiniteMeasure (circleLen 2 I.1) := ⟨H.finite.1.2.1⟩
  refine ⟨?_, hb.edge ▸ mem_image_of_mem b hm⟩
  rw [P612.inner_chart_unique H.simple hp H.around hb (chart_inner H.simple hp H.around hpL) (Or.inr hm), ext_of _ hmK]
  change chartOf (L, p) (clamp (S04.boundaryLabel (S04.finiteVersion (circleLen 2 (inPart (((h, Γ), L), p)).1) : Measure ℂ) 1 t)) = _
  rw [hI, P91.finiteVersion_coe]
  exact congrArg _ (clamp_of hmK)

end CriticalFK.P938
