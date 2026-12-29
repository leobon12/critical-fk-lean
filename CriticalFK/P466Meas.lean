import CriticalFK.P466Smp
import CriticalFK.P466Spn
import CriticalFK.P466Fibre

/-!
# The rest of the exploration depends measurably on the sample
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10
open S07 (SignedRecord signedStopPast geometricMarks)
open S05 (parentTrace Geometry rationalTime componentChart)
open P110 (Mo Mi)

theorem spn_meas {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Geometry} {u v : Ω → ℝ≥0} (hg : Measurable g) (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {ω | Spn (g ω) (u ω) (v ω)} := by
  have e : {ω | Spn (g ω) (u ω) (v ω)} = ⋃ j, {ω | P106.has j (g ω)} ∩ {ω | (P106.ends j (g ω)).1 < u ω} ∩ {ω | v ω < (P106.ends j (g ω)).2} := by
    ext ω
    simp only [Spn, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine exists_congr fun j => ⟨?_, ?_⟩
    · rintro ⟨a, b, h, h1, h2⟩
      have e : P106.ends j (g ω) = (a, b) := by unfold P106.ends; rw [h]; rfl
      rw [e]; exact ⟨⟨⟨_, h⟩, h1⟩, h2⟩
    · rintro ⟨⟨⟨⟨a, b⟩, h⟩, h1⟩, h2⟩
      have e : P106.ends j (g ω) = (a, b) := by unfold P106.ends; rw [h]; rfl
      rw [e] at h1 h2
      exact ⟨a, b, h, h1, h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun j => (((P106.has_meas j).preimage hg).inter (measurableSet_lt ((P106.ends_meas j).comp hg).fst hu)).inter
    (measurableSet_lt hv ((P106.ends_meas j).comp hg).snd)

/-- Measurable data, good at every point. -/
structure Dat {S : Type} [MeasurableSpace S] (c : ℝ) (x y : S → ℂ) (J : S → Fld dWin) (t : S → ℝ≥0) : Prop where
  fam : Measurable signedExplorationFamily
  mx : Measurable x
  my : Measurable y
  mJ : Measurable J
  mt : Measurable t
  hd : ∀ s, GoodMarks (x s) (y s)
  gen : ∀ s, P106.Gen (geo c (x s) (y s) (J s))

theorem geo_meas (hF : Measurable signedExplorationFamily) {S : Type*} [MeasurableSpace S] (c : ℝ) {x y : S → ℂ} {J : S → Fld dWin} (mx : Measurable x)
    (my : Measurable y) (mJ : Measurable J) : Measurable fun s => geo c (x s) (y s) (J s) :=
  measurable_geometry.comp (hF.comp (f := fun s => (c, x s, y s, J s)) (measurable_const.prodMk (mx.prodMk (my.prodMk mJ))))

namespace Dat
variable {S : Type} [MeasurableSpace S] {c : ℝ} {x y : S → ℂ} {J : S → Fld dWin} {t : S → ℝ≥0} (D : Dat c x y J t)

def smp (D : Dat c x y J t) : Smp S where
  D := fun s => geometricMarks (x s) (y s)
  G := fun s => geo c (x s) (y s) (J s)
  mD := (measurable_const.prodMk D.mx).prodMk D.my
  mG := geo_meas D.fam c D.mx D.my D.mJ
  marks := D.hd
  gen := D.gen
include D

theorem rgn : Rgn fun s => S05.targetComponent (geometricMarks (x s) (y s)) (geo c (x s) (y s) (J s)) (t s) :=
  D.smp.rgnV.comp (f := fun s => (s, t s)) (measurable_id.prodMk D.mt)

theorem tip_meas : Measurable fun s => restTip (x s) (y s) (geo c (x s) (y s) (J s)) (t s) :=
  D.smp.source_meas.comp (f := fun s => (s, t s)) (measurable_id.prodMk D.mt)

theorem end_meas : Measurable fun s => restEnd (x s) (y s) (geo c (x s) (y s) (J s)) (t s) :=
  D.smp.target_meas.comp (f := fun s => (s, t s)) (measurable_id.prodMk D.mt)

theorem fld_meas : Measurable fun s => pullAdd dWin (restChart (x s) (y s) (geo c (x s) (y s) (J s)) (t s)) (fun _ => 0) (J s) := by
  have H := fun s => rest_cht (D.hd s) (D.gen s) (t s)
  have h := Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := dWin)
    (fun s => restChart (x s) (y s) (geo c (x s) (y s) (J s)) (t s)) (fun _ _ => 0)
    (fun s => by rw [ptsD]; exact (H s).diff) (fun s => by rw [ptsD]; exact (H s).bij.injOn)
    (fun s => by rw [ptsD]; exact (H s).bij.mapsTo.mono_right (rest_sub (D.hd s) (D.gen s) (t s)))
    (fun z hz => D.rgn.chart_meas measurable_const fun _ => by rw [ptsD] at hz; exact (mem_ball_zero_iff.1 hz).le)
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  exact h.comp (f := fun s => (J s, s)) (D.mJ.prodMk measurable_id)

/-- The exploration of the rest. -/
theorem geo_rest : Measurable fun s => geo c (restTip (x s) (y s) (geo c (x s) (y s) (J s)) (t s)) (restEnd (x s) (y s) (geo c (x s) (y s) (J s)) (t s))
    (pullAdd dWin (restChart (x s) (y s) (geo c (x s) (y s) (J s)) (t s)) (fun _ => 0) (J s)) := geo_meas D.fam c D.tip_meas D.end_meas D.fld_meas

end Dat

theorem all_meas {A : Type*} [MeasurableSpace A] {Q : ℕ → A → Prop} (h : ∀ n, MeasurableSet {a | Q n a}) : MeasurableSet {a | ∀ n, Q n a} := by
  have : {a | ∀ n, Q n a} = ⋂ n, {a | Q n a} := by ext; simp
  rw [this]; exact MeasurableSet.iInter h

theorem imp_meas {A : Type*} [MeasurableSpace A] (q : Prop) {Q : A → Prop} (h : MeasurableSet {a | Q a}) : MeasurableSet {a | q → Q a} := by
  by_cases hq : q
  · simpa only [hq, true_imp_iff] using h
  · simp only [hq, false_imp_iff]; exact MeasurableSet.univ

/-- `Ev` for the rest. -/
def EvR (c : ℝ) (x y : ℂ) (J : Fld dWin) (t α : ℝ≥0) : Prop :=
  let g := geo c x y J
  let p := restTip x y g t
  let q := restEnd x y g t
  Ev x y g t (restChart x y g t) p q (geo c p q (pullAdd dWin (restChart x y g t) (fun _ => 0) J)) α

theorem pt_meas {S : Type*} [MeasurableSpace S] {p q : S → ℂ} {g : S → Geometry} {u : S → ℝ≥0} (hp : Measurable p) (hq : Measurable q)
    (hg : Measurable g) (hd : ∀ s, GoodMarks (p s) (q s)) (hT : ∀ s, P103.Tame (g s)) (hu : Measurable u) :
    Measurable fun s => parentTrace (geometricMarks (p s) (q s)) (g s) (u s) := by
  have e : (fun s => parentTrace (geometricMarks (p s) (q s)) (g s) (u s)) = fun s => Mo (p s) (P101.mid (p s) (q s)) ((g s).full (u s)) :=
    funext fun s => trace_mo (hd s) (hT s) (u s)
  rw [e]
  have h1 : ∀ r : ℝ≥0, Measurable fun s => (g s).full r := fun r => (measurable_pi_apply r).comp (P112.measurable_full.comp hg)
  have h2 : Measurable fun s => (g s).full (u s) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun r s => (g s).full r) (fun s => (hT s).1) h1).comp (f := fun s => (u s, s)) (hu.prodMk measurable_id)
  exact measurable_mo.comp (f := fun s => (p s, P101.mid (p s) (q s), (g s).full (u s)))
    (hp.prodMk ((P101.measurable_mid.comp (f := fun s => (p s, q s)) (hp.prodMk hq)).prodMk h2))

theorem tame_geo (c : ℝ) {p q : ℂ} (hd : GoodMarks p q) (J : Fld dWin) : P103.Tame (geo c p q J) := by
  have e : geo c p q J = crit (chordField c p q J) := geometry_eq _ _ _ _ hd
  rw [e]; exact tame_crit _

theorem closed_trace {p q : ℂ} (hd : GoodMarks p q) {g : Geometry} (hT : P103.Tame g) (u : ℝ≥0) : ‖parentTrace (geometricMarks p q) g u‖ ≤ 1 := by
  rw [trace_mo hd hT]; exact mo_closed hd (hT.2 u)

namespace Dat
variable {S : Type} [MeasurableSpace S] {c : ℝ} {x y : S → ℂ} {J : S → Fld dWin} {t : S → ℝ≥0} (D : Dat c x y J t)
include D

theorem ev_meas : MeasurableSet {r : S × ℝ≥0 | EvR c (x r.1) (y r.1) (J r.1) (t r.1) r.2} := by
  have hr := fun s => (rest_marks (D.hd s) (D.gen s) (t s)).1
  have mα : Measurable fun r : S × ℝ≥0 => r.2 := measurable_snd
  have mα' : ∀ n, Measurable fun r : S × ℝ≥0 => r.2 * rationalTime n := fun n => measurable_snd.mul_const _
  have mt' : ∀ n, Measurable fun r : S × ℝ≥0 => t r.1 + rationalTime n := fun n => (D.mt.comp measurable_fst).add_const _
  have mg := D.smp.mG.comp (show Measurable (Prod.fst : S × ℝ≥0 → S) from measurable_fst)
  have mg' := D.geo_rest.comp (show Measurable (Prod.fst : S × ℝ≥0 → S) from measurable_fst)
  have a1 := fun n => measurableSet_eq_fun
    (pt_meas (D.mx.comp measurable_fst) (D.my.comp measurable_fst) mg (fun r => D.hd r.1) (fun r => (D.gen r.1).tame) (mt' n))
    ((D.rgn.comp (show Measurable (Prod.fst : S × ℝ≥0 → S) from measurable_fst)).chart_meas
      (pt_meas (D.tip_meas.comp measurable_fst) (D.end_meas.comp measurable_fst) mg' (fun r => hr r.1) (fun r => tame_geo c (hr r.1) _) (mα' n))
      fun r => closed_trace (hr r.1) (tame_geo c (hr r.1) _) _)
  have a2 := fun n m => (spn_meas mg (mt' n) (mt' m)).iff (spn_meas mg' (mα' n) (mα' m))
  exact (measurableSet_lt measurable_const mα).inter ((all_meas a1).inter (all_meas fun n => all_meas fun m =>
    imp_meas (rationalTime n ≤ rationalTime m) (a2 n m)))

end Dat

/-- `Ev` gives `Continues`. -/
theorem EvR.continues {c : ℝ} {x y : ℂ} {J : Fld dWin} {t α : ℝ≥0} (hd : GoodMarks x y) (hg : P106.Gen (geo c x y J)) (h : EvR c x y J t α) :
    Continues c J x y (geo c x y J) t (restChart x y (geo c x y J) t) (restTip x y (geo c x y J) t) (restEnd x y (geo c x y J) t) := by
  obtain ⟨h1, h2, h3⟩ := rest_marks hd hg t
  have T' := tame_geo c h1 (pullAdd dWin (restChart x y (geo c x y J) t) (fun _ => 0) J)
  have k := Ev.all h (P103.parentTrace_continuous _ hg.tame)
    ((rest_cht hd hg t).cont.comp_continuous (P103.parentTrace_continuous _ T') fun u => mem_closedBall_zero_iff.2 (closed_trace h1 T' u))
  exact ⟨h1, h2, α, h.1, k⟩

end CriticalFK.P466
