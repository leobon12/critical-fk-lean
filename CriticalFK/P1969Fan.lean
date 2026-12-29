import CriticalFK.P1942Defs
import CriticalFK.P1699Joint
import CriticalFK.P911Turn

/-! P1969: what a pair of fans shows of its seeds: length and root disks, coin and fields, tapes; three independent parts. The rooted root disks of the pair
are the root disks of the seeds with the nested loops of their fields. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1969
open ST3 S08 S48 P495 I01 P1637 P1699 P1942
open S44 (levelLaw)

/-- Common length and the two root disks. -/
abbrev Sized := ℝ × (Bool → S05.D)
/-- Coin and fields. -/
abbrev Signs := Bool × (Bool → Fld dWin)
def sizedLaw : Measure Sized := mixedLength.prod (Measure.pi fun _ => S05.K 2 1)

instance level_prob : IsProbabilityMeasure (levelLaw 0) := P201.gff_prob P465.bd 0
instance half_prob : IsProbabilityMeasure halfLaw := by
  have := fairBit_prob
  unfold halfLaw; infer_instance
instance length_prob : IsProbabilityMeasure mixedLength := P1361.mixedLength_prob
instance bit_prob : IsProbabilityMeasure fairBit := fairBit_prob
instance disk_prob : IsProbabilityMeasure (S05.K 2 1) := P101.K_prob P158.l44 (Or.inr rfl) one_pos
instance sized_prob : IsProbabilityMeasure sizedLaw := by unfold sizedLaw; infer_instance

/-- The nested loops of both fields. -/
def loopsIn (v : Signs) : Bool → LoopCollection := fun b => P650.nst (v.2 b)
theorem nst_measurable : Measurable P650.nst := by
  unfold P650.nst
  split_ifs with h
  · exact h.choose_spec.1
  · exact measurable_const
theorem loopsIn_measurable : Measurable loopsIn :=
  measurable_pi_iff.2 fun b => nst_measurable.comp ((measurable_pi_apply b).comp measurable_snd)

/-- The disks with their loops. -/
def paired (p : Sized × (Bool → LoopCollection)) : LoopDisk × LoopDisk := ((p.1.2 false,p.2 false),(p.1.2 true,p.2 true))
theorem paired_measurable : Measurable paired := by unfold paired; fun_prop

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}

def sizedOf (ζ : Z → P1854.Seed) (q : Core Z) : Sized := (q.2.1,fun b => (ζ (q.2.2 b)).1.1)
def signsOf (ζ : Z → P1854.Seed) (q : Core Z) : Signs := (q.1,fun b => (ζ (q.2.2 b)).1.2)

section
variable {W D H S : Type} [MeasurableSpace W] [MeasurableSpace D] [MeasurableSpace H] [MeasurableSpace S]
theorem part1 {g : W → (D × H) × S} (h : Measurable g) : Measurable fun q : Bool × ℝ × (Bool → W) => (q.2.1,fun b => (g (q.2.2 b)).1.1) := by fun_prop
theorem part2 {g : W → (D × H) × S} (h : Measurable g) : Measurable fun q : Bool × ℝ × (Bool → W) => (q.1,fun b => (g (q.2.2 b)).1.2) := by fun_prop
theorem part3 {g : W → (D × H) × S} (h : Measurable g) : Measurable fun q : Bool × ℝ × (Bool → W) => fun b => (g (q.2.2 b)).2 := by fun_prop
end
theorem sizedOf_measurable (h : Measurable ζ) : Measurable (sizedOf ζ) := part1 h
theorem signsOf_measurable (h : Measurable ζ) : Measurable (signsOf ζ) := part2 h
theorem tapesOf_measurable (h : Measurable ζ) : Measurable (P1854.tapesOf (Z := Z) ζ) := part3 h

/-- A pair of seeds: disks, fields, tapes are independent. -/
theorem seeds_split {D H S : Type} [MeasurableSpace D] [MeasurableSpace H] [MeasurableSpace S] (k : Measure D) (l : Measure H) (t : Measure S)
    [IsProbabilityMeasure k] [IsProbabilityMeasure l] [IsProbabilityMeasure t] :
    (Measure.pi fun _ : Bool => (k.prod l).prod t).map (fun s => (((fun b => (s b).1.1),fun b => (s b).1.2),fun b => (s b).2)) =
      ((Measure.pi fun _ : Bool => k).prod (Measure.pi fun _ : Bool => l)).prod (Measure.pi fun _ : Bool => t) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow (D × H) S Bool (fun _ => k.prod l) (fun _ => t)
  have h2 := measurePreserving_arrowProdEquivProdArrow D H Bool (fun _ => k) (fun _ => l)
  exact ((h2.prod (MeasurePreserving.id (Measure.pi fun _ : Bool => t))).comp h1).map_eq

/-- Five independent parts, in another order. -/
theorem reorder {A B C D E : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) (e : Measure E) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    [IsProbabilityMeasure c] [IsProbabilityMeasure d] [IsProbabilityMeasure e] :
    (a.prod (b.prod ((c.prod d).prod e))).map (fun x => (((x.2.1,x.2.2.1.1),(x.1,x.2.2.1.2)),x.2.2.2)) = ((b.prod c).prod (a.prod d)).prod e := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  have e1 : ∀ x, ∫⁻ y, f (((y.1,y.2.1.1),(x,y.2.1.2)),y.2.2) ∂(b.prod ((c.prod d).prod e)) =
      ∫⁻ y, ∫⁻ z, ∫⁻ w, ∫⁻ t, f (((y,z),(x,w)),t) ∂e ∂d ∂c ∂b := fun x => by
    rw [lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  have e2 : ∀ y z, ∫⁻ v, ∫⁻ t, f (((y,z),v),t) ∂e ∂(a.prod d) = ∫⁻ x, ∫⁻ w, ∫⁻ t, f (((y,z),(x,w)),t) ∂e ∂d ∂a := fun y z => by
    rw [lintegral_prod _ (by fun_prop)]
  simp only [e1, e2]
  rw [lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun y => lintegral_lintegral_swap (by fun_prop)

/-- **Three independent parts.** -/
theorem parts {W D H S : Type} [MeasurableSpace W] [MeasurableSpace D] [MeasurableSpace H] [MeasurableSpace S] {P : Measure W} [IsProbabilityMeasure P]
    {a : Measure Bool} {m : Measure ℝ} {k : Measure D} {l : Measure H} {t : Measure S} [IsProbabilityMeasure a] [IsProbabilityMeasure m]
    [IsProbabilityMeasure k] [IsProbabilityMeasure l] [IsProbabilityMeasure t] {g : W → (D × H) × S} (ms : Measurable g) (hg : P.map g = (k.prod l).prod t) :
    (a.prod (m.prod (Measure.pi fun _ : Bool => P))).map
      (fun q => (((q.2.1,fun b => (g (q.2.2 b)).1.1),(q.1,fun b => (g (q.2.2 b)).1.2)),fun b => (g (q.2.2 b)).2)) =
      ((m.prod (Measure.pi fun _ : Bool => k)).prod (a.prod (Measure.pi fun _ : Bool => l))).prod (Measure.pi fun _ : Bool => t) := by
  have m1 : Measurable fun s : Bool → (D × H) × S => (((fun b => (s b).1.1),fun b => (s b).1.2),fun b => (s b).2) := by fun_prop
  have mz : Measurable fun z : Bool → W => fun b => g (z b) := by fun_prop
  have m2 : Measurable fun z : Bool → W => (((fun b => (g (z b)).1.1),fun b => (g (z b)).1.2),fun b => (g (z b)).2) := m1.comp mz
  have e1 : (Measure.pi fun _ : Bool => P).map (fun z b => g (z b)) = Measure.pi fun _ : Bool => (k.prod l).prod t := by
    have pg : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
    have u := Measure.pi_map_pi (μ := fun _ : Bool => P) (f := fun _ => g) fun _ => ms.aemeasurable
    rw [u, hg]
  have e2 : (Measure.pi fun _ : Bool => P).map (fun z => (((fun b => (g (z b)).1.1),fun b => (g (z b)).1.2),fun b => (g (z b)).2)) =
      ((Measure.pi fun _ : Bool => k).prod (Measure.pi fun _ : Bool => l)).prod (Measure.pi fun _ : Bool => t) := by
    rw [← seeds_split k l t, ← e1, Measure.map_map m1 mz]; rfl
  have m3 : Measurable fun q : Bool × ℝ × (Bool → W) => (q.1,(q.2.1,(((fun b => (g (q.2.2 b)).1.1),fun b => (g (q.2.2 b)).1.2),fun b => (g (q.2.2 b)).2))) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (m2.comp measurable_snd.snd))
  have e3 : (a.prod (m.prod (Measure.pi fun _ : Bool => P))).map
      (fun q => (q.1,(q.2.1,(((fun b => (g (q.2.2 b)).1.1),fun b => (g (q.2.2 b)).1.2),fun b => (g (q.2.2 b)).2)))) =
      a.prod (m.prod (((Measure.pi fun _ : Bool => k).prod (Measure.pi fun _ : Bool => l)).prod (Measure.pi fun _ : Bool => t))) := by
    rw [← e2]
    exact ((MeasurePreserving.id a).prod ((MeasurePreserving.id m).prod ⟨m2,rfl⟩)).map_eq
  rw [← reorder, ← e3, Measure.map_map (by fun_prop) m3]
  rfl

instance seen_parts : MeasurableSpace ((Sized × Signs) × P1854.Tapes) := Prod.instMeasurableSpace
instance spare_tape : IsProbabilityMeasure P1854.tapeLaw := P1854.tape_prob
/-- **The law of the three parts of a pair of fans.** -/
theorem core_parts (w : P1854.IsWorld Φ ζ) : (coreLaw Φ).map (fun q => ((sizedOf ζ q,signsOf ζ q),P1854.tapesOf ζ q)) =
    (sizedLaw.prod halfLaw).prod P1854.tapesLaw := by
  have pΦ : IsProbabilityMeasure Φ.law := w.fan.2.2.2.1
  exact parts (a := fairBit) (m := mixedLength) (k := S05.K 2 1) (l := levelLaw 0) (t := P1854.tapeLaw) w.seed w.law

/-- The regular part of a critical disk. -/
theorem disk_regular : ∀ᵐ d ∂S05.K 2 1, d.2 ∈ S04.boundaryCircle ∧ S04.CircleLength d.1.2.2 1 := P650.ae_diskOK.mono fun d hd => ⟨by simpa [S04.boundaryCircle] using hd.root,hd.len⟩

/-- Turn forth and back. -/
theorem turn_back {d : S05.D} (h : d.2 ∈ S04.boundaryCircle ∧ S04.CircleLength d.1.2.2 1) (u : ℝ) :
    S04.boundaryLabel d.1.2.2 (S04.boundaryLabel d.1.2.2 d.2 u) (-u) = d.2 := by
  rw [P114.label_add one_pos h.2 h.1, add_neg_cancel, P114.label_zero]

/-- **The rooted root disk of a fan.** -/
theorem rooted_seed (w : P1854.IsWorld Φ ζ) : ∀ᵐ z ∂Φ.law, Φ.rooted z [] = ((ζ z).1.1,P650.nst (ζ z).1.2) := by
  have a1 : ∀ᵐ z ∂Φ.law, (ζ z).1.1.2 ∈ S04.boundaryCircle ∧ S04.CircleLength (ζ z).1.1.1.2.2 1 := by
    have k : ∀ᵐ s ∂P1854.seedLaw, s.1.1.2 ∈ S04.boundaryCircle ∧ S04.CircleLength s.1.1.1.2.2 1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae disk_regular)
    rw [← w.law] at k
    exact ae_of_ae_map w.seed.aemeasurable k
  filter_upwards [a1, w.marks, w.node] with z h1 h2 h3
  have h4 : T.disk (Φ.node z []) = (P1854.birthDisk (ζ z).1.1 ((ζ z).2.1 [] 0),P650.nst (ζ z).1.2) := by
    have k := congrArg StepData.disk (h3 [])
    exact k
  rw [P660.rooted_eq w.start, h4, h2]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  exact turn_back h1 _

/-- **The root disks of a pair of fans.** -/
theorem roots_seed (w : P1854.IsWorld Φ ζ) : ∀ᵐ q ∂coreLaw Φ, rootsOf Φ q = paired (sizedOf ζ q,loopsIn (signsOf ζ q)) :=
  (fans_both w.fan (rooted_seed w)).mono fun _ hq => Prod.ext (hq false) (hq true)

end CriticalFK.P1969
#print axioms CriticalFK.P1969.core_parts
#print axioms CriticalFK.P1969.roots_seed
