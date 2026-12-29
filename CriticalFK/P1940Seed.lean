import CriticalFK.P1854Past
import CriticalFK.P1940Fiber
import CriticalFK.P1940Past
import CriticalFK.P652Build

/-! P1940, part 3: the spare variables of an address and of all longer ones are independent of the gift at the address; the root turned by a mark; sample and
state of an address. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940
open S44 (levelLaw)
open P1854 P650
open P908 (Coord toCoord)

theorem map_prod_ae {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure B}
    [SFinite μ] [SFinite ν] {f : A → C} {g : B → D} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    (μ.prod ν).map (fun z => (f z.1,g z.2)) = (μ.map f).prod (ν.map g) := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr hg.ae_eq_mk, Measure.map_prod_map _ _ hf.measurable_mk hg.measurable_mk]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk, Measure.quasiMeasurePreserving_snd.ae hg.ae_eq_mk] with z h1 h2
  exact Prod.ext h1 h2

instance germ_prob : IsProbabilityMeasure germLaw := by unfold germLaw; infer_instance
instance seed_prob : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

/-! ### Spare variables -/

theorem gift_spares (z : Germ) (m : P660.Marks) {e e' : Spares} (a : List ℕ) (h : ∀ b, b.length < a.length → e b = e' b) :
    gift z (m,e) a = gift z (m,e') a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    have hl : (a ++ [i]).length = a.length + 1 := by rw [List.length_append]; rfl
    have e1 := ih fun b hb => h b (by omega)
    have es : smp z (m,e) a = smp z (m,e') a := by
      show (gift z (m,e) a).sample (m,e) a = (gift z (m,e') a).sample (m,e') a
      rw [e1]
      show ((_,_),e a) = ((_,_),e' a)
      rw [h a (by omega)]
    rw [gift_snoc, gift_snoc, e1, es]

/-- The variables of short addresses from e, the others from e'. -/
def short (n : ℕ) : Set (List ℕ) := {b | b.length < n}
def mix (n : ℕ) (e e' : Spares) : Spares := fun b => if b ∈ short n then e b else e' b

theorem mix_law (n : ℕ) : MeasurePreserving (fun p : Spares × Spares => mix n p.1 p.2) (sparesLaw.prod sparesLaw) sparesLaw := by
  refine ⟨measurable_pi_iff.2 fun b => ?_, Relabel.merge_law P650.extLaw (short n)⟩
  by_cases h : b ∈ short n
  · simp only [mix, h, ite_true]; fun_prop
  · simp only [mix, h, ite_false]; fun_prop

/-- **The future is free.** -/
theorem future {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ) {A : P1854.Seed → X} (hA : AEMeasurable A seedLaw)
    (h1 : ∀ z m e e', (∀ b : List ℕ, b.length < n → e b = e' b) → A (z,(m,e)) = A (z,(m,e'))) {B : Spares → Y} (hB : Measurable B)
    (h2 : ∀ e e', (∀ b : List ℕ, n ≤ b.length → e b = e' b) → B e = B e') :
    seedLaw.map (fun ζ => (A ζ,B ζ.2.2)) = (seedLaw.map A).prod (sparesLaw.map B) := by
  have r : MeasurePreserving (fun p : P1854.Seed × Spares => ((p.1.1,(p.1.2.1,mix n p.1.2.2 p.2)) : P1854.Seed)) (seedLaw.prod sparesLaw) seedLaw := by
    have k1 := measurePreserving_prodAssoc germLaw tapeLaw sparesLaw
    have k2 := measurePreserving_prodAssoc P660.marksLaw sparesLaw sparesLaw
    have k3 := ((MeasurePreserving.id P660.marksLaw).prod (mix_law n)).comp k2
    exact ((MeasurePreserving.id germLaw).prod k3).comp k1
  have aAB : AEMeasurable (fun ζ : P1854.Seed => (A ζ,B ζ.2.2)) seedLaw := hA.prodMk (hB.comp measurable_snd.snd).aemeasurable
  rw [← map_prod_ae hA hB.aemeasurable]
  conv_lhs => rw [← r.map_eq]
  rw [← r.map_eq] at aAB
  rw [AEMeasurable.map_map_of_aemeasurable aAB r.measurable.aemeasurable]
  congr 1
  funext p
  refine Prod.ext (h1 _ _ _ _ fun b hb => ?_) (h2 _ _ fun b hb => ?_)
  · exact ite_eq_left (show b ∈ short n from hb)
  · exact ite_eq_right (show b ∉ short n from not_lt.2 hb)

/-! ### State and sample -/

/-- Rim, length and sign, and all marks. -/
abbrev Info := (Coord × ℝ × Bool) × P660.Marks
abbrev Sta := (S05.D × (ℕ → ℂ)) × Info
def info (a : List ℕ) (ζ : P1854.Seed) : Info := ((toCoord (gift ζ.1 ζ.2 a).rim,(gift ζ.1 ζ.2 a).size,(gift ζ.1 ζ.2 a).plus),ζ.2.1)
def disk (a : List ℕ) (ζ : P1854.Seed) : S05.D := (gift ζ.1 ζ.2 a).disk
def field (a : List ℕ) (ζ : P1854.Seed) : Fld dWin := (gift ζ.1 ζ.2 a).field
def sta (a : List ℕ) (ζ : P1854.Seed) : Sta := ((disk a ζ,fun i => (gift ζ.1 ζ.2 a).view (dpt i)),info a ζ)
def sam (a : List ℕ) (ζ : P1854.Seed) : Smp := smp ζ.1 ζ.2 a

/-- The place of the first target. -/
def target (r : Info) : ℝ := P652.ownC r.1.1 (P652.aim r.1.1 r.2)
/-- The disk, rooted at its source. -/
def source (a : List ℕ) (r : Info) (d : S05.D) : S05.D := if r.1.1.1 = a then birthDisk d (r.2 a 0) else d
def join (c : S05.D × ℝ) (x : Fld dWin × Ext) : Smp := ((c.1,(c.2,x.1)),x.2)

theorem target_meas : Measurable target :=
  P652.measurable_own.comp (measurable_fst.fst.prodMk (P652.measurable_aim.comp (measurable_fst.fst.prodMk measurable_snd)))

theorem birthDisk_meas : Measurable fun q : S05.D × ℝ => birthDisk q.1 q.2 := measurable_fst.fst.prodMk P229.measurable_fresh.snd

theorem source_meas (a : List ℕ) : Measurable fun q : Info × S05.D => source a q.1 q.2 :=
  Measurable.ite (measurable_fst.fst.fst.fst (measurableSet_singleton a))
    (birthDisk_meas.comp (measurable_snd.prodMk ((measurable_pi_apply 0).comp ((measurable_pi_apply a).comp measurable_fst.snd)))) measurable_snd

theorem source_law (a : List ℕ) (r : Info) : (S05.K 2 1).map (source a r) = S05.K 2 1 := by
  by_cases h : r.1.1.1 = a
  · have e : source a r = fun d => (d.1,S04.boundaryLabel d.1.2.2 d.2 (r.2 a 0)) := funext fun d => ite_eq_left h
    rw [e]
    exact P468.sampled_shift one_pos (P149.critical_boundary_good one_pos) _
  · have e : source a r = id := funext fun d => ite_eq_right h
    rw [e, Measure.map_id]

theorem first_eq (R : S48.Rim) (m : P660.Marks) :
    P652.firstIndex R (fun j => m R.birth (j+1)) = ((if h : ∃ j, P652.Elig (toCoord R) m j then some (Nat.find h) else none : Option ℕ)).getD 0 := by
  unfold P652.firstIndex
  split_ifs with h h'
  · exact le_antisymm (Nat.find_min' _ (Nat.find_spec (p := fun j => P652.Elig (toCoord R) m j) h')) (Nat.find_min' _ (Nat.find_spec h))
  · exact absurd h h'
  · exact absurd ‹_› h
  · rfl

theorem place_eq (a : List ℕ) (ζ : P1854.Seed) : (gift ζ.1 ζ.2 a).place ζ.2.1 ((gift ζ.1 ζ.2 a).first ζ.2.1) = target (info a ζ) := by
  unfold Gift.place Gift.first target P652.aim
  rw [first_eq]
  rfl

theorem sam_eq (a : List ℕ) (ζ : P1854.Seed) : sam a ζ = join (source a (info a ζ) (disk a ζ),target (info a ζ)) (field a ζ,ζ.2.2 a) := by
  rw [← place_eq]; rfl

theorem join_law : MeasurePreserving (fun z : (S05.D × ℝ) × (Fld dWin × Ext) => join z.1 z.2)
    (((S05.K 2 1).prod P475.un).prod ((levelLaw 0).prod extLaw)) law := by
  have h1 := (measurePreserving_prodAssoc ((S05.K 2 1).prod P475.un) (levelLaw 0) extLaw).symm
  have h2 := (measurePreserving_prodAssoc (S05.K 2 1) P475.un (levelLaw 0)).prod (MeasurePreserving.id extLaw)
  exact h2.comp h1

end CriticalFK.P1940
