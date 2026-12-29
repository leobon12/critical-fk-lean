import CriticalFK.P1941Kernel
import CriticalFK.P1854Past

/-! P1941, part 6: **one generation of the tape.** Given the root disk, the marks and what is known at the shorter addresses, the fields at the addresses of
length d are independent free fields (`level_law`), and so are the spare variables there (`draws_law`). Induction on d. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S44 (levelLaw)
open P650
open P1720 (q0 e1 e1_inj same_dsk)
open P1854 (Germ Tape seedLaw germLaw tapeLaw sparesLaw gift Gift ChainAt gift_snoc birth_len)
open Gen (Lv Lo)

/-- Root disk with field, marks, spare variables. -/
abbrev Sd := P1854.Seed
instance : IsProbabilityMeasure germLaw := by unfold germLaw; infer_instance
instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

abbrev sm (ζ : Sd) (a : List ℕ) : Smp := P1854.smp ζ.1 ζ.2 a
abbrev gf (ζ : Sd) (a : List ℕ) : Gift := gift ζ.1 ζ.2 a

/-- A gift reads marks and spare variables of strictly shorter addresses. -/
theorem gift_len (z : Germ) {τ τ' : Tape} (a : List ℕ) (h1 : ∀ b, b.length < a.length → τ.1 b = τ'.1 b)
    (h2 : ∀ b, b.length < a.length → τ.2 b = τ'.2 b) : gift z τ a = gift z τ' a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    have hl : (a ++ [i]).length = a.length + 1 := by rw [List.length_append]; rfl
    have e := ih (fun b hb => h1 b (by omega)) fun b hb => h2 b (by omega)
    have h3 := h1 _ (show (gift z τ a).rim.birth.length < _ by have := birth_len z τ a; omega)
    have es : P1854.smp z τ a = P1854.smp z τ' a := by
      unfold P1854.smp Gift.sample Gift.start Gift.first Gift.place
      rw [← e, h1 a (by omega), h2 a (by omega), h3]
    rw [gift_snoc, gift_snoc, e, es]

theorem sm_ac (C : ∀ a, ChainAt a) (a : List ℕ) : AEMeasurable (fun ζ => sm ζ a) seedLaw ∧ seedLaw.map (fun ζ => sm ζ a) ≪ law := by
  obtain ⟨h1, h2⟩ := (C a).sample
  refine ⟨h1.fst, ?_⟩
  have h := h2.map measurable_fst
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1] at h
  exact h.trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous

theorem sm_ae (C : ∀ a, ChainAt a) {p : Smp → Prop} (h : ∀ᵐ w ∂law, p w) : ∀ᵐ ζ ∂seedLaw, ∀ a, p (sm ζ a) :=
  ae_all_iff.2 fun a => ae_of_ae_map (sm_ac C a).1 ((sm_ac C a).2.ae_le h)

/-! ### What is known before the generation d -/

abbrev Raw (d : ℕ) := (S05.D × P660.Marks) × (Lo d → Kn)
instance kn_space : MeasurableSpace Kn := Prod.instMeasurableSpace
instance lokn_space (d : ℕ) : MeasurableSpace (Lo d → Kn) := MeasurableSpace.pi
instance lvkn_space (d : ℕ) : MeasurableSpace (Lv d → Kn) := MeasurableSpace.pi
instance raw_space (d : ℕ) : MeasurableSpace (Raw d) := Prod.instMeasurableSpace
/-- Root disk, marks, and what is known at the shorter addresses. -/
def raw (d : ℕ) (ζ : Sd) : Raw d := ((ζ.1.1, ζ.2.1), fun b => kn (sm ζ b.1))

theorem rim_same {ζ ζ' : Sd} (g : ∀ a, Good (sm ζ a)) (g' : ∀ a, Good (sm ζ' a)) {d : ℕ} (h : raw d ζ = raw d ζ') (a : List ℕ) (ha : a.length ≤ d) :
    (gf ζ a).rim = (gf ζ' a).rim ∧ (gf ζ a).disk = (gf ζ' a).disk := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨rfl, congrArg (fun z : Raw d => z.1.1) h⟩
  | append_singleton a i ih =>
    have hl : (a ++ [i]).length = a.length + 1 := by rw [List.length_append]; rfl
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hk : kn (sm ζ a) = kn (sm ζ' a) := congrFun (congrArg (fun z : Raw d => z.2) h) ⟨a, by omega⟩
    obtain ⟨h1, h2⟩ := e1_inj (g a).nc (g' a).nc (congrArg (fun z : Kn => z.1.2) hk)
    have hp := same_path h1
    unfold gf
    rw [gift_snoc, gift_snoc]
    unfold Gift.child
    refine ⟨?_, ?_⟩
    · show (gf ζ a).rim.child (path (sm ζ a)) i _ = (gf ζ' a).rim.child (path (sm ζ' a)) i _
      rw [i1, hp]
    · show dsk (sm ζ a) (S48.bySize (path (sm ζ a)) i) = dsk (sm ζ' a) (S48.bySize (path (sm ζ' a)) i)
      rw [hp, same_dsk h1 h2]

theorem ques_same {ζ ζ' : Sd} (g : ∀ a, Good (sm ζ a)) (g' : ∀ a, Good (sm ζ' a)) {d : ℕ} (h : raw d ζ = raw d ζ') (a : List ℕ) (ha : a.length ≤ d) :
    ques (sm ζ a) = ques (sm ζ' a) := by
  obtain ⟨h1, h2⟩ := rim_same g g' h a ha
  have h3 : ζ.2.1 = ζ'.2.1 := congrArg (fun z : Raw d => z.1.2) h
  show ((gf ζ a).start ζ.2.1 a, (gf ζ a).place ζ.2.1 ((gf ζ a).first ζ.2.1)) = ((gf ζ' a).start ζ'.2.1 a, (gf ζ' a).place ζ'.2.1 ((gf ζ' a).first ζ'.2.1))
  unfold Gift.start Gift.place Gift.first
  rw [h1, h2, h3]

abbrev Kd (d : ℕ) := Raw d × (Lv d → Qu)
instance kd_space (d : ℕ) : MeasurableSpace (Kd d) := Prod.instMeasurableSpace
/-- The same with the questions of the generation d. -/
def known (d : ℕ) (ζ : Sd) : Kd d := (raw d ζ, fun a => ques (sm ζ a.1))
/-- The fields of the generation d. -/
def flds (d : ℕ) (ζ : Sd) (a : Lv d) : Fld dWin := (gf ζ a.1).field

theorem raw_meas (C : ∀ a, ChainAt a) (d : ℕ) : AEMeasurable (raw d) seedLaw := by
  have m : Measurable fun ζ : Sd => (ζ.1.1, ζ.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  have m2 : AEMeasurable (fun (ζ : Sd) (b : Lo d) => kn (sm ζ b.1)) seedLaw := AEMeasurable.of_eval fun b => kn_meas.comp_aemeasurable (sm_ac C b.1).1
  exact m.aemeasurable.prodMk m2
theorem known_meas (C : ∀ a, ChainAt a) (d : ℕ) : AEMeasurable (known d) seedLaw := by
  have m2 : AEMeasurable (fun (ζ : Sd) (a : Lv d) => ques (sm ζ a.1)) seedLaw := AEMeasurable.of_eval fun a => ques_meas.comp_aemeasurable (sm_ac C a.1).1
  exact (raw_meas C d).prodMk m2
theorem flds_meas (C : ∀ a, ChainAt a) (d : ℕ) : AEMeasurable (flds d) seedLaw :=
  AEMeasurable.of_eval fun a => (measurable_fst.snd.snd : Measurable fun w : Smp => w.1.2.2).comp_aemeasurable (sm_ac C a.1).1

theorem std_kd (d : ℕ) : StandardBorelSpace (Kd d) := by
  have := standard_D
  have := std_kn
  have a1 : StandardBorelSpace (S05.D × P660.Marks) := StandardBorelSpace.prod
  have a2 : StandardBorelSpace (Lo d → Kn) := StandardBorelSpace.pi_countable
  have a3 : StandardBorelSpace (Raw d) := StandardBorelSpace.prod
  have a4 : StandardBorelSpace Qu := StandardBorelSpace.prod
  have a5 : StandardBorelSpace (Lv d → Qu) := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod

/-! ### The laws -/

/-- The spare variables of the generation d are independent of what reads only shorter addresses. -/
theorem spare_fresh {W : Type} [MeasurableSpace W] {G : Sd → W} (aG : AEMeasurable G seedLaw) (d : ℕ)
    (h : ∀ z m s s', (∀ b : List ℕ, b.length < d → s b = s' b) → G (z, (m, s)) = G (z, (m, s'))) :
    seedLaw.map (fun ζ => (G ζ, fun a : Lv d => ζ.2.2 a.1)) = (seedLaw.map G).prod (Measure.infinitePi fun _ : Lv d => extLaw) := by
  have q : MeasurePreserving (fun y : (Germ × P660.Marks) × P1854.Spares => ((y.1.1, (y.1.2, y.2)) : Sd)) ((germLaw.prod P660.marksLaw).prod sparesLaw) seedLaw :=
    measurePreserving_prodAssoc germLaw P660.marksLaw sparesLaw
  have k := Gen.past_fresh (l := extLaw) (ρ := germLaw.prod P660.marksLaw) (F := fun y => G (y.1.1, (y.1.2, y.2)))
    (aG.comp_quasiMeasurePreserving q.quasiMeasurePreserving) d fun y T T' hT => h _ _ _ _ hT
  have mr : Measurable fun ζ : Sd => fun a : Lv d => ζ.2.2 a.1 := measurable_pi_iff.2 fun a => (measurable_pi_apply a.1).comp measurable_snd.snd
  have a1 : AEMeasurable (fun ζ : Sd => (G ζ, fun a : Lv d => ζ.2.2 a.1)) seedLaw := aG.prodMk mr.aemeasurable
  rw [← q.map_eq] at a1 aG
  rw [← q.map_eq, AEMeasurable.map_map_of_aemeasurable a1 q.measurable.aemeasurable, AEMeasurable.map_map_of_aemeasurable aG q.measurable.aemeasurable]
  exact k

/-- Claim for the generation d. -/
def LevelLaw (d : ℕ) : Prop :=
  seedLaw.map (fun ζ => (known d ζ, flds d ζ)) = (seedLaw.map (known d)).prod (Measure.infinitePi fun _ : Lv d => levelLaw 0)

/-- Field and spare variables at the generation d. -/
def fes (d : ℕ) (ζ : Sd) (a : Lv d) : Fe := (flds d ζ a, ζ.2.2 a.1)
theorem sm_draw (d : ℕ) (ζ : Sd) (a : Lv d) : sm ζ a.1 = draw ((known d ζ).2 a, fes d ζ a) := rfl

theorem sample_same {G G' : Gift} (h : G = G') {τ τ' : Tape} (a : List ℕ) (h1 : τ.1 = τ'.1) (h2 : τ.2 a = τ'.2 a) : G.sample τ a = G'.sample τ' a := by
  subst h
  unfold Gift.sample
  rw [h1, h2]
/-- The question of a gift. -/
def quAt (G : Gift) (m : P660.Marks) (a : List ℕ) : Qu := (G.start m a, G.place m (G.first m))
theorem ques_eq (ζ : Sd) (a : List ℕ) : ques (sm ζ a) = quAt (gf ζ a) ζ.2.1 a := rfl

theorem known_past (d : ℕ) (z : Germ) (m : P660.Marks) (s s' : P1854.Spares) (h : ∀ b : List ℕ, b.length < d → s b = s' b) :
    (known d (z, (m, s)), flds d (z, (m, s))) = (known d (z, (m, s')), flds d (z, (m, s'))) := by
  have hg : ∀ a : List ℕ, a.length ≤ d → gf (z, (m, s)) a = gf (z, (m, s')) a := fun a ha => gift_len z a (fun _ _ => rfl) fun b hb => h b (by omega)
  have hs : (fun b : Lo d => kn (sm (z, (m, s)) b.1)) = fun b : Lo d => kn (sm (z, (m, s')) b.1) := funext fun b =>
    congrArg kn (sample_same (hg _ b.2.le) b.1 rfl (h _ b.2))
  have hq : (fun a : Lv d => ques (sm (z, (m, s)) a.1)) = fun a : Lv d => ques (sm (z, (m, s')) a.1) := funext fun a => by
    rw [ques_eq, ques_eq, hg _ a.2.le]
  have hf : flds d (z, (m, s)) = flds d (z, (m, s')) := funext fun a => congrArg Gift.field (hg _ a.2.le)
  unfold known raw
  rw [hs, hq, hf]

theorem draws_law (C : ∀ a, ChainAt a) {d : ℕ} (h : LevelLaw d) :
    seedLaw.map (fun ζ => (known d ζ, fes d ζ)) = (seedLaw.map (known d)).prod (Measure.infinitePi fun _ : Lv d => feLaw) := by
  have aK := known_meas C d
  have aH := flds_meas C d
  have : IsProbabilityMeasure (seedLaw.map (known d)) := (Measure.isProbabilityMeasure_map_iff aK).2 inferInstance
  have h1 := spare_fresh (aK.prodMk aH) d (known_past d)
  rw [h] at h1
  have mr : Measurable fun ζ : Sd => fun a : Lv d => ζ.2.2 a.1 := measurable_pi_iff.2 fun a => (measurable_pi_apply a.1).comp measurable_snd.snd
  have q := ((MeasurePreserving.id (seedLaw.map (known d))).prod (Gen.zip_law (fun _ : Lv d => levelLaw 0) extLaw)).comp
    (measurePreserving_prodAssoc (seedLaw.map (known d)) (Measure.infinitePi fun _ : Lv d => levelLaw 0) (Measure.infinitePi fun _ : Lv d => extLaw))
  have h2 := q.map_eq
  rw [← h1, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable ((aK.prodMk aH).prodMk mr.aemeasurable)] at h2
  exact h2

/-- Almost every question: known part and fields of the pieces of one draw are independent. -/
theorem ask_fresh (F : Facts) : ∀ᵐ q ∂quLaw, feLaw.map (fun n => (kn (draw (q, n)), kidM (draw (q, n)))) = (feLaw.map fun n => kn (draw (q, n))).prod fldsLaw := by
  have := std_kn
  have := std_flds
  have md := draw_pres.measurable
  have h0 : law.map (fun w => (kn w, kidM w)) = (law.map kn).prod fldsLaw := by
    rw [← draw_law F]
    exact Measure.map_congr ((kidM_eq F).mono fun w hw => Prod.ext rfl hw.symm)
  refine Gen.fibre_law (A := fun z => kn (draw z)) (B := fun z => kidM (draw z)) (kn_meas.comp md) (kidM_meas.comp md) ?_
  have mk : Measurable fun k : Kn => (k.1.1, k) := measurable_fst.fst.prodMk measurable_id
  have : IsProbabilityMeasure (law.map kn) := (Measure.isProbabilityMeasure_map_iff kn_meas.aemeasurable).2 inferInstance
  have h1 := Measure.map_prod_map (law.map kn) fldsLaw mk measurable_id
  rw [Measure.map_id, ← h0, Measure.map_map mk kn_meas, Measure.map_map (mk.prodMap measurable_id) (kn_meas.prodMk kidM_meas), ← draw_pres.map_eq,
    Measure.map_map (mk.comp kn_meas) md, Measure.map_map ((mk.prodMap measurable_id).comp (kn_meas.prodMk kidM_meas)) md] at h1
  exact h1.symm

theorem ques_law : quLaw = law.map ques := by
  rw [← draw_pres.map_eq, Measure.map_map ques_meas draw_pres.measurable]
  exact (measurePreserving_fst (μ := quLaw) (ν := feLaw)).map_eq.symm

/-- The known parts and the fields of the pieces of a generation. -/
theorem gen_law (F : Facts) (C : ∀ a, ChainAt a) {d : ℕ} (h : LevelLaw d) :
    seedLaw.map (fun ζ => ((known d ζ, fun a : Lv d => kn (sm ζ a.1)), fun a : Lv d => kidFld (sm ζ a.1))) =
      (seedLaw.map fun ζ => (known d ζ, fun a : Lv d => kn (sm ζ a.1))).prod (Measure.infinitePi fun _ : Lv d => fldsLaw) := by
  have aK := known_meas C d
  have : IsProbabilityMeasure (seedLaw.map (known d)) := (Measure.isProbabilityMeasure_map_iff aK).2 inferInstance
  have aF : AEMeasurable (fes d) seedLaw := AEMeasurable.of_eval fun a =>
    (aemeasurable_pi_iff.1 (flds_meas C d) a).prodMk ((measurable_pi_apply a.1).comp measurable_snd.snd).aemeasurable
  have md := draw_pres.measurable
  have mA : Measurable fun z => kn (draw z) := kn_meas.comp md
  have mB : Measurable fun z => kidM (draw z) := kidM_meas.comp md
  have mX : ∀ a : Lv d, Measurable fun r : Kd d => r.2 a := fun a => (measurable_pi_apply a).comp measurable_snd
  have k := Gen.family (ι := Lv d) (ρ := seedLaw.map (known d)) (ν := feLaw) (π := fldsLaw) (X := fun a r => r.2 a) mX (A := fun z => kn (draw z))
    (B := fun z => kidM (draw z)) mA mB fun a => by
      have h1 : (seedLaw.map (known d)).map (fun r => r.2 a) ≪ quLaw := by
        rw [AEMeasurable.map_map_of_aemeasurable (mX a).aemeasurable aK, ques_law]
        have h2 := (sm_ac C a.1).2.map ques_meas
        rwa [AEMeasurable.map_map_of_aemeasurable ques_meas.aemeasurable (sm_ac C a.1).1] at h2
      exact ae_of_ae_map (mX a).aemeasurable (h1.ae_le (ask_fresh F))
  have mq : ∀ a : Lv d, Measurable fun z : Kd d × (Lv d → Fe) => (z.1.2 a, z.2 a) := fun a =>
    ((mX a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
  have m1 : Measurable fun z : Kd d × (Lv d → Fe) => (z.1, fun a => kn (draw (z.1.2 a, z.2 a))) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun a => mA.comp (mq a))
  have m2 : Measurable fun z : Kd d × (Lv d → Fe) => fun a => kidM (draw (z.1.2 a, z.2 a)) := measurable_pi_iff.2 fun a => mB.comp (mq a)
  rw [← draws_law C h, AEMeasurable.map_map_of_aemeasurable (m1.prodMk m2).aemeasurable (aK.prodMk aF),
    AEMeasurable.map_map_of_aemeasurable m1.aemeasurable (aK.prodMk aF)] at k
  refine (Measure.map_congr ?_).trans k
  filter_upwards [sm_ae C (kidM_eq F)] with ζ hζ
  exact Prod.ext rfl (funext fun a => hζ a.1)

/-- Parent and number. -/
theorem split_adr (d : ℕ) (b : Lv (d + 1)) : ∃ p : Lv d × ℕ, b.1 = p.1.1 ++ [p.2] := by
  obtain ⟨b, hb⟩ := b
  have h0 : b ≠ [] := by rintro rfl; simp at hb
  exact ⟨(⟨b.dropLast, by rw [List.length_dropLast]; omega⟩, b.getLast h0), (List.dropLast_append_getLast h0).symm⟩

theorem level_zero (C : ∀ a, ChainAt a) : LevelLaw 0 := by
  have := standard_D
  have := standard_fld
  have s1 : StandardBorelSpace (S05.D × P660.Marks) := StandardBorelSpace.prod
  have s2 : StandardBorelSpace (Lv 0 → Fld dWin) := StandardBorelSpace.pi_countable
  have s3 : StandardBorelSpace Sd := inferInstance
  have mc : MeasurePreserving (fun (h : Fld dWin) (_ : Lv 0) => h) (levelLaw 0) (Measure.infinitePi fun _ : Lv 0 => levelLaw 0) := by
    have m : Measurable fun (h : Fld dWin) (_ : Lv 0) => h := measurable_pi_iff.2 fun _ => measurable_id
    refine ⟨m, Measure.eq_infinitePi _ fun s t ht => ?_⟩
    rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have sub : ∀ i j : Lv 0, i = j := fun i j => Subtype.ext ((List.length_eq_zero_iff.1 i.2).trans (List.length_eq_zero_iff.1 j.2).symm)
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have hs : s = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ => sub j i⟩
      subst hs
      rw [Finset.prod_singleton]
      congr 1
      ext h; simp
  have q : MeasurePreserving (fun ζ : Sd => ((ζ.1.1, ζ.2.1), fun _ : Lv 0 => ζ.1.2)) seedLaw
      (((S05.K 2 1).prod P660.marksLaw).prod (Measure.infinitePi fun _ : Lv 0 => levelLaw 0)) :=
    ((MeasurePreserving.id _).prod mc).comp ((P1854.swap_right (S05.K 2 1) (levelLaw 0) P660.marksLaw).comp
      ((MeasurePreserving.id germLaw).prod (measurePreserving_fst (μ := P660.marksLaw) (ν := sparesLaw))))
  have mq : Measurable fun ζ : Sd => (ζ.1.1, ζ.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  have mG : Measurable fun ζ : Sd => fun _ : Lv 0 => ζ.1.2 := measurable_pi_iff.2 fun _ => measurable_fst.snd
  have h1 : seedLaw.map (fun ζ : Sd => (ζ.1.1, ζ.2.1)) = (S05.K 2 1).prod P660.marksLaw := by
    have h := congrArg (Measure.map Prod.fst) q.map_eq
    rw [Measure.map_map measurable_fst q.measurable, Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  have aH := flds_meas C 0
  have eH : ∀ ζ, flds 0 ζ = fun _ => ζ.1.2 := fun ζ => funext fun a => by
    have : a.1 = [] := List.length_eq_zero_iff.1 a.2
    unfold flds gf; rw [this]; rfl
  obtain ⟨w0, -⟩ := (ae_of_all law fun _ => trivial : ∀ᵐ w ∂law, True).exists
  refine P1720.fresh_through mq.aemeasurable mG.aemeasurable (by rw [h1]; exact q.map_eq) (known_meas C 0) aH
    (Ψ := fun e => known 0 ((e.1, w0.1.2.2), (e.2, fun _ => w0.2))) (R := fun _ => id) (fun _ => MeasurePreserving.id _) (ae_of_all _ fun ζ => ?_) (ae_of_all _ eH)
  refine Prod.ext (Prod.ext rfl (funext fun b => absurd b.2 (Nat.not_lt_zero _))) (funext fun a => ?_)
  obtain ⟨a, ha⟩ := a
  obtain rfl := List.length_eq_zero_iff.1 ha
  rfl

theorem level_succ (F : Facts) (C : ∀ a, ChainAt a) {d : ℕ} (h : LevelLaw d) : LevelLaw (d + 1) := by
  have := standard_fld
  have := std_kd d
  have := std_kn
  have s1 : StandardBorelSpace (Lv d → Kn) := StandardBorelSpace.pi_countable
  have s2 : StandardBorelSpace (Kd d × (Lv d → Kn)) := StandardBorelSpace.prod
  have s3 : StandardBorelSpace (Lv (d + 1) → Fld dWin) := StandardBorelSpace.pi_countable
  have s4 : StandardBorelSpace Sd := inferInstance
  choose j hj using split_adr d
  have ji : Function.Injective j := fun b b' e => Subtype.ext ((hj b).trans ((congrArg (fun p : Lv d × ℕ => p.1.1 ++ [p.2]) e).trans (hj b').symm))
  have r1 : MeasurePreserving (MeasurableEquiv.curry (Lv d) ℕ (Fld dWin)).symm (Measure.infinitePi fun _ : Lv d => fldsLaw)
      (Measure.infinitePi fun _ : Lv d × ℕ => levelLaw 0) :=
    ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_curry_symm fun (_ : Lv d) (_ : ℕ) => levelLaw 0⟩
  have r := (Gen.pull_law (levelLaw 0) ji).comp r1
  have aQ : AEMeasurable (fun ζ => (known d ζ, fun a : Lv d => kn (sm ζ a.1))) seedLaw :=
    (known_meas C d).prodMk (AEMeasurable.of_eval fun a => kn_meas.comp_aemeasurable (sm_ac C a.1).1)
  have : IsProbabilityMeasure (seedLaw.map fun ζ => (known d ζ, fun a : Lv d => kn (sm ζ a.1))) := (Measure.isProbabilityMeasure_map_iff aQ).2 inferInstance
  have aB : AEMeasurable (fun ζ => fun a : Lv d => kidFld (sm ζ a.1)) seedLaw := AEMeasurable.of_eval fun a =>
    ((kid_meas F).mono_ac (sm_ac C a.1).2).comp_aemeasurable (sm_ac C a.1).1
  have eH : ∀ ζ, flds (d + 1) ζ = fun b => kidFld (sm ζ (j b).1.1) (j b).2 := fun ζ => funext fun b => by
    unfold flds gf
    rw [hj b, gift_snoc]; rfl
  have k : seedLaw.map (fun ζ => ((known d ζ, fun a : Lv d => kn (sm ζ a.1)), flds (d + 1) ζ)) =
      (seedLaw.map fun ζ => (known d ζ, fun a : Lv d => kn (sm ζ a.1))).prod (Measure.infinitePi fun _ : Lv (d + 1) => levelLaw 0) := by
    have q := (MeasurePreserving.id (seedLaw.map fun ζ => (known d ζ, fun a : Lv d => kn (sm ζ a.1)))).prod r
    have k1 := q.map_eq
    rw [← gen_law F C h, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable (aQ.prodMk aB)] at k1
    rw [← k1]
    exact congrArg (fun G => Measure.map G seedLaw) (funext fun ζ => Prod.ext rfl (eH ζ))
  have hG := sm_ae C F.good
  obtain ⟨ζ0, -⟩ := hG.exists
  let _ : Nonempty Sd := ⟨ζ0⟩
  let Q : Sd → Kd d × (Lv d → Kn) := fun ζ => (known d ζ, fun a : Lv d => kn (sm ζ a.1))
  refine P1720.fresh_through aQ (flds_meas C (d + 1)) k (known_meas C (d + 1)) (flds_meas C (d + 1))
    (Ψ := fun e => known (d + 1) (Function.invFunOn Q {ζ | ∀ a, Good (sm ζ a)} e)) (R := fun _ => id) (fun _ => MeasurePreserving.id _) ?_ (ae_of_all _ fun _ => rfl)
  filter_upwards [hG] with ζ g
  have hx : ∃ ζ' ∈ {ζ | ∀ a, Good (sm ζ a)}, Q ζ' = Q ζ := ⟨ζ, g, rfl⟩
  have g' := Function.invFunOn_mem hx
  have e := Function.invFunOn_eq hx
  set ζ' := Function.invFunOn Q {ζ | ∀ a, Good (sm ζ a)} (Q ζ)
  show known (d + 1) ζ = known (d + 1) ζ'
  have hr : raw (d + 1) ζ = raw (d + 1) ζ' := by
    have e1 : raw d ζ' = raw d ζ := congrArg (fun q : Kd d × (Lv d → Kn) => q.1.1) e
    refine Prod.ext (congrArg Prod.fst e1).symm (funext fun b => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 b.2 with hb | hb
    · exact (congrFun (congrArg Prod.snd e1) ⟨b.1, hb⟩).symm
    · exact (congrFun (congrArg (fun q : Kd d × (Lv d → Kn) => q.2) e) ⟨b.1, hb⟩).symm
  exact Prod.ext hr (funext fun a => ques_same g g' hr a.1 a.2.le)

/-- **The fields of a generation are free and independent of all what is known before.** -/
theorem level_law (F : Facts) (C : ∀ a, ChainAt a) (d : ℕ) : LevelLaw d := by
  induction d with
  | zero => exact level_zero C
  | succ d ih => exact level_succ F C ih

end CriticalFK.P1941
#print axioms CriticalFK.P1941.level_law
