import CriticalFK.P1940Rims

/-! P1940, part 8: **the places of the targets have no singular part**: one mark is drawn again. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940
open P1854 P650
open P908 (Coord toCoord)

theorem unif_eq : P1854.unif = P475.un := (Measure.restrict_congr_set Ioo_ae_eq_Ico).symm

/-! ### One mark is drawn again -/

theorem put_law (e : List ℕ × ℕ) : MeasurePreserving (fun p : P660.Marks × ℝ => P660.put p.1 e p.2) (P660.marksLaw.prod P1854.unif) P660.marksLaw := by
  set N := Measure.infinitePi fun _ : ℕ => P1854.unif
  have A : MeasurePreserving (fun p : P660.Marks × (ℕ → ℝ) => Function.update p.1 e.1 p.2) (P660.marksLaw.prod N) P660.marksLaw :=
    ⟨P660.measurable_update e.1, P660.resample_one N e.1⟩
  have B : MeasurePreserving (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 e.2 p.2) (N.prod P1854.unif) N :=
    ⟨P660.measurable_update e.2, P660.resample_one P1854.unif e.2⟩
  have C := A.comp (((MeasurePreserving.id P660.marksLaw).prod B).comp (measurePreserving_prodAssoc P660.marksLaw N P1854.unif))
  have D := A.prod (MeasurePreserving.id P1854.unif)
  refine ⟨P660.measurable_put e, ?_⟩
  rw [← D.map_eq, Measure.map_map (P660.measurable_put e) D.measurable]
  refine Eq.trans ?_ C.map_eq
  congr 1
  funext p
  show P660.put (Function.update p.1.1 e.1 p.1.2) e p.2 = Function.update p.1.1 e.1 (Function.update p.1.2 e.2 p.2)
  simp [P660.put]

theorem putS_law (e : List ℕ × ℕ) : MeasurePreserving (fun p : P1854.Seed × ℝ => putS p.1 e p.2) (seedLaw.prod P1854.unif) seedLaw := by
  have k1 := measurePreserving_prodAssoc germLaw tapeLaw P1854.unif
  have q1 := measurePreserving_prodAssoc P660.marksLaw sparesLaw P1854.unif
  have q2 := (MeasurePreserving.id P660.marksLaw).prod (Measure.measurePreserving_swap (μ := sparesLaw) (ν := P1854.unif))
  have q3 := (measurePreserving_prodAssoc P660.marksLaw P1854.unif sparesLaw).symm
  have k2 := ((put_law e).prod (MeasurePreserving.id sparesLaw)).comp (q3.comp (q2.comp q1))
  exact ((MeasurePreserving.id germLaw).prod k2).comp k1

section
variable {a : List ℕ} (h : Core a) (W : ∀ᵐ ζ ∂seedLaw, Walk ζ a)

theorem entry_meas (c : List ℕ) (k : ℕ) : Measurable fun ζ : P1854.Seed => ζ.2.1 c k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply c).comp measurable_snd.fst)

theorem elig_meas (c : List ℕ) (l : ℕ) : MeasurableSet {r : Info | r.1.1.1 = c ∧ P652.Elig r.1.1 r.2 l} := by
  have m : Measurable fun r : Info => r.2 r.1.1.1 (l+1) := (P652.measurable_entry (l+1)).comp (measurable_fst.fst.prodMk measurable_snd)
  exact (measurable_fst.fst.fst (measurableSet_singleton c)).inter
    ((measurableSet_lt measurable_fst.fst.snd.fst m).inter (measurableSet_lt m measurable_fst.fst.snd.snd.fst))

include h W

/-- **One mark.** y: data which do not see the mark l of the rim c. -/
theorem one_mark (c : List ℕ) (l : ℕ) {Y : Type} [MeasurableSpace Y] {y : P1854.Seed → Y} (my : AEMeasurable y seedLaw)
    (hy : ∀ ζ x, G (putS ζ (c,l+1) x) a = G ζ a → y (putS ζ (c,l+1) x) = y ζ) {N : Set (ℝ × Y)} (mN : MeasurableSet N)
    (hN : (P1854.unif.prod (seedLaw.map y)) N = 0) :
    ∀ᵐ ζ ∂seedLaw, (G ζ a).rim.birth = c → (G ζ a).Left ζ.2.1 l → (ζ.2.1 c (l+1),y ζ) ∉ N := by
  have : IsProbabilityMeasure (seedLaw.map y) := (Measure.isProbabilityMeasure_map_iff my).2 inferInstance
  set f : P1854.Seed → Info × (ℝ × Y) := fun ζ => (info a ζ,(ζ.2.1 c (l+1),y ζ))
  have mf : AEMeasurable f seedLaw := h.mi.prodMk ((entry_meas c (l+1)).aemeasurable.prodMk my)
  set H := {r : Info | r.1.1.1 = c ∧ P652.Elig r.1.1 r.2 l}
  have nS : NullMeasurableSet (f ⁻¹' H ×ˢ N) seedLaw := mf.nullMeasurableSet_preimage ((elig_meas c l).prod mN)
  have q := putS_law (c,l+1)
  have z : seedLaw (f ⁻¹' H ×ˢ N) = 0 := by
    rw [← q.measure_preimage nS]
    have t : MeasurePreserving Prod.swap (seedLaw.prod P1854.unif) (P1854.unif.prod seedLaw) := Measure.measurePreserving_swap
    have e : (P1854.unif.prod seedLaw).map (fun z : ℝ × P1854.Seed => (z.1,y z.2)) = P1854.unif.prod (seedLaw.map y) := by
      have k := map_prod_ae (μ := P1854.unif) (ν := seedLaw) (f := id) (g := y) aemeasurable_id my
      rw [Measure.map_id] at k; exact k
    have a1 : AEMeasurable (fun z : ℝ × P1854.Seed => (z.1,y z.2)) (P1854.unif.prod seedLaw) :=
      measurable_fst.aemeasurable.prodMk (my.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have a2 : ∀ᵐ z ∂P1854.unif.prod seedLaw, (z.1,y z.2) ∉ N := by
      rw [← e] at hN
      exact ae_of_ae_map a1 (measure_eq_zero_iff_ae_notMem.1 hN)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [t.quasiMeasurePreserving.ae a2, q.quasiMeasurePreserving.ae W] with p b1 b2 b3
    obtain ⟨⟨c1, c2⟩, c3⟩ := b3
    set ζ' := putS p.1 (c,l+1) p.2 with hζ
    have c1' : (G ζ' a).rim.birth = c := c1
    have k := gift_put ζ' (p.1.2.1 c (l+1)) a (later_of a b2 c2)
    rw [c1', hζ, putS_back p.1 (c,l+1) p.2] at k
    have k2 := hy p.1 p.2 k.symm
    refine b1 ?_
    have c4 : (ζ'.2.1 c (l+1),y ζ') ∈ N := c3
    rw [hζ, k2] at c4
    have c5 : (putS p.1 (c,l+1) p.2).2.1 c (l+1) = p.2 := P660.put_same _ (c,l+1) _
    rw [c5] at c4
    exact c4
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with ζ hζ h1 h2 h3
  exact hζ ⟨⟨h1, h2⟩, h3⟩
end

/-! ### Affine images -/

theorem un_zero {E : Set ℝ} : P475.un E = 0 ↔ volume (E ∩ Ioo (0 : ℝ) 1) = 0 := by rw [Measure.restrict_apply' measurableSet_Ioo]

theorem own_null {E : Set ℝ} (hE : P475.un E = 0) (c : Coord) (hc : 0 < c.2.2.2.2) : P1854.unif {x | P652.ownC c x ∈ E ∩ Ioo (0 : ℝ) 1} = 0 :=
  P660.affine_null (un_zero.1 hE) c.2.2.2.1 hc.ne'

abbrev Cod := Coord × ℝ × Bool
def cod (a : List ℕ) (ζ : P1854.Seed) : Cod := (info a ζ).1
/-- The position x of the rim is a good place in the set E. -/
def At (c : Cod) (x : ℝ) (E : Set ℝ) : Prop := 0 < c.1.2.2.2.2 ∧ P652.ownC c.1 x ∈ E ∩ Ioo (0 : ℝ) 1

theorem at_null (c : Cod) {E : Set ℝ} (hE : P475.un E = 0) : P1854.unif {x | At c x E} = 0 := by
  by_cases hc : 0 < c.1.2.2.2.2
  · exact measure_mono_null (fun x hx => hx.2) (own_null hE c.1 hc)
  · exact measure_mono_null (fun x hx => absurd hx.1 hc) measure_empty

section
variable {a : List ℕ} (h : Core a) (W : ∀ᵐ ζ ∂seedLaw, Walk ζ a)
include h

theorem Core.mc : AEMeasurable (cod a) seedLaw := measurable_fst.comp_aemeasurable h.mi
theorem Core.mz : AEMeasurable (fun ζ => (G ζ a).size) seedLaw := measurable_snd.fst.comp_aemeasurable h.mc

include W

/-- **The place of one target**, with the length. -/
theorem one_place {N : Set (ℝ × ℝ)} (mN : MeasurableSet N) (hN : (P475.un.prod (seedLaw.map fun ζ => (G ζ a).size)) N = 0) :
    ∀ᵐ ζ ∂seedLaw, ∀ l, (G ζ a).Left ζ.2.1 l → ((G ζ a).place ζ.2.1 l,(G ζ a).size) ∉ N := by
  have : IsProbabilityMeasure (seedLaw.map fun ζ => (G ζ a).size) := (Measure.isProbabilityMeasure_map_iff h.mz).2 inferInstance
  have : IsProbabilityMeasure (seedLaw.map (cod a)) := (Measure.isProbabilityMeasure_map_iff h.mc).2 inferInstance
  set N' : Set (ℝ × Cod) := {q | At q.2 q.1 {u | (u,q.2.2.1) ∈ N}}
  have mo : Measurable fun q : ℝ × Cod => P652.ownC q.2.1 q.1 := P652.measurable_own.comp (measurable_snd.fst.prodMk measurable_fst)
  have mN' : MeasurableSet N' := (measurableSet_lt measurable_const (measurable_snd.fst.snd.snd.snd.snd)).inter
    (((mo.prodMk measurable_snd.snd.fst) mN).inter (mo measurableSet_Ioo))
  have z : (P1854.unif.prod (seedLaw.map (cod a))) N' = 0 := by
    rw [Measure.prod_apply_symm mN', lintegral_eq_zero_iff (measurable_measure_prodMk_right mN')]
    have k : ∀ᵐ s ∂seedLaw.map (fun ζ => (G ζ a).size), P475.un {u | (u,s) ∈ N} = 0 := by
      rw [Measure.prod_apply_symm mN, lintegral_eq_zero_iff (measurable_measure_prodMk_right mN)] at hN
      exact hN
    have e : seedLaw.map (fun ζ => (G ζ a).size) = (seedLaw.map (cod a)).map fun c => c.2.1 := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.fst.aemeasurable h.mc]; rfl
    rw [e] at k
    filter_upwards [ae_of_ae_map measurable_snd.fst.aemeasurable k] with c hc
    exact at_null c hc
  have k : ∀ᵐ ζ ∂seedLaw, ∀ (c : List ℕ) (l : ℕ), (G ζ a).rim.birth = c → (G ζ a).Left ζ.2.1 l → (ζ.2.1 c (l+1),cod a ζ) ∉ N' :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun l => one_mark h W c l h.mc (fun ζ x hg => by
      show (toCoord (G _ a).rim,(G _ a).size,(G _ a).plus) = (toCoord (G ζ a).rim,(G ζ a).size,(G ζ a).plus)
      rw [hg]) mN' z
  filter_upwards [k, W] with ζ h1 h2 l hl hn
  obtain ⟨r1, r2⟩ := rate_pos a h2
  exact h1 _ l rfl hl ⟨r1, hn, r2 _ hl⟩

/-- **The places of two targets**, with the length. -/
theorem two_places {N : Set ((ℝ × ℝ) × ℝ)} (mN : MeasurableSet N) (hN : ((P475.un.prod P475.un).prod (seedLaw.map fun ζ => (G ζ a).size)) N = 0) :
    ∀ᵐ ζ ∂seedLaw, ∀ k l, k ≠ l → (G ζ a).Left ζ.2.1 k → (G ζ a).Left ζ.2.1 l →
      (((G ζ a).place ζ.2.1 k,(G ζ a).place ζ.2.1 l),(G ζ a).size) ∉ N := by
  have : IsProbabilityMeasure (seedLaw.map fun ζ => (G ζ a).size) := (Measure.isProbabilityMeasure_map_iff h.mz).2 inferInstance
  set N2 : Set (ℝ × (ℝ × ℝ)) := {q | ((q.2.1,q.1),q.2.2) ∈ N}
  have mN2 : MeasurableSet N2 := ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd) mN
  -- places of the first target for which the second one is not typical
  set B : Set (ℝ × ℝ) := {q | P475.un {u | (u,q) ∈ N2} ≠ 0}
  have mB : MeasurableSet B := (measurable_measure_prodMk_right mN2) (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hB : (P475.un.prod (seedLaw.map fun ζ => (G ζ a).size)) B = 0 := by
    have q : MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => (z.1.2,(z.1.1,z.2))) ((P475.un.prod P475.un).prod (seedLaw.map fun ζ => (G ζ a).size))
        (P475.un.prod (P475.un.prod (seedLaw.map fun ζ => (G ζ a).size))) :=
      (measurePreserving_prodAssoc _ _ _).comp ((Measure.measurePreserving_swap (μ := P475.un) (ν := P475.un)).prod (MeasurePreserving.id _))
    have z : (P475.un.prod (P475.un.prod (seedLaw.map fun ζ => (G ζ a).size))) N2 = 0 := by
      rw [← q.measure_preimage mN2.nullMeasurableSet]; exact hN
    rw [Measure.prod_apply_symm mN2, lintegral_eq_zero_iff (measurable_measure_prodMk_right mN2)] at z
    exact z
  -- the second target, for a typical place of the first one
  set N3 : Set (ℝ × (ℝ × Cod)) := {q | (P652.ownC q.2.2.1 q.2.1,q.2.2.2.1) ∉ B ∧ At q.2.2 q.1 {u | (u,(P652.ownC q.2.2.1 q.2.1,q.2.2.2.1)) ∈ N2}}
  have m1 : Measurable fun q : ℝ × (ℝ × Cod) => P652.ownC q.2.2.1 q.2.1 := P652.measurable_own.comp (measurable_snd.snd.fst.prodMk measurable_snd.fst)
  have m2 : Measurable fun q : ℝ × (ℝ × Cod) => P652.ownC q.2.2.1 q.1 := P652.measurable_own.comp (measurable_snd.snd.fst.prodMk measurable_fst)
  have m3 : Measurable fun q : ℝ × (ℝ × Cod) => (P652.ownC q.2.2.1 q.2.1,q.2.2.2.1) := m1.prodMk measurable_snd.snd.snd.fst
  have mN3 : MeasurableSet N3 := (m3 mB.compl).inter ((measurableSet_lt measurable_const (measurable_snd.snd.fst.snd.snd.snd.snd)).inter
    (((m2.prodMk m3) mN2).inter (m2 measurableSet_Ioo)))
  have z3 : ∀ (c : List ℕ) (k : ℕ), (P1854.unif.prod (seedLaw.map fun ζ => (ζ.2.1 c (k+1),cod a ζ))) N3 = 0 := fun c k => by
    have : IsProbabilityMeasure (seedLaw.map fun ζ => (ζ.2.1 c (k+1),cod a ζ)) :=
      (Measure.isProbabilityMeasure_map_iff ((entry_meas c (k+1)).aemeasurable.prodMk h.mc)).2 inferInstance
    rw [Measure.prod_apply_symm mN3, lintegral_eq_zero_iff (measurable_measure_prodMk_right mN3)]
    refine Eventually.of_forall fun q => ?_
    by_cases hq : (P652.ownC q.2.1 q.1,q.2.2.1) ∈ B
    · exact measure_mono_null (fun x hx => absurd hq hx.1) measure_empty
    · exact measure_mono_null (fun x hx => hx.2) (at_null q.2 (not_not.1 hq))
  have k3 : ∀ᵐ ζ ∂seedLaw, ∀ (c : List ℕ) (k l : ℕ), k ≠ l → (G ζ a).rim.birth = c → (G ζ a).Left ζ.2.1 l → (ζ.2.1 c (l+1),(ζ.2.1 c (k+1),cod a ζ)) ∉ N3 :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun k => ae_all_iff.2 fun l => by
      by_cases hkl : k = l
      · exact Eventually.of_forall fun ζ h1 => absurd hkl h1
      · filter_upwards [one_mark h W c l ((entry_meas c (k+1)).aemeasurable.prodMk h.mc) (fun ζ x hg => by
          refine Prod.ext (P660.put_ne _ _ (by simpa using hkl)) ?_
          show (toCoord (G _ a).rim,(G _ a).size,(G _ a).plus) = (toCoord (G ζ a).rim,(G ζ a).size,(G ζ a).plus)
          rw [hg]) mN3 (z3 c k)] with ζ h1 _ using h1
  filter_upwards [k3, W, one_place h W mB hB] with ζ h1 h2 h3 k l hkl hk hl hn
  obtain ⟨r1, r2⟩ := rate_pos a h2
  exact h1 _ k l hkl rfl hl ⟨h3 k hk, r1, hn, r2 _ hl⟩
end

end CriticalFK.P1940
