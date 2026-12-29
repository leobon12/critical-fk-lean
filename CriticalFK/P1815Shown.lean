import CriticalFK.P1815Law

/-! P1815, part 12: **what a pool shows** (`told_ae`): for almost every sample with its pool, sources, targets and root point in every level of the spot are functions of the
lengths there, of the names, and of the seeds (`Told`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1759 (Spot Base level Apart isPresent)
open K13 (Data)

/-- The Borel versions are right for the base b at the spot a, names are different, and the blue root caller is there. -/
structure Fits (R : Reader) (N : Spot → ℕ → Base → ℕ → ℕ) (a : Spot) (b : Base) : Prop where
  pr : ∀ n, b ∈ R.pr n ↔ isPresent b n
  nm : ∀ k n, R.nm a k n b = N a k b n
  apart : ∀ k n m, isPresent b n → isPresent b m → n ≠ m → len b n (lev a k) ≠ 0 → len b m (lev a k) ≠ 0 → N a k b n ≠ N a k b m
  rt : R.rt b = K13.rootCaller (K13.withBase b) true
  root : isPresent b (R.rt b)

section Act
variable {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {a : Spot} {b : Base} (F : Fits R N a b)
include F

theorem Fits.act_iff {k m n : ℕ} : R.Act a k m b n ↔ isPresent b n ∧ N a k b n = m ∧ len b n (lev a k) ≠ 0 := by
  unfold Reader.Act; rw [F.pr, F.nm]

theorem Fits.unique {k m n n' : ℕ} (h : R.Act a k m b n) (h' : R.Act a k m b n') : n = n' := by
  rw [F.act_iff] at h h'
  by_contra hn
  exact F.apart k n n' h.1 h'.1 hn h.2.2 h'.2.2 (h.2.1.trans h'.2.1.symm)

theorem Fits.least {k m n : ℕ} (h : R.Act a k m b n) : P598.least (R.Act a k m b) = n := F.unique (P598.least_spec ⟨n,h⟩) h

theorem Fits.src {k m n : ℕ} (h : R.Act a k m b n) : R.cls a b (.inl (k,m)) = .src n := by
  unfold Reader.cls; dsimp only; rw [ite_eq_left ⟨n,h⟩, F.least h]
theorem Fits.tgt {k m n : ℕ} (h : R.Act a k m b n) : R.cls a b (.inr (.inl (k,m))) = .tgt n := by
  unfold Reader.cls; dsimp only; rw [ite_eq_left ⟨n,h⟩, F.least h]
end Act

/-- Callers have length, or all their points are the pole. -/
structure Heavy (R : Reader) (b : Base) : Prop where
  mass : ∀ n, isPresent b n → len b n univ ≠ 0 ∨ ∀ z, (K13.quantum (K13.withBase b) n).embed z = pole
  root : len b (R.rt b) univ ≠ 0

/-! ### Coordinates of the ends -/

section Coord
variable {S : Type} [MeasurableSpace S] {e₀ : S} {ν : ℕ → Measure S} {νr : Measure S} {W : Measure (Pts S)} (hW : Ends e₀ ν νr W)
include hW

theorem Ends.src {n : ℕ} (h : ν n univ ≠ 0) {p : S → Prop} (hp : ∀ᵐ x ∂nrm e₀ (ν n), p x) : ∀ᵐ ω ∂W, p (ω.1 n).1 := by
  obtain ⟨σ,τ,σr,i1,i2,i3,rfl,h1,-⟩ := hW.ex
  rw [← (h1 n h).1] at hp
  have q1 := (Measure.quasiMeasurePreserving_fst (μ := σ n) (ν := τ n)).ae hp
  have q2 := (measurePreserving_eval_infinitePi (fun n => (σ n).prod (τ n)) n).quasiMeasurePreserving.ae q1
  exact (Measure.quasiMeasurePreserving_fst (μ := Measure.infinitePi fun n => (σ n).prod (τ n)) (ν := σr)).ae q2

theorem Ends.tgt {n : ℕ} (h : ν n univ ≠ 0) {p : (ℕ → S) → Prop} (hp : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => nrm e₀ (ν n)), p x) : ∀ᵐ ω ∂W, p (ω.1 n).2 := by
  obtain ⟨σ,τ,σr,i1,i2,i3,rfl,h1,-⟩ := hW.ex
  rw [← (h1 n h).2] at hp
  have q1 := (Measure.quasiMeasurePreserving_snd (μ := σ n) (ν := τ n)).ae hp
  have q2 := (measurePreserving_eval_infinitePi (fun n => (σ n).prod (τ n)) n).quasiMeasurePreserving.ae q1
  exact (Measure.quasiMeasurePreserving_fst (μ := Measure.infinitePi fun n => (σ n).prod (τ n)) (ν := σr)).ae q2

theorem Ends.root (h : νr univ ≠ 0) {p : S → Prop} (hp : ∀ᵐ x ∂nrm e₀ νr, p x) : ∀ᵐ ω ∂W, p ω.2 := by
  obtain ⟨σ,τ,σr,i1,i2,i3,rfl,-,h1⟩ := hW.ex
  rw [← h1 h] at hp
  exact (Measure.quasiMeasurePreserving_snd (μ := Measure.infinitePi fun n => (σ n).prod (τ n)) (ν := σr)).ae hp
end Coord

/-! ### Events of one seed -/

theorem alone_grid (a : Spot) : Grid fun (_ : Unit) => lev a where
  meas := fun _ k => lev_meas a k
  mono := fun _ _ _ hk => lev_mono a hk
  disj := fun i j _ _ hij => absurd (Subsingleton.elim i j) hij

/-- Lengths of caller n in the levels. -/
def lens (a : Spot) (b : Base) (n k : ℕ) : Measure Pl := (len b n).restrict (lev a k)

/-- One seed shows a point. -/
def Point (a : Spot) (k : ℕ) (ν : Measure Pl) (x : Pl) (t : ℝ) : Prop :=
  x ∈ lev a k → ν (lev a k) ≠ 0 ∧ (sb a k).F (ν.restrict (lev a k),t) = shell pole (prev (lev a) k) x
/-- One seed shows a list, given the list in the level before. -/
def List' (a : Spot) (k : ℕ) (ν : Measure Pl) (y : ℕ → Pl) (t : ℝ) : Prop :=
  (ν (lev a k) = 0 → ∀ i, y i ∉ lev a k) ∧
  (ν (lev a k) ≠ 0 → (tb a k).F ((ν.restrict (lev a k),sub pole (prev (lev a) k) (code y)),t) = sub pole (lev a k) (code y))

theorem point_meas (a : Spot) (k : ℕ) : MeasurableSet {p : (Measure Pl × Pl) × ℝ | Point a k p.1.1 p.1.2 p.2} := by
  have h1 : MeasurableSet {p : (Measure Pl × Pl) × ℝ | p.1.2 ∈ lev a k} := measurable_fst.snd (lev_meas a k)
  have h2 : MeasurableSet {p : (Measure Pl × Pl) × ℝ | p.1.1 (lev a k) ≠ 0} := ((Measure.measurable_coe (lev_meas a k)).comp measurable_fst.fst) (measurableSet_singleton 0).compl
  have h3 : MeasurableSet {p : (Measure Pl × Pl) × ℝ | (sb a k).F (p.1.1.restrict (lev a k),p.2) = shell pole (prev (lev a) k) p.1.2} :=
    measurableSet_eq_fun ((sb a k).meas.comp (((restrict_meas (lev_meas a k)).comp measurable_fst.fst).prodMk measurable_snd))
      ((shell_meas pole (prev_measurable (lev_meas a) k)).comp measurable_fst.snd)
  have e : {p : (Measure Pl × Pl) × ℝ | Point a k p.1.1 p.1.2 p.2} = {p | p.1.2 ∈ lev a k}ᶜ ∪ ({p | p.1.1 (lev a k) ≠ 0} ∩ {p | (sb a k).F (p.1.1.restrict (lev a k),p.2) = shell pole (prev (lev a) k) p.1.2}) := by
    ext p; exact imp_iff_not_or
  rw [e]; exact h1.compl.union (h2.inter h3)

theorem list_meas (a : Spot) (k : ℕ) : MeasurableSet {p : (Measure Pl × (ℕ → Pl)) × ℝ | List' a k p.1.1 p.1.2 p.2} := by
  have h2 : MeasurableSet {p : (Measure Pl × (ℕ → Pl)) × ℝ | p.1.1 (lev a k) = 0} := ((Measure.measurable_coe (lev_meas a k)).comp measurable_fst.fst) (measurableSet_singleton 0)
  have h1 : MeasurableSet {p : (Measure Pl × (ℕ → Pl)) × ℝ | ∀ i, p.1.2 i ∉ lev a k} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have m : Measurable fun p : (Measure Pl × (ℕ → Pl)) × ℝ => p.1.2 i := (measurable_pi_apply i).comp measurable_fst.snd
    exact m (lev_meas a k).compl
  have mc : Measurable fun p : (Measure Pl × (ℕ → Pl)) × ℝ => code p.1.2 := code_meas.comp measurable_fst.snd
  have h3 : MeasurableSet {p : (Measure Pl × (ℕ → Pl)) × ℝ | (tb a k).F ((p.1.1.restrict (lev a k),sub pole (prev (lev a) k) (code p.1.2)),p.2) = sub pole (lev a k) (code p.1.2)} :=
    measurableSet_eq_fun ((tb a k).meas.comp ((((restrict_meas (lev_meas a k)).comp measurable_fst.fst).prodMk ((sub_meas pole (prev_measurable (lev_meas a) k)).comp mc)).prodMk measurable_snd))
      ((sub_meas pole (lev_meas a k)).comp mc)
  have e : {p : (Measure Pl × (ℕ → Pl)) × ℝ | List' a k p.1.1 p.1.2 p.2} = ({p | p.1.1 (lev a k) = 0}ᶜ ∪ {p | ∀ i, p.1.2 i ∉ lev a k}) ∩
      ({p | p.1.1 (lev a k) = 0} ∪ {p | (tb a k).F ((p.1.1.restrict (lev a k),sub pole (prev (lev a) k) (code p.1.2)),p.2) = sub pole (lev a k) (code p.1.2)}) := by
    ext p; exact and_congr imp_iff_not_or (by rw [ne_eq, ← or_iff_not_imp_left]; rfl)
  rw [e]; exact (h2.compl.union h1).inter (h2.union h3)

/-! ### Almost surely, for one base -/

section OneBase
variable {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {a : Spot} {b : Base} (F : Fits R N a b) (Hv : Heavy R b)
include F Hv

theorem ends_at : Ends pole (len b) (len b (R.rt b)) ((K13.freshLaw b).map (pts b)) := by rw [F.rt]; exact ends_law b

theorem pole_all {n : ℕ} (h : ∀ z, (K13.quantum (K13.withBase b) n).embed z = pole) :
    ∀ᵐ ω ∂(K13.freshLaw b).map (pts b), (ω.1 n).1 = pole ∧ ∀ i, (ω.1 n).2 i = pole := by
  have m : MeasurableSet {ω : Pts Pl | (ω.1 n).1 = pole ∧ ∀ i, (ω.1 n).2 i = pole} := by
    have h1 : Measurable fun ω : Pts Pl => ω.1 n := (measurable_pi_apply n).comp measurable_fst
    have h2 : ∀ i, Measurable fun ω : Pts Pl => (ω.1 n).2 i := fun i => (measurable_pi_apply i).comp h1.snd
    have h3 : MeasurableSet {ω : Pts Pl | ∀ i, (ω.1 n).2 i = pole} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => h2 i (measurableSet_singleton pole)
    exact (h1.fst (measurableSet_singleton pole)).inter h3
  refine (ae_map_iff (pts_meas.comp measurable_prodMk_left).aemeasurable m).2 (ae_of_all _ fun s => ⟨h _,fun i => h _⟩)

theorem lev_pole (a : Spot) (k : ℕ) : (pole : Pl) ∉ lev a k := P1868.pole_outside _

theorem src_ae {n k m : ℕ} (hn : b ∈ R.pr n) (hm : R.nm a k n b = m) :
    ∀ᵐ ω ∂(K13.freshLaw b).map (pts b), ∀ᵐ t ∂(R.seed a b ω (.inl (k,m))), Point a k (len b n) (ω.1 n).1 t := by
  rcases Hv.mass n ((F.pr n).1 hn) with h | h
  · have h1 := point_read pole (alone_grid a) (fun _ => sb a) h () k
    filter_upwards [(ends_at F Hv).src h h1] with ω hω
    by_cases hx : (ω.1 n).1 ∈ lev a k
    · obtain ⟨h2,h3⟩ := hω hx
      have e : R.seed a b ω (.inl (k,m)) = plaw (A := fun _ : Unit => lev a) pole (fun _ => sb a) (len b n) () k (ω.1 n).1 := by
        unfold Reader.seed; rw [F.src ⟨hn,hm,h2⟩]; rfl
      rw [e]
      exact h3.mono fun t ht _ => ⟨h2,ht⟩
    · exact ae_of_all _ fun t h => absurd h hx
  · filter_upwards [pole_all F Hv h] with ω hω
    exact ae_of_all _ fun t h => absurd (hω.1 ▸ h) (lev_pole F Hv a k)

theorem tgt_ae {n k m : ℕ} (hn : b ∈ R.pr n) (hm : R.nm a k n b = m) :
    ∀ᵐ ω ∂(K13.freshLaw b).map (pts b), ∀ᵐ t ∂(R.seed a b ω (.inr (.inl (k,m)))), List' a k (len b n) (ω.1 n).2 t := by
  rcases Hv.mass n ((F.pr n).1 hn) with h | h
  · by_cases h2 : len b n (lev a k) = 0
    · filter_upwards [(ends_at F Hv).tgt h (list_off pole (alone_grid a) h (i := ()) h2)] with ω hω
      exact ae_of_all _ fun t => ⟨fun _ => hω,fun h => absurd h2 h⟩
    · filter_upwards [(ends_at F Hv).tgt h (list_read pole (alone_grid a) (fun _ => tb a) (i := ()) h2)] with ω hω
      have e : R.seed a b ω (.inr (.inl (k,m))) = tlaw (A := fun _ : Unit => lev a) pole (fun _ => tb a) (len b n) () k (code (ω.1 n).2) := by
        unfold Reader.seed; rw [F.tgt ⟨hn,hm,h2⟩]; rfl
      rw [e]
      exact hω.mono fun t ht => ⟨fun h => absurd h h2,fun _ => ht⟩
  · have h2 : len b n (lev a k) = 0 := by
      unfold len
      rw [Measure.map_apply (embed_meas b n) (lev_meas a k)]
      convert measure_empty (μ := K13.rim (K13.withBase b) n) using 2
      exact eq_empty_of_forall_notMem fun z hz => lev_pole F Hv a k (h z ▸ hz)
    filter_upwards [pole_all F Hv h] with ω hω
    exact ae_of_all _ fun t => ⟨fun _ i hi => lev_pole F Hv a k (hω.2 i ▸ hi),fun h => absurd h2 h⟩

theorem root_ae (k : ℕ) : ∀ᵐ ω ∂(K13.freshLaw b).map (pts b), ∀ᵐ t ∂(R.seed a b ω (.inr (.inr k))), Point a k (len b (R.rt b)) ω.2 t := by
  have h1 := point_read pole (alone_grid a) (fun _ => sb a) Hv.root () k
  filter_upwards [(ends_at F Hv).root Hv.root h1] with ω hω
  by_cases hx : ω.2 ∈ lev a k
  · obtain ⟨h2,h3⟩ := hω hx
    have e : R.seed a b ω (.inr (.inr k)) = plaw (A := fun _ : Unit => lev a) pole (fun _ => sb a) (len b (R.rt b)) () k ω.2 := by
      unfold Reader.seed Reader.cls; dsimp only; rw [ite_eq_left h2]; rfl
    rw [e]
    exact h3.mono fun t ht _ => ⟨h2,ht⟩
  · exact ae_of_all _ fun t h => absurd h hx

end OneBase

/-! ### Almost surely, for samples with their pools -/

/-- What the seeds σ show in the spot a. -/
structure Told (R : Reader) (a : Spot) (b : Base) (ω : Pts Pl) (σ : J₀ → ℝ) : Prop where
  src : ∀ n, b ∈ R.pr n → ∀ K, (ω.1 n).1 ∈ lev a K → len b n (lev a K) ≠ 0 ∧ (ω.1 n).1 = pread pole (sb a) (lens a b n) (fun k => σ (.inl (k,R.nm a k n b))) K
  tgt : ∀ n, b ∈ R.pr n → ∀ K, sub pole (lev a K) (code (ω.1 n).2) = tread pole (tb a) (lens a b n) (fun k => σ (.inr (.inl (k,R.nm a k n b)))) K
  root : ∀ K, ω.2 ∈ lev a K → len b (R.rt b) (lev a K) ≠ 0 ∧ ω.2 = pread pole (sb a) (lens a b (R.rt b)) (fun k => σ (.inr (.inr k))) K

theorem told_of {R : Reader} {a : Spot} {b : Base} {ω : Pts Pl} {σ : J₀ → ℝ}
    (h1 : ∀ n k m, b ∈ R.pr n → R.nm a k n b = m → Point a k (len b n) (ω.1 n).1 (σ (.inl (k,m))))
    (h2 : ∀ n k m, b ∈ R.pr n → R.nm a k n b = m → List' a k (len b n) (ω.1 n).2 (σ (.inr (.inl (k,m)))))
    (h3 : ∀ k, Point a k (len b (R.rt b)) ω.2 (σ (.inr (.inr k)))) : Told R a b ω σ where
  src := fun n hn K hx => ⟨(h1 n K _ hn rfl hx).1,(pread_eq pole (sb a) (fun k _ hk => (h1 n k _ hn rfl hk).2) hx).symm⟩
  tgt := fun n hn K => by
    refine (tread_eq pole (tb a) (fun k _ h i hi => ?_) fun k _ h => ?_).symm
    · unfold lens at h; rw [Measure.restrict_apply_univ] at h
      exact (h2 n k _ hn rfl).1 h i hi.2
    · unfold lens at h; rw [Measure.restrict_apply_univ] at h
      exact (h2 n k _ hn rfl).2 h
  root := fun K hx => ⟨(h3 K hx).1,(pread_eq pole (sb a) (fun k _ hk => (h3 k hk).2) hx).symm⟩

section Joint
variable (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {Ω : Type} [MeasurableSpace Ω] {κ : I01.SurfaceKind} {x : I01.RawSurfaceData Ω} (hx : I01.IsSurface κ x)
variable {q : Kernel K13.Input Data} (hq : K13.IsExploration q (I01.inputLaw x)) (R : Reader) (a : Spot)
include hC h6 hx hq

/-- An event of base, ends and one seed. -/
theorem seeds_ae (j : J₀) {T : Set ((Base × Pts Pl) × ℝ)} (mT : MeasurableSet T)
    (h : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, ∀ᵐ ω ∂(K13.freshLaw u.2).map (pts u.2), ∀ᵐ t ∂(R.seed a u.2 ω j), ((u.2,ω),t) ∈ T) :
    ∀ᵐ r ∂(K13.jointInput x q) ⊗ₘ R.pool a, ((r.1.2.1.1,pts r.1.2.1.1 (partsOf r.1).2),enc₀.symm r.2 j) ∈ T := by
  have := hq.markov
  have iJ := P1990.joint_prob (q := q) hC h6 hx
  obtain ⟨η,iη,h1,h2⟩ := frame_fresh hC h6 hx hq
  have iF : IsProbabilityMeasure (frameLaw x q) := (Measure.isProbabilityMeasure_map_iff K13.frameOf_measurable.aemeasurable).2 iJ
  have mp : Measurable fun w : P1868.Full => ((w.2.1.1,pts w.2.1.1 (partsOf w).2) : Base × Pts Pl) := measurable_snd.fst.fst.prodMk (pts_meas.comp partsOf_meas)
  let f : P1868.Full × I01.Seeds → (Base × Pts Pl) × ℝ := fun r => ((r.1.2.1.1,pts r.1.2.1.1 (partsOf r.1).2),enc₀.symm r.2 j)
  have mf : Measurable f := (mp.comp measurable_fst).prodMk ((measurable_pi_apply j).comp (enc₀.symm.measurable.comp measurable_snd))
  let K : Kernel (Base × Pts Pl) ℝ := ⟨fun p => R.seed a p.1 p.2 j,R.seed_meas a j⟩
  have iK : IsMarkovKernel K := ⟨fun p => by change IsProbabilityMeasure (R.seed a p.1 p.2 j); infer_instance⟩
  let g : Base × Pts Pl → ℝ≥0∞ := fun p => K p (Prod.mk p ⁻¹' Tᶜ)
  have mg : Measurable g := Kernel.measurable_kernel_prodMk_left mT.compl
  let G : P1759.Frame × P1990.Ends → ℝ≥0∞ := fun v => g (v.1.2,pts v.1.2 v.2)
  have mG : Measurable G := mg.comp (measurable_fst.snd.prodMk (pts_meas.comp (measurable_fst.snd.prodMk measurable_snd)))
  have mE : Measurable fun r : P1868.Full => (K13.frameOf r,P1990.endsAt r) := K13.frameOf_measurable.prodMk P1990.endsAt_measurable
  change ((K13.jointInput x q) ⊗ₘ R.pool a) (f ⁻¹' Tᶜ) = 0
  rw [Measure.compProd_apply (mf mT.compl)]
  have e1 : ∀ w, R.pool a w (Prod.mk w ⁻¹' (f ⁻¹' Tᶜ)) = G (K13.frameOf w,P1990.endsAt w) := fun w => by
    have m1 : MeasurableSet (Prod.mk w ⁻¹' (f ⁻¹' Tᶜ)) := measurable_prodMk_left (mf mT.compl)
    have m2 : MeasurableSet (Prod.mk ((w.2.1.1,pts w.2.1.1 (partsOf w).2) : Base × Pts Pl) ⁻¹' Tᶜ) := measurable_prodMk_left mT.compl
    rw [Reader.pool_apply, Reader.poolK_apply, Measure.map_apply enc₀.measurable m1]
    have h3 := (measurePreserving_eval_infinitePi (fun j => R.seed a (partsOf w).1 (pts (partsOf w).1 (partsOf w).2) j) j).measure_preimage m2.nullMeasurableSet
    refine Eq.trans (congrArg _ ?_) h3
    ext y
    change ((_,enc₀.symm (enc₀ y) j) : (Base × Pts Pl) × ℝ) ∈ Tᶜ ↔ ((_,y j) : (Base × Pts Pl) × ℝ) ∈ Tᶜ
    rw [MeasurableEquiv.symm_apply_apply]
  simp only [e1]
  rw [← lintegral_map mG mE, h2, Measure.lintegral_compProd mG]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h1,h] with u hu hu'
  rw [hu]
  refine (lintegral_congr_ae ((ae_of_ae_map (pts_meas.comp measurable_prodMk_left).aemeasurable hu').mono fun s hs => ?_)).trans lintegral_zero
  exact hs

/-- **What a pool shows.** -/
theorem told_ae {N : Spot → ℕ → Base → ℕ → ℕ} (h : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, Fits R N a u.2 ∧ Heavy R u.2) :
    ∀ᵐ r ∂(K13.jointInput x q) ⊗ₘ R.pool a, Told R a r.1.2.1.1 (pts r.1.2.1.1 (partsOf r.1).2) (enc₀.symm r.2) := by
  have mn : ∀ n, Measurable fun p : (Base × Pts Pl) × ℝ => p.1.2.1 n := fun n => (measurable_pi_apply n).comp measurable_fst.snd.fst
  have ml : ∀ n, Measurable fun p : (Base × Pts Pl) × ℝ => len p.1.1 n := fun n => (len_meas n).comp measurable_fst.fst
  have mc : ∀ n k m, MeasurableSet {p : (Base × Pts Pl) × ℝ | p.1.1 ∈ R.pr n ∧ R.nm a k n p.1.1 = m} := fun n k m =>
    (measurable_fst.fst (R.pr_meas n)).inter (((R.nm_meas a k n).comp measurable_fst.fst) (measurableSet_singleton m))
  have k1 : ∀ n k m, ∀ᵐ r ∂(K13.jointInput x q) ⊗ₘ R.pool a, r.1.2.1.1 ∈ R.pr n ∧ R.nm a k n r.1.2.1.1 = m →
      Point a k (len r.1.2.1.1 n) ((pts r.1.2.1.1 (partsOf r.1).2).1 n).1 (enc₀.symm r.2 (.inl (k,m))) := fun n k m => by
    have m1 : MeasurableSet {p : (Base × Pts Pl) × ℝ | Point a k (len p.1.1 n) (p.1.2.1 n).1 p.2} := (((ml n).prodMk (mn n).fst).prodMk measurable_snd) (point_meas a k)
    have m2 : MeasurableSet {p : (Base × Pts Pl) × ℝ | p.1.1 ∈ R.pr n ∧ R.nm a k n p.1.1 = m → Point a k (len p.1.1 n) (p.1.2.1 n).1 p.2} := by
      convert (mc n k m).compl.union m1 using 1
      ext p; exact imp_iff_not_or
    refine seeds_ae hC h6 hx hq R a (.inl (k,m)) m2 (h.mono fun u hu => ?_)
    by_cases hn : u.2 ∈ R.pr n ∧ R.nm a k n u.2 = m
    · exact (src_ae hu.1 hu.2 hn.1 hn.2).mono fun ω hω => hω.mono fun t ht _ => ht
    · exact ae_of_all _ fun ω => ae_of_all _ fun t h => absurd h hn
  have k2 : ∀ n k m, ∀ᵐ r ∂(K13.jointInput x q) ⊗ₘ R.pool a, r.1.2.1.1 ∈ R.pr n ∧ R.nm a k n r.1.2.1.1 = m →
      List' a k (len r.1.2.1.1 n) ((pts r.1.2.1.1 (partsOf r.1).2).1 n).2 (enc₀.symm r.2 (.inr (.inl (k,m)))) := fun n k m => by
    have m1 : MeasurableSet {p : (Base × Pts Pl) × ℝ | List' a k (len p.1.1 n) (p.1.2.1 n).2 p.2} := (((ml n).prodMk (mn n).snd).prodMk measurable_snd) (list_meas a k)
    have m2 : MeasurableSet {p : (Base × Pts Pl) × ℝ | p.1.1 ∈ R.pr n ∧ R.nm a k n p.1.1 = m → List' a k (len p.1.1 n) (p.1.2.1 n).2 p.2} := by
      convert (mc n k m).compl.union m1 using 1
      ext p; exact imp_iff_not_or
    refine seeds_ae hC h6 hx hq R a (.inr (.inl (k,m))) m2 (h.mono fun u hu => ?_)
    by_cases hn : u.2 ∈ R.pr n ∧ R.nm a k n u.2 = m
    · exact (tgt_ae hu.1 hu.2 hn.1 hn.2).mono fun ω hω => hω.mono fun t ht _ => ht
    · exact ae_of_all _ fun ω => ae_of_all _ fun t h => absurd h hn
  have k3 : ∀ k, ∀ᵐ r ∂(K13.jointInput x q) ⊗ₘ R.pool a, Point a k (len r.1.2.1.1 (R.rt r.1.2.1.1)) (pts r.1.2.1.1 (partsOf r.1).2).2 (enc₀.symm r.2 (.inr (.inr k))) := fun k => by
    have ml' : Measurable fun p : Base × ℕ => len p.1 p.2 := measurable_from_prod_countable_left fun n => len_meas n
    have mr : Measurable fun p : (Base × Pts Pl) × ℝ => len p.1.1 (R.rt p.1.1) := ml'.comp (measurable_fst.fst.prodMk (R.rt_meas.comp measurable_fst.fst))
    have m1 : MeasurableSet {p : (Base × Pts Pl) × ℝ | Point a k (len p.1.1 (R.rt p.1.1)) p.1.2.2 p.2} := ((mr.prodMk measurable_fst.snd.snd).prodMk measurable_snd) (point_meas a k)
    exact seeds_ae hC h6 hx hq R a (.inr (.inr k)) m1 (h.mono fun u hu => root_ae hu.1 hu.2 k)
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun m => k1 n k m,ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun m => k2 n k m,
    ae_all_iff.2 k3] with r a1 a2 a3
  exact told_of (fun n k m hn hm => a1 n k m ⟨hn,hm⟩) (fun n k m hn hm => a2 n k m ⟨hn,hm⟩) a3

end Joint

end CriticalFK.P1815
#print axioms CriticalFK.P1815.told_ae
