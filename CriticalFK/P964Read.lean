import CriticalFK.P964Limit
import CriticalFK.P1160Mass

/-! P964: source and labels of a caller, read from the code of the cut and the seeds of its side; the bound for the maps with n edges. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P964
open I01 S03 S48 ST1 P659

def dflt : Tail := (0, 0, fun _ => .inl (), fun _ => .inl ())

/-- Source and labels of a caller. -/
def valT {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : Tail :=
  if 0 < c.disk.filling.1 then tl (sourceSeed x.2 c.disk.key) (callerNode x c 0 1 1) else dflt

theorem valT_related {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {twist : Bool}
    {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)} (hM : Marked S twist)
    (h : CallerRel S twist c d) : valT x c = valT y d := by
  unfold valT
  rw [h.per]
  split_ifs with hp
  · obtain ⟨h1, -⟩ := hM.seeds _ _ h.disks h.blue hp
    have h2 : ∀ s, d.disk.boundary.idxOf (S.names s) = c.disk.boundary.idxOf s := fun s => by
      rw [h.disks.boundary S.number]; exact idxOf_map_perm _ _ _
    refine Prod.ext ?_ (Prod.ext h1 (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · change (if c.fresh ∧ 0 < c.disk.filling.1 then _ else (0 : ℝ)) = if d.fresh ∧ 0 < d.disk.filling.1 then _ else (0 : ℝ)
      rw [h.fresh, h.per, h1]
    · change (match c.targetAt x j with
        | none => (.inl () : Unit ⊕ ℝ)
        | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1)) = match d.targetAt y j with
        | none => .inl ()
        | some slot => .inr ((d.disk.boundary.idxOf slot : ℝ) / d.disk.filling.1)
      rw [h.targetAt hp, h.per]
      cases c.targetAt x j with
      | none => rfl
      | some s => simp only [Option.map_some, h2]
    · change (match c.targetAt x j.unpair.1, c.targetAt x j.unpair.2 with
        | some s, some t => (.inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1) : Unit ⊕ ℕ)
        | _, _ => .inl ()) = match d.targetAt y j.unpair.1, d.targetAt y j.unpair.2 with
        | some s, some t => .inr (if d.disk.boundary.idxOf s ≤ d.disk.boundary.idxOf t then 0 else 1)
        | _, _ => .inl ()
      rw [h.targetAt hp, h.targetAt hp]
      cases c.targetAt x j.unpair.1 <;> cases c.targetAt x j.unpair.2 <;> simp only [Option.map_some, Option.map_none, h2]
  · rfl

/-- Source and labels at an address. -/
def finT (x : PalmSample) (A : S12.Address) : Tail := ((finiteCaller x A).map (valT x.2.1)).getD dflt

theorem side_tail {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (hcut : embeddedCut (markedLoop x) = some (ringDisk e x.2.2 false, ringDisk e x.2.2 true))
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds)
    (hu : ∀ q v, localKeys A.loopsMap A.births q = some v → u q = x.2.1.2 v) (a : List ℕ) :
    finT x (sideAddress s a) = ((capFan A.cap u a).map (valT (seeded A.cap u))).getD dflt := by
  let S := A.across u hu
  have hM := A.marked u hu
  have hr : DiskRel S.rel (ringDisk e x.2.2 s) A.cap.interior := ⟨rfl, fun b => ⟨b, rfl, rfl⟩⟩
  have hb : A.cap.interior.blue = ((!(ringDisk e x.2.2 s).blue) ^^ (ringDisk e x.2.2 s).blue) := by cases s <;> rfl
  have hroot := fresh_related hM hr hb true
  have v1 := P656.fresh_valid (x := x.2.1) (ringDisk e x.2.2 s) A.injective true
  have v2 := P656.fresh_valid (x := seeded A.cap u) A.cap.interior
    (A.cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) true
  unfold finT
  rw [finiteCaller_cut hcut s a]
  cases hc : capFan A.cap u a with
  | some c' =>
    obtain ⟨c₀, hc₀, hrel, -⟩ := descend_related hM a hroot v1 v2 A.located (cap_located A.exact) hc
    rw [hc₀]
    exact valT_related hM hrel
  | none =>
    cases hc' : descendCaller x.2.1 (freshCaller x.2.1 (ringDisk e x.2.2 s) true) a with
    | none => rfl
    | some c₀ =>
      obtain ⟨e', he'⟩ := P1160.descend_forward hM a hroot v1 v2 A.located (cap_located A.exact) hc'
      have : capFan A.cap u a = some e' := he'
      rw [hc] at this
      cases this

/-- The value read from the capped disk of a filling. -/
def codeT (a : List ℕ) (D : S08.Filling) (u : Seeds) : Tail :=
  if 0 < D.1 then match joinedDisk D.2 with
    | none => dflt
    | some J => ((capFan J u a).map (valT (seeded J u))).getD dflt
  else dflt

def GoodKeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) (f : ThreeKeys → SeedKey) : Prop :=
  Function.Injective f ∧ f (none, (0, [], 0)) = (0, [], physicalLoopKey (representative M) t) ∧
  (t.2 = false → ∀ (y : Sample (ST4.size k)), y.1 = M → ∀ u : Seeds, ∀ s : Bool,
    0 < (codeDisk (readCode ⟨k, (y, u), t⟩) s).1 → ∀ a,
      finT ⟨k, (y, u), t⟩ (sideAddress s a) = codeT a (codeDisk (readCode ⟨k, (y, u), t⟩) s) (groupSeeds f u (some s)))

theorem goodKeys_exists (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ∃ f, GoodKeys k M t f := by
  by_cases ht : t.2 = false
  · let x : PalmSample := ⟨k, (⟨M, ST1.cornerMarks _⟩, fun _ => 0), t⟩
    obtain ⟨e, hcut, he⟩ := chosen_cut hr x ht
    obtain ⟨i, hi, h0⟩ := hcut.2.2.2.2.2.2.2
    have H := ringSides_of_cut e hcut.2.1 hcut.1 hcut.2.2.2.2.1 hcut.2.2.2.2.2.1 hcut.2.2.2.2.2.2.1 h0
    refine ⟨H.keys, H.keys_injective, H.keys_central, ?_⟩
    intro _ y hy u s hp a
    rcases y with ⟨N, marks⟩
    dsimp only at hy
    subst N
    have hu : ∀ q v, localKeys (H.data s hp).loopsMap (H.data s hp).births q = some v → groupSeeds H.keys u (some s) q = u v := by
      intro q v hv
      change u (H.keys (some s, q)) = u v
      rw [H.keys_side s hp hv]
    refine (side_tail (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s (H.data s hp) (fun q => groupSeeds H.keys u (some s) q) hu a).trans ?_
    have hJ : joinedDisk (codeDisk (readCode ⟨k, (⟨M, marks⟩, u), t⟩) s).2 = some (H.data s hp).cap := H.data_cap s hp
    unfold codeT
    rw [ite_eq_left hp, hJ]
    rfl
  · obtain ⟨f, h1, h2, -⟩ := P659.goodKeys_exists hr k M t
    exact ⟨f, h1, h2, fun h => (ht h).elim⟩

def keys (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ThreeKeys → SeedKey := (goodKeys_exists hr k M t).choose

theorem keys_good (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : GoodKeys k M t (keys hr k M t) :=
  (goodKeys_exists hr k M t).choose_spec

/-- The seeds of the two sides. -/
def tapes (hr : U3_ring) (x : PalmSample) : Bool → Seeds := fun s => groupSeeds (keys hr x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem tapes_measurable (hr : U3_ring) : Measurable (tapes hr) := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => ?_
  exact readSeed_measurable (fun k M t => keys hr k M t (some s, q))

/-- Code and seeds are independent. -/
theorem code_tapes_law (hr : U3_ring) {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readCode x, tapes hr x)) = (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  refine pairLaw_independent hr hP (tapes hr) (tapes_measurable hr) _ fun k y t => ?_
  have h := sign_groups_law (keys_good hr k y.1 t).1
  have h2 := congrArg (fun μ => μ.map Prod.snd) h
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h2
  rw [← h2, Measure.map_map measurable_snd]
  · rfl
  · refine Measurable.prodMk ?_ ?_
    · exact coin_measurable.comp (measurable_pi_apply _)
    · refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => measurable_pi_apply _

/-- Source and labels at an address of the side `s`, from code and seeds. -/
def obs (hr : U3_ring) (s : Bool) (a : List ℕ) (x : PalmSample) : Tail := codeT a (codeDisk (readCode x) s) (tapes hr x s)

theorem obs_eq (hr : U3_ring) (s : Bool) (a : List ℕ) {x : PalmSample} (ht : x.2.2.2 = false) (hp : 0 < (codeDisk (readCode x) s).1) :
    obs hr s a x = finT x (sideAddress s a) :=
  ((keys_good hr x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2 s hp a).symm

theorem tl_measurable : Measurable fun q : ℝ × S12.PrimaryNode => tl q.1 q.2 := by unfold tl; fun_prop

theorem codeT_measurable (a : List ℕ) (D : S08.Filling) : Measurable (codeT a D) := by
  unfold codeT
  by_cases h : 0 < D.1
  · simp only [ite_eq_left h]
    cases hJ : joinedDisk D.2 with
    | none => exact measurable_const
    | some J =>
      refine P912.measurable_varying (f := fun u (o : Option (P912.JCl J)) => (o.map (valT (seeded J u))).getD dflt) (fun o => ?_)
        (P912.fanFrom_measurable J none a)
      cases o with
      | none => exact measurable_const
      | some c =>
        change Measurable fun u => valT (seeded J u) c
        unfold valT
        by_cases hc : 0 < c.disk.filling.1
        · simp only [ite_eq_left hc]
          have hs : Measurable fun u : Seeds => sourceSeed u c.disk.key := measurable_pi_apply _
          exact tl_measurable.comp (hs.prodMk (P505.callerNode_measurable J.sample c 0 1 1))
        · simp only [ite_eq_right hc]
          exact measurable_const
  · simp only [ite_eq_right h]
    exact measurable_const

theorem pairT_measurable (s : Bool) (a : List ℕ) :
    Measurable fun z : P191.CutCode × (Bool → Seeds) => codeT a (codeDisk z.1 s) (z.2 s) :=
  measurable_from_prod_countable_right fun c =>
    (codeT_measurable a (codeDisk c s)).comp (measurable_pi_apply (X := fun _ : Bool => Seeds) s)

theorem obs_measurable (hr : U3_ring) (s : Bool) (a : List ℕ) : Measurable (obs hr s a) :=
  (pairT_measurable s a).comp (readCode_measurable.prodMk (tapes_measurable hr))

open P1160 in
/-- **The finite bound** (the proof is the one of `P1160.exact_bound`, for source and labels). -/
theorem exact_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Bool) (a : List ℕ) (V : Set Tail), MeasurableSet V →
    exactPalmLaw n (unitScale n) {x | Window m (unitScale n) s (readCode x) ∧ P964.obs P660.ring_law s a x ∈ V} ≤
      K * pairLaw (unitScale n) {x | P964.obs P660.ring_law s a x ∈ V} := by
  obtain ⟨K, hK, h⟩ := code_bound hm
  obtain ⟨C, hC, h'⟩ := P1161.size_probability
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, h', hB.eventually_ge_atTop 2] with n h1 h2 hB2 s a V hV
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP0 : 0 < unitScale n := by rw [hP]; linarith
  set P := unitScale n with hPd
  have hr := P660.ring_law
  have p1 : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hr hP0
  have p2 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p3 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP0
  set σ : Measure (Bool → Seeds) := Measure.pi fun _ : Bool => seedsLaw
  have hz : pairLaw P (P594.sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw P (P594.sizeSet n) at h2
    rw [h0, mul_zero] at h2; exact absurd h2 (by simp)
  have ht := measure_ne_top (pairLaw P) (P594.sizeSet n)
  rw [P594.exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n)]
  have hκ : Measurable fun x : PalmSample => (readCode x, P964.tapes hr x) := readCode_measurable.prodMk (P964.tapes_measurable hr)
  let W : Set (P191.CutCode × (Bool → Seeds)) := {z | codeT a (codeDisk z.1 s) (z.2 s) ∈ V}
  let W' : Set (P191.CutCode × (Bool → Seeds)) :=
    {z | z.1.2.2 ∈ volumeConstraint (n+1) z.1.1.1 z.1.1.2 ∧ Window m (B (n+1)) s z.1 ∧ codeT a (codeDisk z.1 s) (z.2 s) ∈ V}
  have mW : MeasurableSet W := pairT_measurable s a hV
  have mW' : MeasurableSet W' := (measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | c.2.2 ∈ volumeConstraint (n+1) c.1.1 c.1.2}))).inter
    ((measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | Window m (B (n+1)) s c}))).inter mW)
  have e1 : pairLaw P {x | P964.obs P660.ring_law s a x ∈ V} = ((mixedCode P).prod σ) W := by
    rw [← P964.code_tapes_law hr hP0, Measure.map_apply hκ mW]
    rfl
  have e2 : pairLaw P ({x | Window m P s (readCode x) ∧ P964.obs P660.ring_law s a x ∈ V} ∩ P594.sizeSet n) ≤ ((mixedCode P).prod σ) W' := by
    rw [← P964.code_tapes_law hr hP0, Measure.map_apply hκ mW']
    refine measure_mono_ae ?_
    filter_upwards [P1161.code_volume P] with x hv
    rintro ⟨⟨h3, h4⟩, h5⟩
    have h5' : x.1 = n := h5
    rw [h5'] at hv
    exact ⟨hv, by rw [← hP]; exact h3, h4⟩
  have e3 : ((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W' ≤ K * ((mixedCode P).prod σ) W := by
    rw [Measure.prod_apply_symm mW', Measure.prod_apply_symm mW, ← lintegral_const_mul _ (measurable_measure_prodMk_right mW'),
      ← lintegral_const_mul _ (measurable_measure_prodMk_right mW)]
    exact lintegral_mono fun u => h1 P s {D | codeT a D (u s) ∈ V}
  have e4 : (pairLaw P (P594.sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    calc (pairLaw P (P594.sizeSet n))⁻¹ = 1 * (pairLaw P (P594.sizeSet n))⁻¹ := (one_mul _).symm
      _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (P594.sizeSet n) * (pairLaw P (P594.sizeSet n))⁻¹ := mul_le_mul_left h2 _
      _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W' := mul_le_mul' e4 e2
    _ = C * (((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W') := mul_assoc _ _ _
    _ ≤ C * (K * ((mixedCode P).prod σ) W) := mul_le_mul_right e3 _
    _ = _ := by rw [e1, mul_assoc]

end CriticalFK.P964
#print axioms CriticalFK.P964.exact_bound
#print axioms CriticalFK.P964.obs_eq
