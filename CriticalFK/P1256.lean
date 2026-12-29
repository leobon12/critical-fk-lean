import CriticalFK.P1255Start
import CriticalFK.P507Measurable
import CriticalFK.P505Discrete

/-! The two occurrence events of the coarse trunks are Borel: neither depends on
the area marks, and both root codes read only a finite prefix of their tapes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1256
open I01 P508 P1255

theorem blueRepresentative_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val) (z : ST1.Sphere) :
    blueRepresentative ⟨c,y⟩ (changeMarks (ST1.representative c).1 x y z) =
      blueRepresentative ⟨c,x⟩ z := by
  have h (j : ℕ) : (changeMarks (ST1.representative c).1 x y z ∈
      range (fun q : ST1.Triangle => ST4.uniformization (ST1.representative c).1 y
        (ST1.flagInclusion (ST1.representative c).1.val (numberedFlag n j) q))) ↔
      z ∈ range (fun q : ST1.Triangle => ST4.uniformization (ST1.representative c).1 x
        (ST1.flagInclusion (ST1.representative c).1.val (numberedFlag n j) q)) := by
    simp only [mem_range, ← changeMarks_place (ST1.representative c).1 x y,
      (changeMarks (ST1.representative c).1 x y).injective.eq_iff]
  unfold blueRepresentative
  simp only [h]

/-- Coverage of all original darts by the trunks of a given list of codes. -/
def Covers {n : ℕ} (s : ST1.Sample (ST4.size n)) (r : ℝ) (K : ℕ)
    (l : List (EmbeddedCode (ST1.representative s.1))) : Prop :=
  ∀ u : S19.FiniteDart n, ∃ z ∈ l, (originalTrunk s z).band ≤ K ∧
    ∃ t ∈ Icc 0 (originalTrunk s z).lifetime,
      S19.primalDistance s u
        (siteDart n (blueRepresentative s ((originalTrunk s z).curve t))) ≤ r

theorem covers_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val) (r : ℝ) (K : ℕ)
    (l : List (EmbeddedCode (ST1.representative c))) :
    Covers ⟨c,x⟩ r K l ↔ Covers ⟨c,y⟩ r K l := by
  unfold Covers
  simp only [originalTrunk_curve_marks c x y, blueRepresentative_marks c x y]
  rfl

theorem mem_coarseCover {n : ℕ} (ε : ℝ) (K : ℕ) (x : FiniteSample n) :
    x ∈ coarseCover n ε K ↔ Covers x.1 (ε * b n) K (sphereBalancedCodes x) := by
  refine forall_congr' fun u => ?_
  constructor
  · rintro ⟨i,h⟩
    have hi : i.val < (sphereBalancedCodes x).length := by
      simpa only [sphereTrunks, List.length_map] using i.isLt
    have he : (sphereTrunks x)[i] = originalTrunk x.1 (sphereBalancedCodes x)[i.val] := by
      exact List.getElem_map _
    refine ⟨(sphereBalancedCodes x)[i.val], List.getElem_mem hi, ?_⟩
    simp only [trunkReader] at h
    change _ ∧ ∃ t ∈ _, S19.primalDistance x.1 u (siteDart n (blueRepresentative x.1
      ((sphereTrunks x)[i].curve t))) ≤ _ at h
    rw [he] at h
    exact h
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hz
    have hj : i < (sphereTrunks x).length := by
      simpa only [sphereTrunks, List.length_map] using hi
    refine ⟨⟨i,hj⟩, ?_⟩
    have he : (sphereTrunks x)[(⟨i,hj⟩ : Fin _)] = originalTrunk x.1 (sphereBalancedCodes x)[i] := by
      exact List.getElem_map _
    change _ ∧ ∃ t ∈ _, S19.primalDistance x.1 u (siteDart n (blueRepresentative x.1
      ((sphereTrunks x)[(⟨i,hj⟩ : Fin _)].curve t))) ≤ _
    rw [he]
    exact h

theorem mem_coarseCount {n : ℕ} (K M : ℕ) (x : FiniteSample n) :
    x ∈ coarseCount n K M ↔ ((sphereBalancedCodes x).filter
      (fun z => ⌊Real.log (perimeterUnit n / z.1.perimeter)⌋₊ ≤ K)).length ≤ M := by
  simp only [coarseCount, mem_ofPred_eq, sphereTrunks, List.filter_map, List.length_map]
  rfl

/-- The cut of the map along the loop of a given flag; it reads neither marks nor coins. -/
def rootCut {n : ℕ} (c : ST1.F (ST4.size n)) (t : ST1.Flag (ST4.size n)) :
    Option (EmbeddedDisk (ST1.representative c) × EmbeddedDisk (ST1.representative c)) :=
  embeddedCut (⟨c, (ST1.interfaceGraph (ST1.representative c).1.val
    (ST1.representative c).2).connectedComponentMk t, t, rfl⟩ : S03.MarkedLoop (ST4.size n))

def rootsOf {n : ℕ+} {M : ST1.Decorated n} (o : Option (EmbeddedDisk M × EmbeddedDisk M))
    (u : Seeds) : List (EmbeddedCode M) :=
  match o with
  | none => []
  | some q => [
      (diskCode q.1.filling.2 (fun i => decide (augmentationSeed u [0,0] i < 1/2)),q.1),
      (diskCode q.2.filling.2 (fun i => decide (augmentationSeed u [0,1] i < 1/2)),q.2)]

def codesOf {n : ℕ} (c : ST1.F (ST4.size n)) (u : Seeds) :
    List (EmbeddedCode (ST1.representative c)) :=
  (rootsOf (rootCut c (startAt c (startNo c u))) u).flatMap fun z =>
    (balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter)

theorem rootBalancedCodes_eq {n : ℕ} (c : ST1.F (ST4.size n))
    (x : ST1.MarkTriple (ST1.representative c).1.val) (u : Seeds) :
    rootBalancedCodes (n := n) (⟨c,x⟩,u) = rootsOf (rootCut c (startAt c (startNo c u))) u := by
  unfold rootBalancedCodes
  rw [centralStart_eq]
  dsimp only
  generalize startAt c (startNo c u) = t
  have hc : embeddedCut (markedLoop ⟨n, ((⟨c,x⟩ : ST1.Sample (ST4.size n)),u), t⟩) =
      rootCut c t := rfl
  rw [← hc]
  unfold rootsOf
  generalize embeddedCut (markedLoop ⟨n, ((⟨c,x⟩ : ST1.Sample (ST4.size n)),u), t⟩) = o
  cases o with
  | none => rfl
  | some q => rfl

theorem sphereBalancedCodes_eq {n : ℕ} (c : ST1.F (ST4.size n))
    (x : ST1.MarkTriple (ST1.representative c).1.val) (u : Seeds) :
    sphereBalancedCodes (n := n) (⟨c,x⟩,u) = codesOf c u := by
  unfold sphereBalancedCodes codesOf
  rw [rootBalancedCodes_eq]

/-- The coins of the two root tapes. -/
def coins (N : ℕ) (u : Seeds) (i : Fin N) : Bool × Bool :=
  (decide (augmentationSeed u [0,0] i < 1/2), decide (augmentationSeed u [0,1] i < 1/2))

theorem coins_measurable (N : ℕ) : Measurable (coins N) := by
  have h (a : SeedKey) : Measurable (fun u : Seeds => decide (u a < 1/2)) := by
    have hm : MeasurableSet {u : Seeds | u a < 1/2} :=
      measurableSet_lt (measurable_pi_apply _) measurable_const
    exact measurable_to_bool (by simpa [preimage, ofPred_eq_eq_singleton] using hm)
  exact Measurable.of_eval fun i => (h (5,[0,0],i)).prodMk (h (5,[0,1],i))

theorem roots_prefix (h : DiskEncoding) {n : ℕ} (c : ST1.F (ST4.size n))
    (t : ST1.Flag (ST4.size n)) :
    ∃ N, ∀ u v : Seeds, (∀ i < N, coins (i+1) u ⟨i, i.lt_succ_self⟩ =
      coins (i+1) v ⟨i, i.lt_succ_self⟩) →
      rootsOf (rootCut c t) u = rootsOf (rootCut c t) v := by
  cases rootCut c t with
  | none => exact ⟨0, fun u v _ => rfl⟩
  | some q =>
    refine ⟨max (S03.diskLoops q.1.filling.2) (S03.diskLoops q.2.filling.2), fun u v huv => ?_⟩
    have h1 := P507.diskCode_prefix h q.1.filling.2
      (fun i => decide (augmentationSeed u [0,0] i < 1/2))
      (fun i => decide (augmentationSeed v [0,0] i < 1/2)) fun i hi =>
        congrArg Prod.fst (huv i (hi.trans_le (le_max_left _ _)))
    have h2 := P507.diskCode_prefix h q.2.filling.2
      (fun i => decide (augmentationSeed u [0,1] i < 1/2))
      (fun i => decide (augmentationSeed v [0,1] i < 1/2)) fun i hi =>
        congrArg Prod.snd (huv i (hi.trans_le (le_max_right _ _)))
    simp only [rootsOf, h1, h2]

/-- All codes of the sphere are determined by the map, the place of the start and finitely many coins. -/
theorem codes_prefix (h : DiskEncoding) {n : ℕ} (c : ST1.F (ST4.size n)) :
    ∃ N, ∀ u v : Seeds, (startNo c u, coins N u) = (startNo c v, coins N v) →
      codesOf c u = codesOf c v := by
  choose N hN using roots_prefix h c
  refine ⟨Finset.univ.sup N, fun u v huv => ?_⟩
  obtain ⟨h1,h2⟩ := Prod.mk.inj huv
  unfold codesOf
  rw [h1, hN _ u v fun i hi => congrFun h2 ⟨i, hi.trans_le (Finset.le_sup (Finset.mem_univ _))⟩]

/-- Every mark-independent predicate of the codes is Borel. -/
theorem measurableSet_codes (h : DiskEncoding) {n : ℕ}
    (Q : (s : ST1.Sample (ST4.size n)) → List (EmbeddedCode (ST1.representative s.1)) → Prop)
    (hQ : ∀ c x y l, Q ⟨c,x⟩ l ↔ Q ⟨c,y⟩ l) :
    MeasurableSet {x : FiniteSample n | Q x.1 (sphereBalancedCodes x)} := by
  let f : ST1.F (ST4.size n) × Seeds → Prop := fun p =>
    Q ⟨p.1,ST1.cornerMarks _⟩ (codesOf p.1 p.2)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro c
    obtain ⟨N,hN⟩ := codes_prefix h (n := n) c
    refine P505.measurable_fibres _ ((startNo_measurable c).prodMk (coins_measurable N)) fun u v huv => ?_
    simp only [f, hN u v huv]
  have hc : Measurable (fun s : ST1.Sample (ST4.size n) => s.1) :=
    P191.measurable_sigma_out _ (fun _ => measurable_const)
  have hm := (hf.comp ((hc.comp measurable_fst).prodMk measurable_snd)).setOf
  convert hm using 1
  ext ⟨⟨c,x⟩,u⟩
  change Q ⟨c,x⟩ (sphereBalancedCodes (n := n) (⟨c,x⟩,u)) ↔ Q ⟨c,ST1.cornerMarks _⟩ (codesOf c u)
  rw [sphereBalancedCodes_eq]
  exact hQ c x (ST1.cornerMarks _) _

theorem Gap4_of : CriticalFK.P508.Gap4 := by
  intro h
  constructor
  · intro n K M
    have hm := measurableSet_codes h (n := n) (fun _ l => (l.filter
      (fun z => ⌊Real.log (perimeterUnit n / z.1.perimeter)⌋₊ ≤ K)).length ≤ M)
      (fun _ _ _ _ => Iff.rfl)
    convert hm using 1
    ext x
    exact mem_coarseCount K M x
  · intro n ε K
    have hm := measurableSet_codes h (n := n) (fun s l => Covers s (ε * b n) K l)
      (fun c x y l => covers_marks c x y _ K l)
    convert hm using 1
    ext x
    exact mem_coarseCover ε K x

#print axioms Gap4_of
end CriticalFK.P1256
