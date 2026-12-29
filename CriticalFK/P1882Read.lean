import CriticalFK.P1882Name
import CriticalFK.P1664Seeds

/-! P1882: readings of a named disk, of the caller above it and of one label of its list are Borel; the numbers of the disk itself
are fresh given these readings. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1882
open I01 S03 S48 P562 P656 P659 P843 P1664 P1716 P564 P967
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

/-- A reading which does not see the marks is Borel if it is for the first marks. -/
theorem palm_measurable {β : Type} [MeasurableSpace β] {H : PalmSample → β}
    (h1 : ∀ k (M : ST1.F (ST4.size k)) a a' (u : Seeds) t, H ⟨k,((⟨M,a⟩,u),t)⟩ = H ⟨k,((⟨M,a'⟩,u),t)⟩)
    (h2 : ∀ k (M : ST1.F (ST4.size k)) t, Measurable fun u : Seeds => H ⟨k,((corner M,u),t)⟩) : Measurable H := by
  refine P191.measurable_sigma_out _ fun k => ?_
  refine measurable_from_prod_countable_left fun t => ?_
  have h3 : Measurable fun z : FiniteSample k => z.1.1 := (P191.measurable_sigma_out _ fun _ => measurable_const).comp measurable_fst
  have h4 := P564.measurable_varying (B := β) (f := fun (z : FiniteSample k) (M : ST1.F (ST4.size k)) => H ⟨k,((corner M,z.2),t)⟩)
    (fun M => (h2 k M t).comp measurable_snd) h3
  convert h4 using 1
  funext z
  obtain ⟨⟨M,a⟩,u⟩ := z
  exact h1 k M a _ u t

/-- The caller at the end of a walk. -/
def palmWalk (x : PalmSample) (red : Bool) (fs : ℕ → List Rule) : Option (FanCaller (ST1.representative x.2.1.1.1)) :=
  (embeddedCut (markedLoop x)).bind fun pair => walk x.2.1 (freshCaller x.2.1 (if red then pair.2 else pair.1) true) (fs (palmBlue x))

theorem mosaic_palm (x : PalmSample) (a : S12.Address) : mosaicCaller x a = palmWalk x (sideOf a) (rulesOf a) := mosaic_walk x a

theorem palmFound_bind (x : PalmSample) (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) :
    palmFound x red fs s = (palmWalk x red fs).bind fun d => spotAt x.2.1 d (s (palmBlue x)) := by
  unfold palmFound palmWalk found
  rw [Option.bind_assoc]

/-- A reading of the found disk, the caller above it, and entry number l of the list of this caller. -/
def read {β : Type} (G : ∀ {n : ℕ+} {M : ST1.Decorated n}, Option (EmbeddedDisk M) → Option (FanCaller M) → Option ℕ → β)
    (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) (l : ℕ) (x : PalmSample) : β :=
  G (palmFound x red fs s) (palmWalk x red fs) ((palmWalk x red fs).bind fun d => d.targetAt x.2.1 l)

theorem read_measurable {β : Type} [MeasurableSpace β]
    (G : ∀ {n : ℕ+} {M : ST1.Decorated n}, Option (EmbeddedDisk M) → Option (FanCaller M) → Option ℕ → β)
    (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) (l : ℕ) : Measurable (read G red fs s l) := by
  refine palm_measurable (fun k M a a' u t => ?_) fun k M t => ?_
  · have e1 : palmWalk ⟨k,((⟨M,a⟩,u),t)⟩ red fs = palmWalk ⟨k,((⟨M,a'⟩,u),t)⟩ red fs := by
      change (embeddedCut (markedLoop ⟨k,((⟨M,a⟩,u),t)⟩)).bind _ = (embeddedCut (markedLoop ⟨k,((⟨M,a⟩,u),t)⟩)).bind _
      congr 1; funext pair
      exact walk_marks a a' u _ _
    have e2 : palmFound ⟨k,((⟨M,a⟩,u),t)⟩ red fs s = palmFound ⟨k,((⟨M,a'⟩,u),t)⟩ red fs s := by
      change (embeddedCut (markedLoop ⟨k,((⟨M,a⟩,u),t)⟩)).bind _ = (embeddedCut (markedLoop ⟨k,((⟨M,a⟩,u),t)⟩)).bind _
      congr 1; funext pair
      exact found_marks a a' u _ _ _
    unfold read
    rw [e1, e2]
    rfl
  · set x₀ : PalmSample := ⟨k,((corner M,fun _ => 0),t)⟩ with hx
    have m1 : Measurable (β := Option (FanCaller (ST1.representative M))) fun u : Seeds => palmWalk ⟨k,((corner M,u),t)⟩ red fs := by
      have he : ∀ u : Seeds, palmWalk ⟨k,((corner M,u),t)⟩ red fs = (embeddedCut (markedLoop x₀)).bind fun pair => walk (k := k) (corner M,u)
          (freshCaller (k := k) (corner M,u) (if red then pair.2 else pair.1) true) (fs (palmBlue x₀)) := fun u => rfl
      simp only [he]
      cases embeddedCut (markedLoop x₀) with
      | none => exact (measurable_const : Measurable fun _ : Seeds => (none : Option (FanCaller (ST1.representative M))))
      | some pair =>
        exact P564.measurable_varying (B := Option (FanCaller (ST1.representative M)))
          (f := fun (u : Seeds) (d : FanCaller (ST1.representative M)) => walk (k := k) (corner M,u) d (fs (palmBlue x₀)))
          (walk_measurable (corner M) _) (freshCaller_measurable (corner M) _ _)
    have m2 : Measurable (β := Option (EmbeddedDisk (ST1.representative M)) × Option ℕ) fun u : Seeds =>
        ((palmWalk ⟨k,((corner M,u),t)⟩ red fs).bind (fun d => spotAt (k := k) (corner M,u) d (s (palmBlue x₀))),
          (palmWalk ⟨k,((corner M,u),t)⟩ red fs).bind fun d => d.targetAt (k := k) (corner M,u) l) := by
      refine P564.measurable_varying (B := Option (EmbeddedDisk (ST1.representative M)) × Option ℕ)
        (f := fun (u : Seeds) (o : Option (FanCaller (ST1.representative M))) =>
          (o.bind (fun d => spotAt (k := k) (corner M,u) d (s (palmBlue x₀))), o.bind fun d => d.targetAt (k := k) (corner M,u) l))
        (fun o => ?_) m1
      cases o with
      | none => exact (measurable_const : Measurable fun _ : Seeds => ((none, none) : Option (EmbeddedDisk (ST1.representative M)) × Option ℕ))
      | some d => exact (spotAt_measurable (corner M) _ d).prodMk (targetAt_measurable (corner M) d l)
    have m3 := (measurable_of_countable fun z : Option (FanCaller (ST1.representative M)) ×
      (Option (EmbeddedDisk (ST1.representative M)) × Option ℕ) => (G z.2.1 z.1 z.2.2 : β)).comp (m1.prodMk m2)
    convert m3 using 1
    funext u
    unfold read
    rw [palmFound_bind]
    rfl

/-- The keys of the numbers of the disk of a code. -/
def ownKeys (d : DiskCode) : SeedKey → SeedKey :=
  match d.2.2 with
  | none => id
  | some D => match joinedDisk D.filling.2 with
    | none => id
    | some J => P1118.diskIndex D J

/-- Position of the label on the rim of the disk. -/
def spotOf {n : ℕ+} {M : ST1.Decorated n} (o : Option (EmbeddedDisk M)) (_ : Option (FanCaller M)) (q : Option ℕ) : Option ℕ :=
  o.bind fun D => q.map (D.boundary.idxOf ·)

/-- **The numbers of the disk itself are fresh**, given the place on its rim of one label of the caller above it. -/
theorem own_bound {P : ℝ} [IsProbabilityMeasure (pairLaw P)] (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) (hs : ∀ p, (s p).Legal)
    (l : ℕ) (T : S08.Filling → Option ℕ → Set Seeds) (hT : ∀ C q, MeasurableSet (T C q)) {t : ℝ≥0∞} (ht : ∀ C q, seedsLaw (T C q) ≤ t) :
    pairLaw P {x | x.2.2.2 = false ∧ ∃ D c', palmFound x red fs s = some D ∧ palmWalk x red fs = some c' ∧ Below D c'.disk ∧
      (∃ v ∈ c'.poolKey.drop 2, Avoids D v) ∧ 0 < D.filling.1 ∧ ∀ J, joinedDisk D.filling.2 = some J →
        localizedDiskSeeds x.2.1 D J ∈ T D.filling ((c'.targetAt x.2.1 l).map (D.boundary.idxOf ·))} ≤ t := by
  let g : PalmSample → DiskCode × Option ℕ := fun x => (palmCode red fs s x, read spotOf red fs s l x)
  have hg : Measurable g := (palmCode_measurable red fs s).prodMk (read_measurable spotOf red fs s l)
  let E : Set PalmSample := {x | x.2.2.2 = false ∧ ∃ D c', palmFound x red fs s = some D ∧ palmWalk x red fs = some c' ∧ Below D c'.disk ∧
      (∃ v ∈ c'.poolKey.drop 2, Avoids D v) ∧ 0 < D.filling.1}
  refine (measure_mono ?_).trans (tape_bound (P := P) g (fun γ => hg (measurableSet_singleton γ)) (fun γ => ownKeys γ.1)
    (fun γ => T (codeFilling γ.1) γ.2) E (t := t) ?_ ?_)
  · rintro x ⟨h0, D, c', h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h0, D, c', h1, h2, h3, h4, h5⟩, ?_⟩
    obtain ⟨J, hJ, -⟩ := joinedDisk_spec D.filling.2 (P481.CapSphere_of D.filling h5).1
    have h7 := h6 J hJ
    have e1 : codeFilling (g x).1 = D.filling := by
      change codeFilling ⟨x.1,x.2.1.1.1,palmFound x red fs s⟩ = _
      rw [h1]; rfl
    have e2 : (g x).2 = (c'.targetAt x.2.1 l).map (D.boundary.idxOf ·) := by
      change read spotOf red fs s l x = _
      unfold read; rw [h1, h2]; rfl
    have e3 : (fun a => palmTape x (ownKeys (g x).1 a)) = localizedDiskSeeds x.2.1 D J := by
      funext a
      rw [P1118.seeds_index]
      change palmTape x (ownKeys ⟨x.1,x.2.1.1.1,palmFound x red fs s⟩ a) = _
      unfold ownKeys; rw [h1]; simp only [hJ]; rfl
    rw [e1, e2, e3]; exact h7
  · rintro x ⟨h0, D, c', h1, h2, h3, h4, h5⟩ u hu
    obtain ⟨J, hJ, -⟩ := joinedDisk_spec D.filling.2 (P481.CapSphere_of D.filling h5).1
    have e3 : ownKeys (g x).1 = P1118.diskIndex D J := by
      change ownKeys ⟨x.1,x.2.1.1.1,palmFound x red fs s⟩ = _
      unfold ownKeys; rw [h1]; simp only [hJ]
    rw [e3] at hu
    have hf : palmFound (P1302.setTape x u) red fs s = some D := (P1716.Gap4_of x h0 red fs s hs D h1).2 h5 J hJ u hu
    obtain ⟨pair, hp, hw⟩ := Option.bind_eq_some_iff.1 h2
    have hfit := (P1716.Gap4_of x h0 red fs s hs D h1).1
    have hroot : Located (if red then pair.2 else pair.1) ∧ Function.Injective (if red then pair.2 else pair.1).dart := by
      cases red
      · obtain ⟨pair', q1, q2, q3, -⟩ := root_of h0 (a := []) (c' := freshCaller x.2.1 pair.1 true) (by unfold mosaicCaller; rw [hp]; rfl)
        cases hp.symm.trans q1; exact ⟨q2, q3⟩
      · obtain ⟨pair', q1, q2, q3, -⟩ := root_of h0 (a := [0]) (c' := freshCaller x.2.1 pair.2 true) (by unfold mosaicCaller; rw [hp]; rfl)
        cases hp.symm.trans q1; exact ⟨q2, q3⟩
    obtain ⟨k, ⟨y, w⟩, t⟩ := x
    obtain ⟨h7, h8⟩ := walk_pool (safe_of hfit J hu) hroot.1 hroot.2 hw h3 h4
    have hc : palmWalk (P1302.setTape ⟨k, (y, w), t⟩ u) red fs = some c' := Option.bind_eq_some_iff.2 ⟨pair, hp, h7⟩
    refine Prod.ext ?_ ?_
    · change (⟨k,y.1,palmFound (P1302.setTape ⟨k, (y, w), t⟩ u) red fs s⟩ : DiskCode) = ⟨k,y.1,palmFound ⟨k, (y, w), t⟩ red fs s⟩
      rw [h1]; exact congrArg (fun o => (⟨k,y.1,o⟩ : DiskCode)) hf
    · have q1 : read spotOf red fs s l (P1302.setTape ⟨k, (y, w), t⟩ u) = (c'.targetAt (k := k) (y,u) l).map (D.boundary.idxOf ·) := by
        unfold read; rw [hf, hc]; rfl
      have q2 : read spotOf red fs s l ⟨k, (y, w), t⟩ = (c'.targetAt (k := k) (y,w) l).map (D.boundary.idxOf ·) := by
        unfold read; rw [h1, h2]; rfl
      refine q1.trans (Eq.trans ?_ q2.symm)
      unfold FanCaller.targetAt
      rw [show targetSeed w c'.poolKey l = targetSeed u c'.poolKey l from h8 l]
  · rintro x ⟨h0, D, c', h1, h2, h3, h4, h5⟩
    obtain ⟨J, hJ, hJe⟩ := joinedDisk_spec D.filling.2 (P481.CapSphere_of D.filling h5).1
    have hfit := (P1716.Gap4_of x h0 red fs s hs D h1).1
    refine ⟨?_, hT _ _, ht _ _⟩
    have e3 : ownKeys (g x).1 = P1118.diskIndex D J := by
      change ownKeys ⟨x.1,x.2.1.1.1,palmFound x red fs s⟩ = _
      unfold ownKeys; rw [h1]; simp only [hJ]
    rw [e3]
    exact P1118.diskIndex_injective hfit hJe

end CriticalFK.P1882
