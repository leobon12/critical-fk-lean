import CriticalFK.P221DepthPatterns

/-! Support-preserving relative arrays. The common support follows from
`P6_1_local` and the finite occupied-slot depth in `ShieldAt`; the adapter
is in `P221ConditionalSupport`. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

def RelativeArraysWithSupport (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (H : SharedShield) : Prop :=
  RelativeArrays d J roots H ∧
    ∀ s (a : DirectedPortion), a.Nontrivial → a.trace ⊆ H.inside →
      (localArcDepth d (J s) (roots s) a < ⊤ ↔
        localArcDepth d (J 0) (roots 0) a < ⊤)

/-- Unlike `relativeArcProfile`, this readout records absence explicitly and
does not mask by the reference copy. -/
def supportedArcProfile (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : SharedShield) (origins : ℕ → ℤ) (s : ℕ) (a : DirectedPortion) : Option ℤ :=
  if a.Nontrivial ∧ a.trace ⊆ H.inside ∧ localArcDepth d (J s) (roots s) a < ⊤ then
    some (((localArcDepth d (J s) (roots s) a).toNat : ℤ) - origins s) else none

theorem supportedArcProfile_eq (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (H : SharedShield) (origins : ℕ → ℤ)
    (h : RelativeArraysWithSupport d J roots H) (s : ℕ) (a : DirectedPortion) :
    supportedArcProfile d J roots H origins s a =
      if protectedArc d J roots H a then
        some (relativeArcProfile d J roots H origins s a) else none := by
  have he : (a.Nontrivial ∧ a.trace ⊆ H.inside ∧
      localArcDepth d (J s) (roots s) a < ⊤) ↔ protectedArc d J roots H a := by
    constructor
    · rintro ⟨ha, hi, hf⟩
      exact ⟨ha, hi, (h.2 s a ha hi).mp hf⟩
    · rintro ⟨ha, hi, hf⟩
      exact ⟨ha, hi, (h.2 s a ha hi).mpr hf⟩
  unfold supportedArcProfile relativeArcProfile
  by_cases hp : protectedArc d J roots H a
  · simp only [ite_eq_left hp, ite_eq_left (he.mpr hp)]
  · simp only [ite_eq_right hp, ite_eq_right (mt he.mp hp)]

/-- The support-preserving premise supplies finite actual arrays, including the
support. No change of the target pattern code or geometric quotient is used. -/
theorem finite_supportedArcProfiles {d : DepthReader} {J : ExtensionArray}
    {roots : ℕ → ℕ} {H : SharedShield} (h : RelativeArraysWithSupport d J roots H) :
    ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
      (range (supportedArcProfile d J roots H origins)).Finite := by
  obtain ⟨origins, heven, hfinite⟩ := h.1.2
  refine ⟨origins, heven, ?_⟩
  apply (hfinite.image (fun f : DirectedPortion → ℤ => fun a =>
    if protectedArc d J roots H a then some (f a) else none)).subset
  rintro _ ⟨s, rfl⟩
  refine ⟨_, ⟨s, rfl⟩, ?_⟩
  funext a
  rw [supportedArcProfile_eq d J roots H origins h s a]
  by_cases hp : protectedArc d J roots H a
  · simp only [relativeArcProfile, ite_eq_left hp]
    simp only [protectedArc] at hp
    simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp]

/-- All integer sublevels of an option-valued array, with absence excluded. -/
def arcSublevelsFromProfile (f : DirectedPortion → Option ℤ) (n : ℤ) : Set Sph :=
  closure (⋃ a : DirectedPortion, ⋃ (_ : ∃ k, f a = some k ∧ k ≤ n), a.trace)

theorem finite_supportedArcSublevels {d : DepthReader} {J : ExtensionArray}
    {roots : ℕ → ℕ} {H : SharedShield} (h : RelativeArraysWithSupport d J roots H) :
    ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
      (range (fun s => arcSublevelsFromProfile
        (supportedArcProfile d J roots H origins s))).Finite := by
  obtain ⟨origins, heven, hf⟩ := finite_supportedArcProfiles h
  refine ⟨origins, heven, ?_⟩
  apply (hf.image arcSublevelsFromProfile).subset
  rintro _ ⟨s, rfl⟩
  exact ⟨_, ⟨s, rfl⟩, rfl⟩

theorem arcSublevelsFromProfile_supported (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (H : SharedShield) (origins : ℕ → ℤ) (s : ℕ) (n : ℤ) :
    arcSublevelsFromProfile (supportedArcProfile d J roots H origins s) n =
      closure (⋃ a : DirectedPortion, ⋃ (_ : a.Nontrivial ∧ a.trace ⊆ H.inside ∧
        localArcDepth d (J s) (roots s) a < ⊤ ∧
        ((localArcDepth d (J s) (roots s) a).toNat : ℤ) - origins s ≤ n), a.trace) := by
  unfold arcSublevelsFromProfile
  congr 1
  apply iUnion_congr
  intro a
  have he : (∃ k, supportedArcProfile d J roots H origins s a = some k ∧ k ≤ n) ↔
      a.Nontrivial ∧ a.trace ⊆ H.inside ∧ localArcDepth d (J s) (roots s) a < ⊤ ∧
        ((localArcDepth d (J s) (roots s) a).toNat : ℤ) - origins s ≤ n := by
    unfold supportedArcProfile
    split_ifs with ha
    · constructor
      · rintro ⟨k, hk, hkn⟩
        exact ⟨ha.1, ha.2.1, ha.2.2, (Option.some.inj hk).le.trans hkn⟩
      · intro hn
        exact ⟨_, rfl, hn.2.2.2⟩
    · simp only [false_and, exists_false, false_iff]
      exact fun h => ha ⟨h.1, h.2.1, h.2.2.1⟩
  simp only [he]

/-- Numerical test of exactly the mask and infinity conversion used in
`RelativeArrays`: copy s has one finite arc, at index s. -/
def supportTestDepth (s a : ℕ) : ℕ∞ := if s = a then 1 else ⊤

def supportTestMasked (s a : ℕ) : ℤ :=
  if supportTestDepth 0 a < ⊤ then (supportTestDepth s a).toNat else 0

theorem supportTestMasked_finite : (range supportTestMasked).Finite := by
  apply (toFinite ({supportTestMasked 0, supportTestMasked 1} : Set (ℕ → ℤ))).subset
  rintro _ ⟨s, rfl⟩
  by_cases hs : s = 0
  · simp [hs]
  · right
    funext a
    by_cases ha : a = 0
    · simp [supportTestMasked, supportTestDepth, ha, hs]
    · simp [supportTestMasked, supportTestDepth, Ne.symm ha]

theorem supportTestSupport_infinite :
    (range (fun s => {a | supportTestDepth s a < ⊤})).Infinite := by
  apply Set.infinite_range_of_injective
  intro s t he
  have hs : s ∈ {a | supportTestDepth s a < ⊤} := by simp [supportTestDepth]
  have ht := (Set.ext_iff.mp he s).mp hs
  have : t = s := by
    by_contra hne
    simp [supportTestDepth, hne] at ht
  exact this.symm

end CriticalFK.P221
