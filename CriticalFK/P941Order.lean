import CriticalFK.P616Defs
import CriticalFK.P613Depth
import CriticalFK.P613Split
import CriticalFK.P723Scale
import CriticalFK.P617Area

/-! P941, part 4 (deterministic): the loops around 0 of one surface, ordered by inclusion; the number of loops which surround a loop and have at least the
area `a` outside (`bigger`) is different for different loops, and takes all values below a value which it takes. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

variable {W : Window} {h : Fld W} {Γ : LoopCollection} {L M N : Loop} {a : ℝ}

/-- The loops around 0 in the window. -/
def Lp (W : Window) (Γ : LoopCollection) : Set Loop :=
  {L | (∃ i : Occurrence Γ, occurrenceLoop i = L) ∧ S08.surroundsZero L ∧ L.trace ⊆ pt '' points W}
/-- Area outside. -/
def ar (h : Fld W) (L : Loop) : ℝ≥0∞ := S41.area 2 h (outside W L)
/-- The loops which `bigger` counts. -/
def Big (a : ℝ) (h : Fld W) (Γ : LoopCollection) (L : Loop) : Set Loop :=
  {M | M ∈ Lp W Γ ∧ L.trace ⊆ loopInterior M ∧ ENNReal.ofReal a ≤ ar h M}

theorem Lp.pole (hL : L ∈ Lp W Γ) : pole ∉ L.trace := P723.pole_of_sub hL.2.2
theorem Lp.simple (hΓ : Γ.IsSimpleDisjoint) (hL : L ∈ Lp W Γ) : L.IsSimple := by
  obtain ⟨⟨i, rfl⟩, -⟩ := hL
  exact hΓ.1 i

theorem occ_inj (hΓ : Γ.IsSimpleDisjoint) : Function.Injective (occurrenceLoop : Occurrence Γ → Loop) := fun i j e => by
  by_contra hn
  have h := hΓ.2 i j hn
  rw [e, disjoint_self] at h
  exact (P170.trace_nonempty (occurrenceLoop j)).ne_empty h

theorem bigger_eq (hΓ : Γ.IsSimpleDisjoint) : P616.bigger a W h Γ L = (Big a h Γ L).encard := by
  rw [P616.bigger, ← (occ_inj hΓ).injOn.encard_image]
  congr 1
  ext M
  constructor
  · rintro ⟨i, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨⟨⟨i, rfl⟩, h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨⟨i, rfl⟩, h1, h2⟩, h3, h4⟩
    exact ⟨i, ⟨h1, h2, h3, h4⟩, rfl⟩

theorem nested_or (hΓ : Γ.IsSimpleDisjoint) (hL : L ∈ Lp W Γ) (hM : M ∈ Lp W Γ) (hne : L ≠ M) :
    L.trace ⊆ loopInterior M ∨ M.trace ⊆ loopInterior L := by
  have hs := Lp.simple hΓ hL
  have hs' := Lp.simple hΓ hM
  have hp := Lp.pole hL
  have hp' := Lp.pole hM
  obtain ⟨⟨i, rfl⟩, h1, -⟩ := hL
  obtain ⟨⟨j, rfl⟩, h2, -⟩ := hM
  have hd := hΓ.2 i j fun e => hne (by rw [e])
  rcases P170.nested_or_disjoint hd with h | h | h
  · exact Or.inl (P613.trace_inside_of_inner_subset hs hp hd h)
  · exact Or.inr (P613.trace_inside_of_inner_subset hs' hp' hd.symm h)
  · exact (disjoint_left.1 h h1 h2).elim

theorem inner_mono (hΓ : Γ.IsSimpleDisjoint) (hL : L ∈ Lp W Γ) (hi : L.trace ⊆ loopInterior M) : loopInterior L ⊆ loopInterior M :=
  P613.inner_subset_of_trace_inside (Lp.simple hΓ hL) (Lp.pole hL) hi

theorem not_self (L : Loop) : ¬ L.trace ⊆ loopInterior L := fun h => by
  obtain ⟨z, hz⟩ := P170.trace_nonempty L
  exact h hz (Or.inl hz)

theorem ar_anti (hΓ : Γ.IsSimpleDisjoint) (hL : L ∈ Lp W Γ) (hi : L.trace ⊆ loopInterior M) : ar h M ≤ ar h L := by
  refine measure_mono fun z hz => ⟨hz.1, ?_⟩
  by_contra hn
  have h1 : pt z ∈ loopInterior M := by
    by_cases ht : pt z ∈ L.trace
    · exact hi ht
    · exact inner_mono hΓ hL hi fun h => h.elim ht hn
  exact h1 (Or.inr hz.2)

theorem Big.sub (hΓ : Γ.IsSimpleDisjoint) (hM : M ∈ Lp W Γ) (hi : L.trace ⊆ loopInterior M) (hA : ENNReal.ofReal a ≤ ar h M) :
    insert M (Big a h Γ M) ⊆ Big a h Γ L := by
  rintro N (rfl | ⟨h1, h2, h3⟩)
  · exact ⟨hM, hi, hA⟩
  · exact ⟨h1, hi.trans (inner_mono hΓ hM h2), h3⟩

theorem Big.not_mem : L ∉ Big a h Γ L := fun h => not_self L h.2.1

theorem Big.lt (hΓ : Γ.IsSimpleDisjoint) (hM : M ∈ Lp W Γ) (hi : L.trace ⊆ loopInterior M) (hA : ENNReal.ofReal a ≤ ar h M) :
    (Big a h Γ M).encard + 1 ≤ (Big a h Γ L).encard := by
  rw [← encard_insert_of_notMem Big.not_mem]
  exact encard_le_encard (Big.sub hΓ hM hi hA)

/-- Different loops have different numbers. -/
theorem Big.unique (hΓ : Γ.IsSimpleDisjoint) (hL : L ∈ Lp W Γ) (hM : M ∈ Lp W Γ) (aL : ENNReal.ofReal a ≤ ar h L) (aM : ENNReal.ofReal a ≤ ar h M)
    {m : ℕ} (nL : (Big a h Γ L).encard = m) (nM : (Big a h Γ M).encard = m) : L = M := by
  by_contra hne
  rcases nested_or hΓ hL hM hne with h | h
  · have := Big.lt hΓ hM h aM
    rw [nL, nM] at this
    exact absurd this (by exact_mod_cast (Nat.lt_succ_self m).not_ge)
  · have := Big.lt hΓ hL h aL
    rw [nL, nM] at this
    exact absurd this (by exact_mod_cast (Nat.lt_succ_self m).not_ge)

/-- All smaller numbers are taken. -/
theorem Big.exists_eq (hΓ : Γ.IsSimpleDisjoint) {m : ℕ} : ∀ (n : ℕ) {L : Loop}, L ∈ Lp W Γ → ENNReal.ofReal a ≤ ar h L →
    (Big a h Γ L).encard = n → m ≤ n → ∃ M ∈ Lp W Γ, ENNReal.ofReal a ≤ ar h M ∧ (Big a h Γ M).encard = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hL aL nL hmn
    rcases hmn.eq_or_lt with rfl | hlt
    · exact ⟨L, hL, aL, nL⟩
    have hf : (Big a h Γ L).Finite := finite_of_encard_eq_coe nL
    have hne : (Big a h Γ L).Nonempty := by
      rw [← encard_ne_zero, nL]
      exact_mod_cast (Nat.zero_le m |>.trans_lt hlt).ne'
    obtain ⟨M, hM, hmax⟩ := exists_max_image _ (fun M => (Big a h Γ M).encard) hf hne
    have h1 : Big a h Γ L ⊆ insert M (Big a h Γ M) := fun N hN => by
      by_cases e : N = M
      · exact Or.inl e
      rcases nested_or hΓ hN.1 hM.1 e with hi | hi
      · have h2 := (Big.lt hΓ hM.1 hi hM.2.2).trans (hmax N hN)
        have h3 : (Big a h Γ M).encard ≠ ⊤ := (hf.subset ((subset_insert _ _).trans (Big.sub hΓ hM.1 hM.2.1 hM.2.2))).encard_lt_top.ne
        exact absurd h2 (not_le.2 (ENat.lt_add_one_iff h3 |>.2 le_rfl))
      · exact Or.inr ⟨hN.1, hi, hN.2.2⟩
    have hf' : (Big a h Γ M).Finite := hf.subset ((subset_insert _ _).trans (Big.sub hΓ hM.1 hM.2.1 hM.2.2))
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hf'.encard_lt_top.ne
    have h2 := Big.lt hΓ hM.1 hM.2.1 hM.2.2
    have h3 : (Big a h Γ L).encard ≤ (Big a h Γ M).encard + 1 := (encard_le_encard h1).trans (encard_insert_le _ _)
    rw [← hk, nL] at h2 h3
    have h2' : k + 1 ≤ n := by exact_mod_cast h2
    have h3' : n ≤ k + 1 := by exact_mod_cast h3
    exact ih k (by omega) hM.1 hM.2.2 hk.symm (by omega)

/-- Finitely many loops in a compact set surround a given loop around 0. -/
theorem finite_between {K : Set ℂ} (hK : IsCompact K) (hΓ : Γ.IsSimpleDisjoint) (hL : S08.surroundsZero L) (hp : pole ∉ L.trace) :
    {M | M ∈ Lp W Γ ∧ M.trace ⊆ pt '' K ∧ L.trace ⊆ loopInterior M}.Finite := by
  obtain ⟨z, hz⟩ := P170.trace_nonempty L
  obtain ⟨x, rfl⟩ : ∃ x : ℂ, pt x = z := by
    induction z using OnePoint.rec with
    | infty => exact (hp hz).elim
    | coe x => exact ⟨x, rfl⟩
  have hx : x ≠ 0 := by rintro rfl; exact hL (Or.inl hz)
  obtain ⟨δ, hδ, hm⟩ := P613.small_trace_diameter hK (dist_pos.mpr hx.symm)
  refine ((ST3.finite_large_occurrences Γ δ hδ).image occurrenceLoop).subset ?_
  rintro M ⟨hM, hb, hi⟩
  have hs := Lp.simple hΓ hM
  have hpM := Lp.pole hM
  obtain ⟨⟨i, rfl⟩, h0, -⟩ := hM
  refine ⟨i, ?_, rfl⟩
  show δ < (occurrenceLoop i).diameter
  refine lt_of_not_ge fun hd => ?_
  exact (hm _ hb hd).not_ge (P613.dist_le_planeTrace hs hpM h0 (hi hz))

/-! ## Areas of the sides -/

theorem inside_meas (hs : L.IsSimple) (hp : pole ∉ L.trace) : MeasurableSet (inside L) := by
  rw [inside, P615.flat_interior hs hp]
  exact (InteractingSLE.WangWu.isOpen_jordanIn (P39.planeTrace_jordan hs hp)).measurableSet.diff (measurableSet_singleton 0)

theorem area_split (hW : W = pWin ∨ W = deletedPlane) (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points W)
    (hn : S41.area 2 h (flat L.trace) = 0) : mass 2 h = ar h L + S41.area 2 h (inside L) := by
  have hp : pole ∉ L.trace := P723.pole_of_sub hsub
  have hd : Disjoint (outside W L) (inside L) := disjoint_left.2 fun z ho hi => hi.1 (Or.inr ho.2)
  have h0 : ∀ z ∈ points W, z ≠ 0 := fun z hz => by
    rcases hW with rfl | rfl
    · exact P603.p_ne hz
    · rwa [S03F3.mem_deleted] at hz
  have hu : outside W L ∪ inside L = points W \ flat L.trace := by
    ext z
    have ho : pt z ∈ outer L → pt z ∉ L.trace := fun h => connectedComponentIn_subset L.traceᶜ pole h
    have hi := @P613.inner_in_window W hW L hs hsub z
    constructor
    · rintro (h | h)
      · exact ⟨h.1, ho h.2⟩
      · exact ⟨hi h, fun ht => h.1 (Or.inl ht)⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : pt z ∈ outer L
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨fun h => h.elim h2 h3, h0 z h1⟩
  rw [ar, ← measure_union hd (inside_meas hs hp), hu, measure_sdiff_null' (measure_mono_null inter_subset_right hn)]
  exact (measure_of_measure_compl_eq_zero (P617.area_supported h)).symm

end CriticalFK.P941
