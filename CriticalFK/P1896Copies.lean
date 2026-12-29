import CriticalFK.P1896Field
import CriticalFK.P1860Nice

/-! P1896: copies of the exploration with the same fields in U fall into finitely many classes which agree in an inner window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal Classical
namespace CriticalFK.P1896
open S11 P1759 P227

/-! ### One exploration -/

def baseOf (b : Base) : ComparisonBase := (P598.alone (idle b)).1

/-- What holds for almost every frame, without reference to windows. -/
structure Typ (u : Frame) : Prop where
  tidy : P1868.TidyBase u.2
  real : u.2.2.1 = u.1.1.1
  central : ∃ R, comparisonWalls u.2.1 u.2.2.2.1 = some R ∧ S10.WallParity false R ∧ R.loop.trace = u.1.2.trace
  charts : ∀ n, K13.Met (idle u.2) n → ValidQuantumChart P598.depth (baseOf u.2) 0 n
  disks : ∀ n, K13.Met (idle u.2) n → P223.GoodDisk (K13.quantum (idle u.2) n).disk
  good : Good u.2.1
  fair : P231.Fair u.2.1

theorem Typ.rooted {u : Frame} (h : Typ u) : Rooted u.2.1 u.2.2.2.1 := by
  obtain ⟨R, h1, h2, -⟩ := h.central; exact ⟨R, h1, h2⟩

theorem Typ.trace {u : Frame} (h : Typ u) : rootTrace u.2 = u.1.2.trace := by
  obtain ⟨R, h1, -, h3⟩ := h.central
  unfold rootTrace wallTrace; rw [h1]; exact h3

/-- Domain, kind and side determine the caller. -/
theorem Typ.unique {u : Frame} (h : Typ u) {n m : ℕ} (hn : isPresent u.2 n) (hm : isPresent u.2 m)
    (hD : (callerOf u.2 n).node.domain = (callerOf u.2 m).node.domain) (hk : (callerOf u.2 n).kind = (callerOf u.2 m).kind) : n = m :=
  slot_unique (d := P598.depth) (b := baseOf u.2) (s := 0) h.fair h.rooted hn hm hD hk

theorem Typ.large {u : Frame} (h : Typ u) {V : Window} (hV : Bornology.IsBounded (V : Set ℂ)) : LargeFinite V u.2 := fun _ hε =>
  (large_finite (d := P598.depth) (b := baseOf u.2) (s := 0) P598.depth_spec h.good h.fair h.rooted hV hε).subset fun _ hn => ⟨hn.1, hn.2.1.2, hn.2.2⟩

/-! ### Two explorations -/

def pairSlice (b b' : Base) : ℕ → P598.Slice
  | 0 => idle b
  | _ + 1 => idle b'

def pairBase (b b' : Base) : ComparisonBase := (P598.gather (pairSlice b b')).1

theorem half_iff (b : Base) (n : ℕ) : (callerOf b n).kind = 1 ↔ P1868.Half n := P1868.kind_half _ _ _ _

/-- The length in V is read from the pattern in V and the real field there. -/
theorem rim_eq {u u' : Frame} (h : Typ u) (h' : Typ u') {V : Window} (hF : restrictField V u.1.1.1 = restrictField V u'.1.1.1) {n m : ℕ}
    (hn : isPresent u.2 n) (hm : isPresent u'.2 m) (hp : restrictCaller (callerOf u.2 n) V [] = restrictCaller (callerOf u'.2 m) V []) :
    rimLength u.2 n V = rimLength u'.2 m V := by
  have hk : (callerOf u.2 n).kind = (callerOf u'.2 m).kind := congrArg CellPattern.kind hp
  by_cases h1 : (callerOf u.2 n).kind = 1
  · have e : ∀ {b : Base} {n : ℕ}, P1868.TidyBase b → P1868.Half n → rimLength b n V = 0 := fun {b n} hb hn => by
      have e : ((P598.alone (idle b)).1.quantum 0 n).disk.2.2 = 0 := (hb n hn).2
      unfold rimLength localBoundaryMeasure
      rw [e]; simp
    rw [e h.tidy ((half_iff _ _).1 h1), e h'.tidy ((half_iff _ _).1 (hk ▸ h1))]
  · have m1 : K13.Met (idle u.2) n := ⟨hn, h1⟩
    have m2 : K13.Met (idle u'.2) m := ⟨hm, fun e => h1 (hk.trans e)⟩
    have hD : points (callerOf u.2 n).node.domain ∩ points V = points (callerOf u'.2 m).node.domain ∩ points V := by
      have e : win (points (callerOf u.2 n).node.domain ∩ points V) = win (points (callerOf u'.2 m).node.domain ∩ points V) := congrArg CellPattern.domain hp
      have e2 : interior (points (callerOf u.2 n).node.domain ∩ points V) = interior (points (callerOf u'.2 m).node.domain ∩ points V) := congrArg points e
      have o : ∀ N : Window, interior (points N ∩ points V) = points N ∩ points V := fun N => (N.isOpen.inter V.isOpen).interior_eq
      rwa [o, o] at e2
    exact P223.length_local (P231.fits_slot (h.charts n m1)) (P231.fits_slot (h'.charts m m2)) hD (h.charts n m1).2.2 (h'.charts m m2).2.2
      (show restrictField V u.2.2.1 = restrictField V u'.2.2.1 by rw [h.real, h'.real]; exact hF) (h.disks n m1) (h'.disks m m2)

variable {U V : Window} {Z : Geo U V} {D : Data Z P598.depth}

/-- Two copies with the same finite data. -/
theorem agree {u u' : Frame} (h : Typ u) (h' : Typ u') (f : Fit Z P598.depth u.2.1) (f' : Fit Z P598.depth u'.2.1) (g : u.2.1 ∈ D.G) (g' : u'.2.1 ∈ D.G)
    (hF : restrictField U u.1.1.1 = restrictField U u'.1.1.1) (hJ : S10.localField Z.W₂ u.2.1 = S10.localField Z.W₂ u'.2.1)
    (hR : u.1.2.trace ⊆ onSphere U → u.1.2 = u'.1.2) (hR' : u'.1.2.trace ⊆ onSphere U → u'.1.2 = u.1.2)
    {k : ℕ} (hk : RootK U k u.2.1 u.2.2.2.1) (hk' : RootK U k u'.2.1 u'.2.2.2.1)
    (h1 : pats P598.depth (baseOf u.2) (D.O₀ k u.2.1) Z.W 0 = pats P598.depth (baseOf u'.2) (D.O₀ k u'.2.1) Z.W 0)
    (h2 : pics P598.depth (baseOf u.2) Z.A (D.O k u.2.1) 0 = pics P598.depth (baseOf u'.2) Z.A (D.O k u'.2.1) 0) :
    AgreeIn V (fun _ _ _ _ => True) u.2 u'.2 := by
  obtain ⟨e1, e2, e3, e4⟩ := D.same k _ _ hJ
  rw [← e1] at h1
  rw [← e2] at h2
  have hVW₂ : V ≤ Z.W₂ := fun x hx => Z.leW (Z.vw (subset_closure hx))
  have hVU : V ≤ U := hVW₂.trans Z.le2
  let b := pairBase u.2 u'.2
  have H : P227.Base P598.depth b Z.W₂ Z.A (D.O k u.2.1) := by
    refine ⟨fun s C hC => ?_, fun s r => ?_, fun i s C hC => ?_, D.leB k _, ?_⟩
    · cases s with
      | zero => exact (P221.plan_caller_readout f.good.geo f.good.read f.good.ball P598.depth_spec (by obtain ⟨R, r1, -⟩ := h.rooted; show (comparisonWalls u.2.1 u.2.2.2.1).isSome; rw [r1]; rfl) hC).2
      | succ s => exact (P221.plan_caller_readout f'.good.geo f'.good.read f'.good.ball P598.depth_spec (by obtain ⟨R, r1, -⟩ := h'.rooted; show (comparisonWalls u'.2.1 u'.2.2.2.1).isSome; rw [r1]; rfl) hC).2
    · cases s <;> cases r
      exacts [rfl, hJ, hJ.symm, rfl]
    · cases s
      exacts [f.fine i _ C hC, f'.fine i _ C hC]
    · refine (D.finR k u.2.1).subset ?_
      rintro _ ⟨s, C, hC, rfl⟩
      cases s with
      | zero => exact (D.pat _ g k _ C hk hC).2
      | succ s => have := (D.pat _ g' k _ C hk' hC).2; rwa [← e2, ← e4] at this
  have hp : P231.CopyPair Z.W₂ (b.scalar 0) (b.scalar 1) :=
    ⟨f.fair, f'.fair, D.walls _ g _ g' hJ false, D.walls _ g' _ g hJ.symm false, hJ, f.lift, f'.lift⟩
  have t1 : wallTrace (comparisonWalls (b.scalar 0)) (b.roots 0) = u.1.2.trace := h.trace
  have t2 : wallTrace (comparisonWalls (b.scalar 1)) (b.roots 1) = u'.1.2.trace := h'.trace
  have hm : RootsMeet Z.W₂ (b.scalar 0) (b.scalar 1) (b.roots 0) (b.roots 1) := by
    unfold RootsMeet
    rw [t1, t2, ← imp_iff_not_or]
    exact fun hs => by rw [hR' (hs.trans (image_mono Z.le2))]
  refine ⟨P223.localField_le hVW₂ hJ, fun hs => ?_, fun n hn ht => ?_⟩
  · rw [h.trace] at hs ⊢
    rw [h'.trace, hR (hs.trans (image_mono hVU))]
  · obtain ⟨m, m1, m2, m3⟩ := partner (b := b) (s := 0) (s' := 1) H hp h'.rooted hm (O₀ := D.O₀ k u.2.1) (W := Z.W) (V := V) h1.subset h2.subset
      (D.leV k _) Z.vw subset_closure Z.cW Z.leW Z.near hn ht.1 ht.2
    refine ⟨m, m1, ⟨m2, rim_eq h h' ?_ hn m1 m2, m3⟩, trivial⟩
    rw [← MoT.S03S2.rest_rest hVU le_top u.1.1.1, ← MoT.S03S2.rest_rest hVU le_top u'.1.1.1, hF]

/-! ### Classes -/

theorem classes_of_finite {K B : Type} {R : B → B → Prop} {ω : ℕ → B} (f : ℕ → K) (h : (range f).Finite) (H : ∀ s t, f s = f t → R (ω s) (ω t)) : Classes R ω := by
  have := h.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (range f)
  exact ⟨m, fun s => e ⟨f s, s, rfl⟩, fun s t hst => H s t (congrArg Subtype.val (e.injective hst))⟩

theorem union_finite {K : Type} {M : ℕ} (c : ℕ → Fin M) {F : ℕ → Set K} (hF : ∀ s, (F s).Finite) (h : ∀ s t, c s = c t → F s = F t) : (⋃ s, F s).Finite := by
  have : (range F).Finite := by
    have h2 := finite_of_key (I := (univ : Set ℕ)) (k := c) (f := F) (toFinite _) fun s _ t _ e => h s t e
    rwa [image_univ] at h2
  have h3 := Finite.sUnion this (by rintro _ ⟨s, rfl⟩; exact hF s)
  rwa [sUnion_range] at h3

theorem wide_congr {k : ℕ} {a b : ST3.Loop} (h : a.trace = b.trace) (hw : Wide U k a) : Wide U k b := by
  unfold Wide at *; rwa [← h]

/-- One scale for the central rings of all copies. -/
theorem exists_scale {ω : ℕ → Frame} (hT : ∀ s, Typ (ω s)) (hR : Classes (fun u u' => u.1.2.trace ⊆ onSphere U → u.1.2 = u'.1.2) ω) :
    ∃ k, ∀ s, RootK U k (ω s).2.1 (ω s).2.2.2.1 := by
  obtain ⟨M, c, hc⟩ := hR
  have one : ∀ s, ∃ k₀, ∀ k, k₀ ≤ k → ∀ U', Wide U' k (ω s).1.2 := fun s => by
    obtain ⟨R, h1, h2, h3⟩ := (hT s).central
    have ho := P231.occurs_of (hT s).fair h1 h2
    have hv := P202.valid_of ((hT s).fair.good.valid false) ho
    have hpole := ((hT s).fair.good.ok R ho).1
    obtain ⟨x, hx, y, hy, hxy⟩ := P209.simple_trace_nontrivial hv.1
    cases x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe x =>
      cases y using OnePoint.rec with
      | infty => exact absurd hy hpole
      | coe y => exact exists_wide_all ⟨x, y, fun e => hxy (by rw [e]), h3 ▸ hx, h3 ▸ hy⟩
  have cls : ∀ j : Fin M, ∃ k₀, ∀ k, k₀ ≤ k → ∀ s, c s = j → ∀ U' : Window, U' ≤ U → Wide U' k (ω s).1.2 := fun j => by
    by_cases hj : ∃ s, c s = j ∧ (ω s).1.2.trace ⊆ onSphere U
    · obtain ⟨s, e, hs⟩ := hj
      obtain ⟨k₀, hk⟩ := one s
      exact ⟨k₀, fun k hk' t ht U' _ => hc s t (e.trans ht.symm) hs ▸ hk k hk' U'⟩
    · exact ⟨0, fun k _ s hs U' hU => Or.inl fun h => hj ⟨s, hs, h.trans (image_mono hU)⟩⟩
  choose k hk using cls
  refine ⟨Finset.univ.sup k, fun s => ?_⟩
  obtain ⟨R, h1, h2, h3⟩ := (hT s).central
  exact ⟨R, h1, h2, fun U' hU => wide_congr h3.symm (hk (c s) _ (Finset.le_sup (Finset.mem_univ _)) s rfl U' hU)⟩

/-- **Finitely many classes for V.** -/
theorem classes_at (Z : Geo U V) (D : Data Z P598.depth) {ω : ℕ → Frame} (hT : ∀ s, Typ (ω s)) (hf : ∀ s, Fit Z P598.depth (ω s).2.1) (hG : ∀ s, (ω s).2.1 ∈ D.G)
    (hF : ∀ s t, restrictField U (ω s).1.1.1 = restrictField U (ω t).1.1.1)
    (hJ : Classes (fun u u' => S10.localField Z.W₂ u.2.1 = S10.localField Z.W₂ u'.2.1) ω)
    (hR : Classes (fun u u' => u.1.2.trace ⊆ onSphere U → u.1.2 = u'.1.2) ω) :
    Classes (fun u u' => AgreeIn V (fun _ _ _ _ => True) u.2 u'.2) ω := by
  obtain ⟨k, hk⟩ := exists_scale hT hR
  obtain ⟨M, c, hc⟩ := hJ
  obtain ⟨M', c', hc'⟩ := hR
  let P : ℕ → Set CellPattern := fun s => pats P598.depth (baseOf (ω s).2) (D.O₀ k (ω s).2.1) Z.W 0
  let R : ℕ → Set (Pic Z.m) := fun s => pics P598.depth (baseOf (ω s).2) Z.A (D.O k (ω s).2.1) 0
  have hP : (⋃ s, D.P k (ω s).2.1).Finite := union_finite c (fun s => D.finP k _) fun s t e => (D.same k _ _ (hc s t e)).2.2.1
  have hR : (⋃ s, D.R k (ω s).2.1).Finite := union_finite c (fun s => D.finR k _) fun s t e => (D.same k _ _ (hc s t e)).2.2.2
  refine classes_of_finite (fun s => (c s, c' s, P s, R s)) ?_ fun s t e => ?_
  · refine (finite_univ.prod (finite_univ.prod (hP.finite_subsets.prod hR.finite_subsets))).subset ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨mem_univ _, mem_univ _, ?_, ?_⟩
    · rintro _ ⟨C, h1, h2, rfl⟩
      exact mem_iUnion.2 ⟨s, (D.pat _ (hG s) k _ C (hk s) h1).1 h2⟩
    · rintro _ ⟨C, h1, -, rfl⟩
      exact mem_iUnion.2 ⟨s, (D.pat _ (hG s) k _ C (hk s) h1).2⟩
  · obtain ⟨a1, e⟩ := Prod.mk.inj e
    obtain ⟨a2, e⟩ := Prod.mk.inj e
    obtain ⟨a3, a4⟩ := Prod.mk.inj e
    exact agree (hT s) (hT t) (hf s) (hf t) (hG s) (hG t) (hF s t) (hc s t a1) (hc' s t a2) (hc' t s a2.symm) (hk s) (hk t) a3 a4

/-- Agreement passes to smaller windows. -/
theorem agree_mono {V V' : Window} (h : V ≤ V') {b b' : Base} (H : AgreeIn V' (fun _ _ _ _ => True) b b') : AgreeIn V (fun _ _ _ _ => True) b b' := by
  have hs : points V ⊆ points V' := h
  have rim : ∀ b n, rimLength b n V = (rimLength b n V').restrict (onSphere V) := fun b n => by
    unfold rimLength localBoundaryMeasure
    rw [Measure.restrict_restrict (P223.open_on V).measurableSet, inter_eq_self_of_subset_left (show onSphere V ⊆ onSphere V' from image_mono hs)]
  refine ⟨P223.localField_le h H.1, fun hr => H.2.1 (hr.trans (image_mono hs)), fun n hn ht => ?_⟩
  obtain ⟨m, m1, ⟨m2, m3, m4⟩, -⟩ := H.2.2 n hn ⟨ht.1.mono (inter_subset_inter_right _ hs), ht.2.mono (inter_subset_inter_right _ hs)⟩
  exact ⟨m, m1, ⟨restrict_smaller h m2, by rw [rim, rim, m3], fun hi => m4 (hi.imp (fun x => x.trans hs) fun x => x.trans hs)⟩, trivial⟩

end CriticalFK.P1896
#print axioms CriticalFK.P1896.classes_at
#print axioms CriticalFK.P1896.agree_mono
