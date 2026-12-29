import CriticalFK.P84RingCut
import CriticalFK.P84Weights
import CriticalFK.P84Types

/-! For every filling of the right volume there are exactly `2n` marked rooted
maps with that cut, all with the same number of loops. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

theorem col_unique {X : Type} {a p : X → X} {cr : X → Prop} {c c' : X → Bool} (hc : Conn a p)
    (h : Col a p cr c) (h' : Col a p cr c') {x : X} (hx : c x = c' x) : c = c' := by
  have ha : ∀ z, c (a z) = c' (a z) ↔ c z = c' z := by
    intro z
    have h1 := h.2 z
    have h2 := h'.2 z
    have h3 : c z ≠ c (a z) ↔ c' z ≠ c' (a z) := h1.symm.trans h2
    revert h3
    cases c z <;> cases c (a z) <;> cases c' z <;> cases c' (a z) <;> simp
  exact funext fun y => (hc x y (fun z => c z = c' z)
    (fun z => ⟨ha z, by
      change c (p z) = c' (p z) ↔ _
      rw [← h.1, ← h'.1]; exact ha z⟩)).mp hx

theorem Col.pull {X Z : Type} {a p : X → X} {cr : X → Prop} {a' p' : Z → Z} {cr' : Z → Prop}
    {c : Z → Bool} (h : Col a' p' cr' c) {f : X ≃ Z} (hf : Iso a p cr a' p' cr' f) :
    Col a p cr (fun x => c (f x)) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change c (f (a x)) = c (f (p x)); rw [hf.flip, hf.face]; exact h.1 _
  · change _ ↔ c (f x) ≠ c (f (a x)); rw [hf.cross, hf.flip]; exact h.2 _

/-- Volume and loops of a sphere isomorphic to a glued map. -/
theorem sphere_counts {k l : ℕ} (hkl : 0 < k + l) {w : RingWord k l} {D : Disk k} {E : Disk l}
    {T : ColoredSphere} {f : Dart T.1 ≃ RingDart D E}
    (hf : Iso (edgeFlip T.1) (faceRotation (representative T.2.val).1.val)
      (dcr (representative T.2.val)) (ringFlip D E) (ringNext w D E) (ringCrossed D E) f) :
    sphereVolume T = diskVolume D + diskVolume E + (k + l) ∧
      sphereLoops T = diskLoops D + diskLoops E + 1 := by
  obtain ⟨al, ph, c, hal, hph, -, -⟩ := glue_sphere hkl w D E
  obtain ⟨h1, h2⟩ := glue_counts hkl w D E al ph hal hph
  have h3 : sphereVolume T = cyc (faceRotation (representative T.2.val).1.val) :=
    cyc_eq_vertexCount _
  have h4 : sphereLoops T = _ := loopCount_eq (representative T.2.val)
  constructor
  · rw [h3, ← h1]
    exact cyc_conj _ _ f fun x => (hf.face x).trans (hph _).symm
  · rw [h4, ← h2]
    exact lps_iso f ⟨fun x => (hf.flip x).trans (hal _).symm,
      fun x => (hf.face x).trans (hph _).symm, hf.cross⟩

abbrev CutAt {n : ℕ+} (M : ST1.F n) (t : Flag n) {k l : ℕ} (w : RingWord k l) (D : Disk k)
    (E : Disk l) : Prop :=
  Cut (tutteFlip (representative M)) (tutteNext (representative M))
    (linkSide (representative M)) (.inl t) w D E

theorem cut_pos {n : ℕ+} {M : ST1.F n} {t : Flag n} {k l : ℕ} {w : RingWord k l} {D : Disk k}
    {E : Disk l} (h : CutAt M t w D E) : 0 < k + l := by
  obtain ⟨g, -, i, -⟩ := h
  have := i.isLt; omega

theorem cut_counts (ht : U3_tutte) {n : ℕ+} {M : ST1.F n} {t : Flag n} {k l : ℕ} {w : RingWord k l}
    {D : Disk k} {E : Disk l} (h : CutAt M t w D E) :
    diskVolume D + diskVolume E + (k + l) = 2 * (n : ℕ) ∧
      ell (representative M).1.val (representative M).2 = diskLoops D + diskLoops E + 1 := by
  have hkl := cut_pos h
  obtain ⟨g, hg, -⟩ := h
  obtain ⟨e, he⟩ := ht.1 n
  obtain ⟨hT, hL⟩ := he M
  obtain ⟨f, hf, -⟩ := relation_iso hT
  obtain ⟨h1, h2⟩ := sphere_counts hkl (hf.trans hg)
  exact ⟨h1.symm.trans (e M).property, hL.symm.trans h2⟩

theorem ringCut_iff' (ht : U3_tutte) {n : ℕ+} (M : ST1.F n) (t : Flag n) (hb : t.2 = false)
    {k l : ℕ} (w : RingWord k l) (D : Disk k) (E : Disk l) :
    IsRingCut ⟨M, _, t, rfl⟩ w D E ↔ CutAt M t w D E := by
  rw [ringCut_iff ht]
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  obtain ⟨w', D', E', h'⟩ := cut_exists (representative M) (side_facts ht M) hb rfl rfl
  obtain ⟨h1, h2⟩ := cut_types h h'
  exact ⟨h1, h2, h⟩

theorem half_flags (n : ℕ+) : Nat.card {t : Flag n // t.2 = false} = 2 * (n : ℕ) := by
  have e : {t : Flag n // t.2 = false} ≃ Dart n :=
    ⟨fun t => t.1.1, fun d => ⟨(d, false), rfl⟩, by rintro ⟨⟨d, b⟩, h⟩; cases h; rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-- Exactly `2n` marked rooted maps have a given cut of volume `2n`. -/
theorem fiber_card (ht : U3_tutte) (n : ℕ+) {k l : ℕ} (hkl : 0 < k + l) (w : RingWord k l)
    (D : Disk k) (E : Disk l) (hv : diskVolume D + diskVolume E + (k + l) = 2 * (n : ℕ)) :
    Nat.card {x : ST1.F n × Flag n // x.2.2 = false ∧ CutAt x.1 x.2 w D E} = 2 * (n : ℕ) := by
  obtain ⟨al, ph, c, hal, hph, hc, hS⟩ := glue_sphere hkl w D E
  obtain ⟨e, he⟩ := ht.1 n
  let s : RingDart D E := .inr (⟨0, hkl⟩, true)
  have hs := hS s trivial (hc _ _)
  have hal' : (al : RingDart D E → RingDart D E) = ringFlip D E := funext hal
  have hph' : (ph : RingDart D E → RingDart D E) = ringNext w D E := funext hph
  have hcol : Col (ringFlip D E) (ringNext w D E) (ringCrossed D E) c := by
    rw [← hal', ← hph']; exact hs.col
  let IsoM (M : ST1.F n) (g : TutteSide (representative M) ≃ RingDart D E) : Prop :=
    Iso (tutteFlip (representative M)) (tutteNext (representative M)) (linkSide (representative M))
      (ringFlip D E) (ringNext w D E) (ringCrossed D E) g
  have hrig : ∀ (M : ST1.F n) (g g'), IsoM M g → IsoM M g' → ∀ x, g x = g' x → g = g' :=
    fun M g g' h h' x hx => Iso.rigid (side_facts ht M).conn
      (P70.tutteFlipPerm (representative M)).injective
      (P70.tutteNextPerm (representative M)).injective h h' hx
  have hside : ∀ (M : ST1.F n) (g), IsoM M g → ∀ x, P70.sideColor (representative M) x = c (g x) →
      ∀ y, P70.sideColor (representative M) y = c (g y) := by
    intro M g h x hx
    exact congrFun (col_unique (side_facts ht M).conn (side_col _) (hcol.pull h) hx)
  let P := {x : ST1.F n × Flag n // x.2.2 = false ∧ CutAt x.1 x.2 w D E}
  let Mk := {y : RingDart D E // ringCrossed D E y ∧ c y = true}
  have hP : ∀ x : P, ∃ g, IsoM x.1.1 g ∧ g (.inl x.1.2) = s := by
    rintro ⟨⟨M, t⟩, hb, g, hg, i, hi, h0⟩
    refine ⟨g, hg, h0.trans ?_⟩
    rw [show i = ⟨0, hkl⟩ from Fin.ext hi]
  choose g hg hgs using hP
  have hgc : ∀ (x : P) y, P70.sideColor (representative x.1.1) y = c (g x y) := by
    intro x
    refine hside _ _ (hg x) (.inl x.1.2) ?_
    rw [hgs]
    change (!x.1.2.2) = c s
    rw [x.2.1, hc]; rfl
  let ψ : P → Mk := fun x => ⟨g x (.inl (root n, false)), (hg x).cross _ |>.mp ⟨_, rfl⟩,
    (hgc x _).symm⟩
  have hinj : Function.Injective ψ := by
    intro x x' hxx
    have h0 : g x (.inl (root n, false)) = g x' (.inl (root n, false)) := congrArg Subtype.val hxx
    obtain ⟨f, hf, hr⟩ := relation_iso (he x.1.1).1
    obtain ⟨f', hf', hr'⟩ := relation_iso (he x'.1.1).1
    have hM : x.1.1 = x'.1.1 := by
      apply e.injective
      apply Subtype.ext
      refine sphere_ext _ _ (((f.trans (g x)).trans (g x').symm).trans f'.symm)
        (((hf.trans (hg x)).trans (hg x').symm).trans hf'.symm) ?_
      change f'.symm ((g x').symm (g x (f _))) = _
      rw [hr, h0, Equiv.symm_apply_apply, ← hr', Equiv.symm_apply_apply]
    obtain ⟨⟨M, t⟩, hx⟩ := x
    obtain ⟨⟨M', t'⟩, hx'⟩ := x'
    change M = M' at hM
    subst hM
    have h1 := hrig M _ _ (hg ⟨(M, t), hx⟩) (hg ⟨(M, t'), hx'⟩) _ h0
    have h2 := (hgs ⟨(M, t), hx⟩).trans (hgs ⟨(M, t'), hx'⟩).symm
    rw [← h1] at h2
    have h3 := Sum.inl.inj ((g ⟨(M, t), hx⟩).injective h2)
    change t = t' at h3
    subst h3; rfl
  have hsurj : ∀ y : Mk, ∃ x : P, ψ x = y := by
    rintro ⟨y, hy, hcy⟩
    obtain ⟨T, f, hf, hr⟩ := realize_sphere (hS y hy hcy)
    rw [hal', hph'] at hf
    have hT : sphereVolume T = 2 * (n : ℕ) := (sphere_counts hkl hf).1.trans hv
    obtain ⟨M, hM⟩ : ∃ M, (e M).val = T := ⟨e.symm ⟨T, hT⟩, by rw [Equiv.apply_symm_apply]⟩
    have hrel := (he M).1
    rw [hM] at hrel
    obtain ⟨f', hf', hr'⟩ := relation_iso hrel
    let g' : TutteSide (representative M) ≃ RingDart D E := f'.symm.trans f
    have hg' : IsoM M g' := hf'.symm.trans hf
    have hgy : g' (.inl (root n, false)) = y := by
      change f (f'.symm _) = y
      rw [← hr', Equiv.symm_apply_apply, hr]
    have hside' := hside M g' hg' (.inl (root n, false)) (by rw [hgy, hcy]; rfl)
    obtain ⟨t, ht'⟩ := (hg'.cross (g'.symm s)).mpr (by rw [Equiv.apply_symm_apply]; trivial)
    have hts : g' (.inl t) = s := by rw [← ht', Equiv.apply_symm_apply]
    have hb : t.2 = false := by
      have h1 := hside' (.inl t)
      rw [hts, hc] at h1
      change (!t.2) = true at h1
      simpa using h1
    let x : P := ⟨(M, t), hb, g', hg', ⟨0, hkl⟩, rfl, hts⟩
    have hgx : g x = g' := hrig M _ _ (hg x) hg' (.inl t) ((hgs x).trans hts.symm)
    refine ⟨x, Subtype.ext ?_⟩
    change g x (.inl (root n, false)) = y
    rw [hgx, hgy]
  have h1 : Nat.card P = Nat.card Mk := Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)
  obtain ⟨x₀, -⟩ := hsurj ⟨s, trivial, hc _ _⟩
  let φ : {t : Flag n // t.2 = false} → Mk := fun t => ⟨g x₀ (.inl t.1),
    ((hg x₀).cross _).mp ⟨_, rfl⟩, by
      rw [← hgc]; change (!t.1.2) = true; rw [t.2]; rfl⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro t t' h
      exact Subtype.ext (Sum.inl.inj ((g x₀).injective (congrArg Subtype.val h)))
    · rintro ⟨y, hy, hcy⟩
      obtain ⟨t, ht'⟩ := ((hg x₀).cross ((g x₀).symm y)).mpr (by rwa [Equiv.apply_symm_apply])
      have hty : g x₀ (.inl t) = y := by rw [← ht', Equiv.apply_symm_apply]
      have h2 := hgc x₀ (.inl t)
      rw [hty, hcy] at h2
      change (!t.2) = true at h2
      exact ⟨⟨t, by simpa using h2⟩, Subtype.ext hty⟩
  exact h1.trans ((Nat.card_congr (Equiv.ofBijective φ hφ)).symm.trans (half_flags n))

#print axioms fiber_card
end CriticalFK.P84
