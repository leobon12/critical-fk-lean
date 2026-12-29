import CriticalFK.P579Transfer

/-! H19, second repair of the plan of Lemma 10.16: more room in `P579.SamePlace` and `P579.Carried`.
The tip path of a retained ring step is the least code among the shortest flag-line paths; in a completion
it may run through retained flags which are two stars, not one, from the omitted far data. So the clauses
`near`, `far` and `SamePlace` speak of two stars. The separator is three stars away, so `GapTransfer` keeps
its proof. All other words are those of `P579PlanCarried`, `P579Plan`, `P579Transfer`.
Third repair: for an initial wall the rims are compared by HALF slots. A whole slot which is a loop does
not show its direction, and a completion could reflect the block behind it. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.H19
open I01 P579

/-- The half of a side at its origin (`false`) and the half at its end (`true`). -/
def halfSide {n : ℕ+} (M : ST1.Decorated n) (b : Bool) : S03.TutteSide M → Set (ST1.FlagSphere M.1.val)
  | .inl t => tutteSideTrace M (.inl t)
  | .inr q => let t := S03.triangleFlag M q
      ST1.flagInclusion M.1.val (if b then t else S03.seam M t) ''
        {p | ST1.barycentric p (if t.1.1 ∈ M.2 then 2 else 0) = 0}

/-- A half of slot `i` of the rim. -/
def slotHalf {n : ℕ+} {M : ST1.Decorated n} (T : EmbeddedDisk M) (i : ℕ) (b : Bool) : Set (ST1.FlagSphere M.1.val) :=
  ((S03.boundaryDart T.filling.2 i).map fun a => halfSide M b (T.dart a)).getD {T.tip}

section Tips
variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)

variable {d : ℕ} (a : Fin d) (z : BalancedCompletion red d)
  (φ : JSphere J → JSphere z.joined) (σ : ST1.Dart (ST4.size J.index) →
    ST1.Dart (ST4.size z.joined.index)) (N F : Set (JSphere z.joined))

/-- Two sets have the same place: both retained and related by `φ`, or both on the omitted
near side, or both on the omitted far side. -/
def SamePlace (S : Set (JSphere J)) (S' : Set (JSphere z.joined)) : Prop :=
  (S ⊆ quietY red e r P y J ∧ S' = φ '' S) ∨
  (S ⊆ (starHull (Coloured.interiorAt red J))^[2] (nearY red e r P y J) ∧ S' ⊆ N) ∨
  (S ⊆ (starHull (Coloured.interiorAt red J))^[2] (farY red e r P y J) ∧ S' ⊆ F)

/-- The retained flags of `y` lie in the completion `z`; the rest of the disk of `z` is the union
of two disjoint closed sets, `N` with the omitted near data and `F` with the omitted far data. -/
structure Carried : Prop where
  cont : ContinuousOn φ (quietY red e r P y J)
  inj : InjOn φ (quietY red e r P y J)
  cell : MapsTo φ (quietY red e r P y J) (Coloured.interiorAt red z.joined).cell
  flag : ∀ t ∈ quietFlags (Coloured.interiorAt red J) (nearY red e r P y J ∪ farY red e r P y J),
    ∃ t' ∈ (Coloured.interiorAt red z.joined).flags, ∀ p, φ (ST1.flagInclusion _ t p) = ST1.flagInclusion _ t' p
  edge : ∀ d ∈ quietDartsY red e r P y J, ∀ p, ST1.barycentric p 2 = 0 →
    φ (ST1.flagInclusion _ (d,false) p) = ST1.flagInclusion _ (σ d,false) p
  flip : ∀ d ∈ quietDartsY red e r P y J, σ (ST1.edgeFlip _ d) = ST1.edgeFlip _ (σ d)
  dart : InjOn σ (quietDartsY red e r P y J)
  closed : IsClosed N ∧ IsClosed F ∧ Disjoint N F
  cover : N ∪ φ '' quietY red e r P y J ∪ F = (Coloured.interiorAt red z.joined).cell
  near : ∀ x ∈ quietY red e r P y J, φ x ∈ N → x ∈ (starHull (Coloured.interiorAt red J))^[2] (nearY red e r P y J)
  far : ∀ x ∈ quietY red e r P y J, φ x ∈ F → x ∈ (starHull (Coloured.interiorAt red J))^[2] (farY red e r P y J)
  room : outerCut e r false < completionBase a z ∧
    completionBase a z + outerCut e r true < z.1.1.main.word.length
  outer : ∀ u < z.1.1.main.word.length,
    (u < completionBase a z - outerCut e r false ∨ completionBase a z + outerCut e r true ≤ u) →
    ∀ v ∈ Icc (u : ℝ) (u+1), (finiteBalancedGeometry red z.1.1.main).trajectory v ∈ z.joined.place '' F
  gap : ∀ v ∈ Icc ((completionBase a z - innerCut e r : ℕ) : ℝ)
      ((completionBase a z + innerCut e r : ℕ) : ℝ),
    (finiteBalancedGeometry red z.1.1.main).trajectory v ∈ z.joined.place '' N
  before : ∀ i ≤ outerCut e r false, ∃ x', (finiteBalancedGeometry red z.1.1.main).trajectory
      ((completionBase a z - i : ℕ) : ℝ) = z.joined.place x' ∧
    H19.SamePlace red e r P y J z φ N F {tipAt red y J (y.base - i)} {x'}
  after : ∀ i ≤ outerCut e r true, ∃ x', (finiteBalancedGeometry red z.1.1.main).trajectory
      ((completionBase a z + i : ℕ) : ℝ) = z.joined.place x' ∧
    H19.SamePlace red e r P y J z φ N F {tipAt red y J (y.base + i)} {x'}
  rim : e.kind ≠ .initialWall →
    ∀ i < (Coloured.interiorAt red z.joined).filling.1, (Coloured.interiorAt red z.joined).slotTrace i ⊆ F
  /-- For an initial wall the rims agree on a window of HALF slots, in the same order. -/
  wall : e.kind = .initialWall → ∃ lo lo' len : ℕ, 1 ≤ lo ∧ 1 ≤ lo' ∧
    lo + len < (Coloured.interiorAt red J).filling.1 ∧ lo' + len < (Coloured.interiorAt red z.joined).filling.1 ∧
    (∀ i < (Coloured.interiorAt red J).filling.1, (i ≤ lo ∨ lo + len ≤ i) →
      (Coloured.interiorAt red J).slotTrace i ⊆ farY red e r P y J) ∧
    (∀ i < (Coloured.interiorAt red z.joined).filling.1, (i ≤ lo' ∨ lo' + len ≤ i) →
      (Coloured.interiorAt red z.joined).slotTrace i ⊆ F) ∧
    ∀ k ≤ len, ∀ b : Bool, H19.SamePlace red e r P y J z φ N F (H19.slotHalf (Coloured.interiorAt red J) (lo+k) b)
      (H19.slotHalf (Coloured.interiorAt red z.joined) (lo'+k) b)

end Tips

/-- The names, and all completions of the record of a buffered regular ordinary sample whose near
and far set are three stars apart. The two cases of `hasHelper` are proved separately. -/
def CarriedFor (helper : Bool) : Prop := ∃ N : IncidenceNames,
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (e : PassageCase) (a : Fin c.moment) (level : ℕ → ℤ),
    buffers.Admissible → S20.AdmissibleSequence c s → e.Valid c.moment → e.hasHelper = helper →
    (∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) →
    ∀ᶠ n in atTop, let r := levelTime c (s n) (level n)
      let P := levelPerimeter c (s n) (level n)
      ∀ y ∈ targetedBuffered e r P, let R := passageRecord e r P (targetedView e r y)
        RegularRecord e r P R → ∀ J, Coloured.joinedAt buffers.red y.main.2 = some J →
        Disjoint ((starHull (Coloured.interiorAt buffers.red J))^[3] (nearY buffers.red e r P y J)) (farY buffers.red e r P y J) →
        TipEnds buffers.red e r P y J ∧ ∃ x : ST1.Dart (ST4.size J.index) → ℕ,
          InjOn x (quietDartsY buffers.red e r P y J) ∧
          (∀ q ∈ quietDartsY buffers.red e r P y J, Listed (N.apply R) (x q)) ∧
          ∀ z : BalancedCompletion buffers.red c.moment,
            N.apply (passageRecord e r P (actualView e r a z.1)) = N.apply R →
            S20.Buffered e.regime r P (buffersOf e r P (testGrid c (s n)) (actualView e r a z.1))
              R.helper.isSome (decide (R.tags.transfer ≠ .none)) false →
            ∃ φ σ N F, H19.Carried buffers.red e r P y J a z φ σ N F

/-- `P579.GapPlain` with two stars. -/
def GapPlain : Prop := Drawing → H19.CarriedFor false

/-- `P579.GapHelped` with two stars. -/
def GapHelped : Prop := Drawing → H19.CarriedFor true

/-- `P579.GapTransfer` with two stars in `Carried`. -/
def GapTransfer : Prop := ∀ (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample)
  (J : JoinedDisk y.main.1 y.main.2) (budget : ℝ), Coloured.joinedAt red y.main.2 = some J →
  P579.ProtectedSeparator red e r P y 3 budget →
    Disjoint ((starHull (Coloured.interiorAt red J))^[3] (nearY red e r P y J)) (farY red e r P y J) ∧
    (TipEnds red e r P y J → ∀ (R : PassageRecord) (x : ST1.Dart (ST4.size J.index) → ℕ),
      InjOn x (quietDartsY red e r P y J) → (∀ q ∈ quietDartsY red e r P y J, Listed R (x q)) →
      ∃ C : S20.SeparatorCertificate, S20.EncodedBy R C ∧ C.Odd ∧ C.cost ≤ budget ∧
        C.edges.length = C.pathOrder.length - 1 ∧
        ∀ (d : ℕ) (a : Fin d) (z : BalancedCompletion red d) φ σ N F,
          H19.Carried red e r P y J a z φ σ N F → ∃ j, P579.CertificateMatches a C z e r j)

/-- One case of `hasHelper`: the conclusion of the transfer for its own names. -/
theorem transfer_case (hT : H19.GapTransfer) {helper : Bool} (hc : H19.CarriedFor helper) :
    ∃ N : IncidenceNames, ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
      (s : ℕ → S20.LargeParameters) (e : PassageCase) (a : Fin c.moment) (level : ℕ → ℤ),
      buffers.Admissible → S20.AdmissibleSequence c s → e.Valid c.moment → e.hasHelper = helper →
      (∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) →
      ∀ᶠ n in atTop, let r := levelTime c (s n) (level n)
        let P := levelPerimeter c (s n) (level n)
        ∀ y ∈ targetedBuffered e r P, let R := passageRecord e r P (targetedView e r y)
          RegularRecord e r P R → ∀ budget : ℝ, P579.ProtectedSeparator buffers.red e r P y 3 budget →
          ∃ C : S20.SeparatorCertificate, S20.EncodedBy (N.apply R) C ∧ C.Odd ∧ C.cost ≤ budget ∧
            ∀ z : BalancedCompletion buffers.red c.moment,
              N.apply (passageRecord e r P (actualView e r a z.1)) = N.apply R →
              S20.Buffered e.regime r P (buffersOf e r P (testGrid c (s n)) (actualView e r a z.1))
                R.helper.isSome (decide (R.tags.transfer ≠ .none)) false → P579.Present a e r C z := by
  obtain ⟨N, hN⟩ := hc
  refine ⟨N, fun c buffers s e a level h1 h2 h3 h4 h5 => ?_⟩
  filter_upwards [hN c buffers s e a level h1 h2 h3 h4 h5] with n hn
  intro r P y hy R hR budget hp
  obtain ⟨J, hJ, -⟩ := id hp
  obtain ⟨hd, hC⟩ := hT buffers.red e _ _ y J budget hJ hp
  obtain ⟨ht, x, hx, hl, hz⟩ := hn y hy hR J hJ hd
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := hC ht _ x hx hl
  refine ⟨C, c1, c2, c3, fun z hz1 hz2 => ?_⟩
  obtain ⟨φ, σ, N', F, hφ⟩ := hz z hz1 hz2
  exact present_of_match c4 (c5 _ a z φ σ N' F hφ)

theorem SeparatorTransfer_own (hD : GapDrawing) (h1 : H19.GapPlain) (h2 : H19.GapHelped)
    (hT : H19.GapTransfer) : P579.SeparatorTransfer_actual := by
  obtain ⟨N₁, hN₁⟩ := H19.transfer_case hT (h1 hD)
  obtain ⟨N₂, hN₂⟩ := H19.transfer_case hT (h2 hD)
  refine ⟨pick N₁ N₂, 3, ?_⟩
  intro c buffers s interval e a level hb hs he hl
  have tags : ∀ (r P : ℝ) (w : PassageView), (passageRecord e r P w).tags = e.tags :=
    fun r P w => passageRecord_tags e r P w
  by_cases hh : e.hasHelper = true
  · filter_upwards [hN₂ c buffers s e a level hb hs he hh hl] with n hn
    intro r P y hy R hR budget hp
    obtain ⟨C, c1, c2, c3, c4⟩ := hn y hy hR budget hp
    have key : ∀ w, (pick N₁ N₂).apply (passageRecord e (levelTime c (s n) (level n))
        (levelPerimeter c (s n) (level n)) w) = N₂.apply (passageRecord e _ _ w) := fun w => by
      rw [pick_apply N₁ N₂ (tags _ _ _), ite_eq_left hh]
    refine ⟨C, (key _).symm ▸ c1, c2, c3, ?_⟩
    rintro z ⟨-, hz1, hz2⟩
    refine c4 z ((key _).symm.trans (hz1.trans (key _))) ?_
    simp only [passageModel] at hz2
    split_ifs at hz2 with hz
    · rw [key] at hz2
      have e1 : (N₂.apply R).helper.isSome = R.helper.isSome := by simp [IncidenceNames.apply]
      exact e1 ▸ hz2
    · exact absurd hz2 (not_buffered_failed he)
  · have hh' : e.hasHelper = false := by simpa using hh
    filter_upwards [hN₁ c buffers s e a level hb hs he hh' hl] with n hn
    intro r P y hy R hR budget hp
    obtain ⟨C, c1, c2, c3, c4⟩ := hn y hy hR budget hp
    have key : ∀ w, (pick N₁ N₂).apply (passageRecord e (levelTime c (s n) (level n))
        (levelPerimeter c (s n) (level n)) w) = N₁.apply (passageRecord e _ _ w) := fun w => by
      rw [pick_apply N₁ N₂ (tags _ _ _), ite_eq_right hh]
    refine ⟨C, (key _).symm ▸ c1, c2, c3, ?_⟩
    rintro z ⟨-, hz1, hz2⟩
    refine c4 z ((key _).symm.trans (hz1.trans (key _))) ?_
    simp only [passageModel] at hz2
    split_ifs at hz2 with hz
    · rw [key] at hz2
      have e1 : (N₁.apply R).helper.isSome = R.helper.isSome := by simp [IncidenceNames.apply]
      exact e1 ▸ hz2
    · exact absurd hz2 (not_buffered_failed he)

/-! ### Old and new texts -/

theorem SamePlace.of_old {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample}
    {J : JoinedDisk y.main.1 y.main.2} {d : ℕ} {z : BalancedCompletion red d} {φ : JSphere J → JSphere z.joined}
    {N F : Set (JSphere z.joined)} {S : Set (JSphere J)} {S' : Set (JSphere z.joined)}
    (h : P579.SamePlace red e r P y J z φ N F S S') : H19.SamePlace red e r P y J z φ N F S S' := by
  have m := fun T => starHull_iterate_mono (Coloured.interiorAt red J) T (k := 1) (m := 2) (by norm_num)
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h.1.trans (m _), h.2⟩)
  · exact .inr (.inr ⟨h.1.trans (m _), h.2⟩)

/-- One star gives two stars; without an initial wall, since the old text does not speak of half slots. -/
theorem Carried.of_old {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample}
    {J : JoinedDisk y.main.1 y.main.2} {d : ℕ} {a : Fin d} {z : BalancedCompletion red d}
    {φ : JSphere J → JSphere z.joined} {σ : ST1.Dart (ST4.size J.index) → ST1.Dart (ST4.size z.joined.index)}
    {N F : Set (JSphere z.joined)} (he : e.kind ≠ .initialWall)
    (h : P579.Carried red e r P y J a z φ σ N F) : H19.Carried red e r P y J a z φ σ N F := by
  have m := fun T => starHull_iterate_mono (Coloured.interiorAt red J) T (k := 1) (m := 2) (by norm_num)
  exact { h with
    near := fun x hx hn => m _ (h.near x hx hn)
    far := fun x hx hn => m _ (h.far x hx hn)
    before := fun i hi => (h.before i hi).imp fun _ q => ⟨q.1, .of_old q.2⟩
    after := fun i hi => (h.after i hi).imp fun _ q => ⟨q.1, .of_old q.2⟩
    wall := fun hk => (he hk).elim }

theorem CarriedFor.of_old (h : P579.CarriedFor true) : H19.CarriedFor true := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun c buffers s e a level h1 h2 h3 h4 h5 => ?_⟩
  filter_upwards [hN c buffers s e a level h1 h2 h3 h4 h5] with n hn
  intro r P y hy R hR J hJ hd
  obtain ⟨ht, x, hx, hl, hz⟩ := hn y hy hR J hJ hd
  refine ⟨ht, x, hx, hl, fun z hz1 hz2 => ?_⟩
  obtain ⟨φ, σ, N', F, hφ⟩ := hz z hz1 hz2
  refine ⟨φ, σ, N', F, .of_old (fun hk => ?_) hφ⟩
  simp [PassageCase.hasHelper, hk] at h4

/-- The new text of the gap with a helper is weaker. (`GapPlain` and `GapTransfer` changed by the half slots.) -/
theorem GapHelped.of_old (h : P579.GapHelped) : H19.GapHelped := fun hD => .of_old (h hD)

/-- The second step in its official wording, from the plan with two stars in `Carried`. -/
theorem SeparatorTransfer_actual_repaired (h3 : CriticalFK.P579.GapDrawing) (h8 : CriticalFK.H19.GapPlain)
    (h9 : CriticalFK.H19.GapHelped) (h10 : CriticalFK.H19.GapTransfer) :
    CriticalFK.I01.SeparatorTransfer_actual :=
  SeparatorTransfer_own h3 h8 h9 h10

end CriticalFK.H19
