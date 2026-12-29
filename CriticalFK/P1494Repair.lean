import CriticalFK.H19Stars

/-! P1494, repair of the window clause `wall` of `H19.Carried`. Whole slots do not see
the direction of a loop on the rim: a completion could reflect the block behind such a loop, and no certificate
fits both copies when the path ends in the middle of the loop. So the two HALVES of the slots are compared.
Only initial walls are concerned; `H19.GapHelped` stays as it is. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1494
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

/-- `H19.Carried`; for an initial wall the rims agree on a window of HALF slots, in the same order. -/
structure Carried : Prop where
  old : H19.Carried red e r P y J a z φ σ N F
  half : e.kind = .initialWall → ∃ lo lo' len : ℕ, 1 ≤ lo ∧ 1 ≤ lo' ∧
    lo + len < (Coloured.interiorAt red J).filling.1 ∧ lo' + len < (Coloured.interiorAt red z.joined).filling.1 ∧
    (∀ i < (Coloured.interiorAt red J).filling.1, (i ≤ lo ∨ lo + len ≤ i) →
      (Coloured.interiorAt red J).slotTrace i ⊆ farY red e r P y J) ∧
    (∀ i < (Coloured.interiorAt red z.joined).filling.1, (i ≤ lo' ∨ lo' + len ≤ i) →
      (Coloured.interiorAt red z.joined).slotTrace i ⊆ F) ∧
    ∀ k ≤ len, ∀ b : Bool, H19.SamePlace red e r P y J z φ N F (slotHalf (Coloured.interiorAt red J) (lo+k) b)
      (slotHalf (Coloured.interiorAt red z.joined) (lo'+k) b)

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
            ∃ φ σ N F, P1494.Carried buffers.red e r P y J a z φ σ N F

/-- `H19.GapPlain` with the window of half slots. -/
def GapPlain : Prop := Drawing → P1494.CarriedFor false

/-- `H19.GapTransfer` with the window of half slots in `Carried`. -/
def GapTransfer : Prop := ∀ (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample)
  (J : JoinedDisk y.main.1 y.main.2) (budget : ℝ), Coloured.joinedAt red y.main.2 = some J →
  P579.ProtectedSeparator red e r P y 3 budget →
    Disjoint ((starHull (Coloured.interiorAt red J))^[3] (nearY red e r P y J)) (farY red e r P y J) ∧
    (TipEnds red e r P y J → ∀ (R : PassageRecord) (x : ST1.Dart (ST4.size J.index) → ℕ),
      InjOn x (quietDartsY red e r P y J) → (∀ q ∈ quietDartsY red e r P y J, Listed R (x q)) →
      ∃ C : S20.SeparatorCertificate, S20.EncodedBy R C ∧ C.Odd ∧ C.cost ≤ budget ∧
        C.edges.length = C.pathOrder.length - 1 ∧
        ∀ (d : ℕ) (a : Fin d) (z : BalancedCompletion red d) φ σ N F,
          P1494.Carried red e r P y J a z φ σ N F → ∃ j, P579.CertificateMatches a C z e r j)

/-- One case of `hasHelper`: the conclusion of the transfer for its own names. -/
theorem transfer_case (hT : P1494.GapTransfer) {helper : Bool} (hc : P1494.CarriedFor helper) :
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

theorem SeparatorTransfer_own (hD : GapDrawing) (h1 : P1494.GapPlain) (h2 : Drawing → P1494.CarriedFor true)
    (hT : P1494.GapTransfer) : P579.SeparatorTransfer_actual := by
  obtain ⟨N₁, hN₁⟩ := P1494.transfer_case hT (h1 hD)
  obtain ⟨N₂, hN₂⟩ := P1494.transfer_case hT (h2 hD)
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

theorem CarriedFor.to_old {b : Bool} (h : P1494.CarriedFor b) : H19.CarriedFor b := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun c buffers s e a level h1 h2 h3 h4 h5 => ?_⟩
  filter_upwards [hN c buffers s e a level h1 h2 h3 h4 h5] with n hn
  intro r P y hy R hR J hJ hd
  obtain ⟨ht, x, hx, hl, hz⟩ := hn y hy hR J hJ hd
  refine ⟨ht, x, hx, hl, fun z hz1 hz2 => ?_⟩
  obtain ⟨φ, σ, N', F, hφ⟩ := hz z hz1 hz2
  exact ⟨φ, σ, N', F, hφ.old⟩

/-- With a helper there is no initial wall, and nothing changes. -/
theorem helped_of_old (h : H19.CarriedFor true) : P1494.CarriedFor true := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun c buffers s e a level h1 h2 h3 h4 h5 => ?_⟩
  filter_upwards [hN c buffers s e a level h1 h2 h3 h4 h5] with n hn
  intro r P y hy R hR J hJ hd
  obtain ⟨ht, x, hx, hl, hz⟩ := hn y hy hR J hJ hd
  refine ⟨ht, x, hx, hl, fun z hz1 hz2 => ?_⟩
  obtain ⟨φ, σ, N', F, hφ⟩ := hz z hz1 hz2
  refine ⟨φ, σ, N', F, hφ, fun hk => ?_⟩
  simp [PassageCase.hasHelper, hk] at h4

theorem GapPlain.to_old (h : P1494.GapPlain) : H19.GapPlain := fun hD => (h hD).to_old
theorem GapTransfer.of_old (h : H19.GapTransfer) : P1494.GapTransfer := by
  intro red e r P y J budget hJ hp
  obtain ⟨h1, h2⟩ := h red e r P y J budget hJ hp
  refine ⟨h1, fun ht R x hx hl => ?_⟩
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := h2 ht R x hx hl
  exact ⟨C, c1, c2, c3, c4, fun d a z φ σ N F hc => c5 d a z φ σ N F hc.old⟩

/-- **The second step in its official wording**, from the plan with half slots. -/
theorem SeparatorTransfer_actual_repaired (h3 : CriticalFK.P579.GapDrawing) (h8 : CriticalFK.P1494.GapPlain)
    (h9 : CriticalFK.H19.GapHelped) (h10 : CriticalFK.P1494.GapTransfer) :
    CriticalFK.I01.SeparatorTransfer_actual :=
  SeparatorTransfer_own h3 h8 (fun hD => helped_of_old (h9 hD)) h10

end CriticalFK.P1494
