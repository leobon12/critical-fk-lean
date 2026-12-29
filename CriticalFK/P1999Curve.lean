import CriticalFK.P1999Answers
import CriticalFK.P1999Outline
import CriticalFK.P1315Clean
import CriticalFK.P543Borel

/-! P1999: extremal lengths are kept by a relabelling, since the two uniformizations differ by a conformal map. So all answers are kept. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1999
open ST1 S03 I01 P526 P1948

theorem uniform_homeo {n : ℕ+} (M : PlanarMap n) (z : MarkTriple M.val) :
    ∃ u : FlagSphere M.val ≃ₜ ST1.Sphere, (∀ q, ST4.uniformization M z q = u q) ∧ IsConformalUniformization M.val u := by
  have hN : ST1.IsNormalized M.val z (ST4.uniformization M z) := ST4.uniformization_spec_of P266.uniformizationExists _ _
  obtain ⟨u, hu⟩ := hN.1.1
  exact ⟨u, fun q => (congrFun hu q).symm, by rw [hu]; exact hN.1⟩

section
variable {n : ℕ+} {σ : Rotation n}

theorem keeps_self : P1315.Keeps σ σ (fun t : Flag n => t) (fun t => t) := fun _ _ _ hp => hp

theorem move_self (q : FlagSphere σ) : P1315.move σ (fun t : Flag n => t) (fun t => t) q = q := by
  induction q using Quotient.inductionOn with
  | h a => exact P1315.move_apply (σ := σ) (σ' := σ) keeps_self a.1 a.2

/-- Extremal length does not depend on the uniformization. -/
theorem length_two (u u' : FlagSphere σ ≃ₜ ST1.Sphere) (hu : IsConformalUniformization σ u) (hu' : IsConformalUniformization σ u')
    (Q : (ℝ → FlagSphere σ) → Prop) :
    S15.extremalLength S15.roundArea {γ : S15.Curve ST1.Sphere | ∃ p, Q p ∧ ∀ s ∈ Icc (0:ℝ) 1, u (p s) = S12.curveRead γ s} =
      S15.extremalLength S15.roundArea {γ : S15.Curve ST1.Sphere | ∃ p, Q p ∧ ∀ s ∈ Icc (0:ℝ) 1, u' (p s) = S12.curveRead γ s} := by
  obtain ⟨c, hc⟩ := P1315.move_chart keeps_self keeps_self u hu u' hu' isOpen_univ (fun t _ => ⟨t, rfl⟩)
  have hg : ∀ a, c.g a = u' (u.symm a) := fun a => by rw [hc a (mem_univ _), move_self]
  symm
  refine c.extremalLength_eq P30.exists_density_round P30.exists_density_round ?_ ?_
  · rintro γ ⟨p, hp, h⟩
    have h1 : ∀ s, (⟨fun s => u' (u.symm (γ s)), by fun_prop⟩ : S15.Curve ST1.Sphere) s = u' (u.symm (γ s)) := fun s => rfl
    refine ⟨⟨fun s => u' (u.symm (γ s)), by fun_prop⟩, ⟨p, hp, fun s hs => ?_⟩, fun s _ _ => ⟨mem_univ _, (hg _).symm⟩⟩
    rw [P1315.curveRead_comp (f := fun a => u' (u.symm a)) h1, ← h s hs, u.symm_apply_apply]
  · rintro η ⟨p, hp, h⟩
    have h1 : ∀ s, (⟨fun s => u (u'.symm (η s)), by fun_prop⟩ : S15.Curve ST1.Sphere) s = u (u'.symm (η s)) := fun s => rfl
    refine ⟨⟨fun s => u (u'.symm (η s)), by fun_prop⟩, ⟨p, hp, fun s hs => ?_⟩, fun s _ _ => ⟨mem_univ _, ?_⟩⟩
    · rw [P1315.curveRead_comp (f := fun a => u (u'.symm a)) h1, ← h s hs, u'.symm_apply_apply]
    · rw [hg]; exact (by simp : η s = u' (u.symm (u (u'.symm (η s)))))
end

variable {k : ℕ} {x y : FiniteSample k} {π : Equiv.Perm (Dart (ST4.size k))}
  {h : Carries π (representative x.1.1) (representative y.1.1)}
  {c : FanCaller (representative x.1.1)} {d : FanCaller (representative y.1.1)}

theorem curveCost_home (S : Same x y h c d) (C : Code) (q r : ℕ) (T : ℝ) : curveCost y d C q r T = curveCost x c C q r T := by
  unfold curveCost
  rcases le_or_gt T 0 with hT | hT
  · have : ∀ Γ, S15.extremalLength (ENNReal.ofReal T • S15.roundArea) Γ = 0 := fun Γ => by
      rw [ENNReal.ofReal_of_nonpos hT, zero_smul]
      refine le_antisymm (iSup₂_le fun ρ hρ => ?_) bot_le
      exact absurd hρ.2.1 (by simp [S15.energy])
    rw [this, this]
  · have h0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT).ne'
    rw [P543.extremalLength_smul h0 ENNReal.ofReal_ne_top, P543.extremalLength_smul h0 ENNReal.ofReal_ne_top]
    congr 1
    obtain ⟨u, hu, cu⟩ := uniform_homeo (representative x.1.1).1 x.1.2
    obtain ⟨v, hv, cv⟩ := uniform_homeo (representative y.1.1).1 y.1.2
    let H : P192.FlagHomeo (representative x.1.1).1.val (representative y.1.1).1.val :=
      ⟨home h, moveFlag π, fun t => rfl, fun t q => home_apply h t q⟩
    simp only [hu, hv]
    rw [length_two u ((home h).trans v) cu (H.uniformization cv)]
    congr 1
    ext γ
    constructor
    · rintro ⟨p, hp, hγ⟩
      refine ⟨fun s => (home h).symm (p s), (shows_home S C q r _).1 (by simpa using hp), fun s hs => ?_⟩
      rw [← hγ s hs]
      change v (home h ((home h).symm (p s))) = _
      rw [(home h).apply_symm_apply]
    · rintro ⟨p, hp, hγ⟩
      exact ⟨fun s => home h (p s), (shows_home S C q r _).2 hp, hγ⟩

/-- **The same caller gives the same answers.** -/
theorem answers_of : Answers := by
  intro k x y π h c d S T
  funext n
  unfold reading
  congr 2
  funext Q
  rcases Q with ⟨w, n⟩ | C | ⟨⟨C, q, r⟩, u, l, b⟩
  · simp only [answer, S.members]
  · simp only [answer, covers_home S]
  · cases b
    · simp only [answer, walkCost_home S, S.blue]
    · simp only [answer, curveCost_home S]
end CriticalFK.P1999
