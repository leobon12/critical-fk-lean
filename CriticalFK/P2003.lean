import CriticalFK.P1948Plan
import CriticalFK.P2003Walk
import CriticalFK.P2003Outside

/-! P2003: `P1948.Gap5`. In one finite map the costs of the disk are at most the true ones: what the test accepts runs in the open disk, its true
drawing fits the code, and separation in the map is separation in the disk, since the outside of the disk is joined (`caller_outer`). -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P2003
open I01 P1948

section Finite
variable {k : ℕ} (x : FiniteSample k)

/-- The drawing is a homeomorphism. -/
theorem draws_homeo (f : ST1.Sphere ≃ₜ ST1.Sphere) :
    ∃ E : ST1.FlagSphere (ST1.representative x.1.1).1.val ≃ₜ ST1.Sphere, ∀ p, draws x f p = E p := by
  obtain ⟨e, he⟩ := P502.uniformization_homeomorph (ST1.representative x.1.1).1 x.1.2
  exact ⟨e.trans f, fun p => by simp [draws, he]⟩

variable {x} {c : FanCaller (ST1.representative x.1.1)} {C : Code} {ψ : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.Sphere}

theorem rim_outer (D : EmbeddedDisk (ST1.representative x.1.1)) : P1948.rim x D ⊆ outer D := by
  rintro _ ⟨t, -, i, hi, p, hp, rfl⟩
  exact mem_iUnion₂.2 ⟨_, hi, p, P84.inclusion_side (ST1.representative x.1.1) t i p hp⟩

theorem inner_or_outer (D : EmbeddedDisk (ST1.representative x.1.1)) (p) : p ∈ inner x D ∨ p ∈ outer D := by
  obtain ⟨⟨t, q⟩, rfl⟩ := Quotient.exists_rep p
  by_cases ht : t ∈ D.flags
  · exact .inl (mem_iUnion₂.2 ⟨t, ht, q, rfl⟩)
  · exact .inr (mem_iUnion₂.2 ⟨t, ht, q, rfl⟩)

/-- A true drawing fits the code. -/
theorem fits_true (hC : Placed x c C ψ) (p) : Fits x c C p (ψ p) := fun w hw hp => hC w hw ⟨p, hp, rfl⟩

/-- The path of an accepted curve does not leave the open disk. -/
theorem off_outer {q r : ℕ} (hW : Within x c ψ (tests q r).confinement) {p : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val}
    (hA : (tests q r).Accepts fun s => ψ (p s)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t)
    (ht : p s ∈ range (ST1.flagInclusion (ST1.representative x.1.1).1.val t)) : t ∈ c.disk.flags := by
  obtain ⟨-, -, -, h, -⟩ := hA
  exact hW t ⟨ψ (p s), mem_image_of_mem _ ht, h ⟨s, hs, rfl⟩⟩

theorem shows_true {q r : ℕ} (hC : Placed x c C ψ) (hW : Within x c ψ (tests q r).confinement)
    {p : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val} (hA : (tests q r).Accepts fun s => ψ (p s)) : Shows x c C q r p := by
  refine ⟨fun s hs => ?_, fun s => ψ (p s), fun s _ => fits_true hC _, hA⟩
  have h1 : p s ∉ outer c.disk := fun h => by
    obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 h
    exact ht (off_outer hW hA hs t h)
  exact ⟨(inner_or_outer c.disk _).resolve_right h1, fun h => h1 (rim_outer _ h)⟩

/-- **Separation in the map is separation in the disk.** -/
theorem separates_true (E : ST1.FlagSphere (ST1.representative x.1.1).1.val ≃ₜ ST1.Sphere) (hψ : ∀ p, ψ p = E p)
    (hO : ∀ {y z}, y ∈ outer c.disk → z ∈ outer c.disk → JoinedIn (outer c.disk) y z) (hC : Placed x c C ψ)
    {p : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val} (hp : ∀ s ∈ Icc (0:ℝ) 1, p s ∉ outer c.disk) {m : ℕ} {A B : Set ST1.Sphere}
    (hA : 2*m ∉ C.2 → Within x c ψ A) (hB : 2*m+1 ∉ C.2 → Within x c ψ B) (h : S12.Encloses (fun s => ψ (p s)) A B) :
    Separates x c C p m A B := by
  obtain ⟨h0, a, ha, b, hb, h⟩ := h
  set P := p '' Icc (0:ℝ) 1 with hP
  have hoP : outer c.disk ⊆ Pᶜ := by
    rintro y hy ⟨s, hs, rfl⟩; exact hp s hs hy
  have hiP : inner x c.disk \ P ⊆ Pᶜ := fun y hy => hy.2
  obtain ⟨a, rfl⟩ := E.surjective a
  obtain ⟨b, rfl⟩ := E.surjective b
  have hno : ¬ JoinedIn Pᶜ a b := by
    intro hj
    obtain ⟨s, t, ht, he⟩ := h ⟨fun s => E (hj.somePath s), E.continuous.comp hj.somePath.continuous⟩
      (by simp) (by simp)
    refine hj.somePath_mem s ⟨t, ht, E.injective ?_⟩
    rw [← hψ]; exact he
  have hend : ∀ {G : Set ST1.Sphere} {y}, E y ∈ G → y ∈ inner x c.disk → EndAt x c C G y := fun {G y} hy hi =>
    ⟨hi, E y, hy, hψ y ▸ fits_true hC y⟩
  have hin : ∀ {G : Set ST1.Sphere} {y}, E y ∈ G → Within x c ψ G → y ∉ outer c.disk := fun {G y} hy hG ho => by
    obtain ⟨t, ht, ho⟩ := mem_iUnion₂.1 ho
    exact ht (hG t ⟨E y, ⟨y, ho, hψ y⟩, hy⟩)
  have hrim : ∀ {y}, ToRim x c.disk P y → ∃ z ∈ outer c.disk, JoinedIn Pᶜ y z := fun {y} ⟨z, hz, hj⟩ =>
    ⟨z, rim_outer _ hz, hj.mono hiP⟩
  refine ⟨E.injective (by rw [← hψ, ← hψ]; exact h0), ?_⟩
  by_cases hao : a ∈ outer c.disk
  · by_cases hbo : b ∈ outer c.disk
    · exact absurd ((hO hao hbo).mono hoP) hno
    · refine .inr (.inr ⟨b, hend hb ((inner_or_outer _ _).resolve_right hbo), ?_, fun hr => ?_⟩)
      · by_contra hm; exact hin ha (hA hm) hao
      · obtain ⟨z, hz, hj⟩ := hrim hr
        exact hno (((hO hao hz).mono hoP).trans hj.symm)
  · have hai := (inner_or_outer _ _).resolve_right hao
    by_cases hbo : b ∈ outer c.disk
    · refine .inr (.inl ⟨a, hend ha hai, ?_, fun hr => ?_⟩)
      · by_contra hm; exact hin hb (hB hm) hbo
      · obtain ⟨z, hz, hj⟩ := hrim hr
        exact hno (hj.trans ((hO hz hbo).mono hoP))
    · refine .inl ⟨a, b, hend ha hai, hend hb ((inner_or_outer _ _).resolve_right hbo), fun hj => hno (hj.mono hiP), ?_⟩
      rintro ⟨hr, hr'⟩
      obtain ⟨z, hz, hj⟩ := hrim hr
      obtain ⟨z', hz', hj'⟩ := hrim hr'
      exact hno ((hj.trans ((hO hz hz').mono hoP)).trans hj'.symm)
end Finite

/-- Extremal length falls when the family grows. -/
theorem length_anti {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (A : Measure X) {Γ Δ : Set (S15.Curve X)} (h : Γ ⊆ Δ) :
    S15.extremalLength A Δ ≤ S15.extremalLength A Γ :=
  iSup₂_mono fun _ _ => ENNReal.div_le_div_right (pow_le_pow_left₀ zero_le (biInf_mono h) 2) _

/-- **Gap 5 of P1948.** -/
theorem Gap5_of : CriticalFK.P1948.Gap5 := by
  intro X a d f C q r T e hd hC hW hL
  obtain ⟨E, hE⟩ := draws_homeo X.2.1 f
  cases e with
  | true =>
    simp only [cost, truth, ite_true]
    refine length_anti _ fun γ hγ => ?_
    obtain ⟨e, he⟩ := P502.uniformization_homeomorph (ST1.representative X.2.1.1.1).1 X.2.1.1.2
    refine ⟨fun s => e.symm (S12.curveRead γ s), shows_true hC hW ?_, fun s _ => by rw [he, e.apply_symm_apply]⟩
    have h1 : (fun s => draws X.2.1 f (e.symm (S12.curveRead γ s))) =
        S12.curveRead ((⟨f, f.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp γ) := by
      funext s
      simp only [draws, he, e.apply_symm_apply, S12.curveRead]
      split_ifs <;> rfl
    rw [h1]; exact hγ
  | false =>
    simp only [cost, truth, Bool.false_eq_true, ite_false]
    refine le_iInf fun ⟨w, hw, hr, hl⟩ => ?_
    have h1 : (fun t => f (walkPoint X.2.1 w t)) = fun s => draws X.2.1 f ((toFlags X.1 w).path X.2.1 true s) := by
      funext s; rw [path_lift, P502.walkPoint_eq]; rfl
    change (tests q r).Accepts (fun t => f (walkPoint X.2.1 w t)) at hr
    change ∀ G ∈ (tests q r).loops, S12.Encloses (fun t => f (walkPoint X.2.1 w t)) G.1 G.2 at hl
    rw [h1] at hr hl
    have hoff := fun s hs t => off_outer hW hr (s := s) hs t
    have hne : d.disk.flags.Nonempty := by
      obtain ⟨t, p, h⟩ : ∃ t, (toFlags X.1 w).path X.2.1 true 0 ∈ range (ST1.flagInclusion (ST1.representative X.2.1.1.1).1.val t) := by
        obtain ⟨⟨t, p⟩, h⟩ := Quotient.exists_rep ((toFlags X.1 w).path X.2.1 true 0)
        exact ⟨t, p, h⟩
      exact ⟨t, hoff 0 ⟨le_rfl, zero_le_one⟩ t ⟨p, h⟩⟩
    refine (iInf₂_le (toFlags X.1 w) ⟨flags_good X.2.1 hw fun s hs t ht => hoff s hs t (by rwa [path_lift]), shows_true hC hW hr,
      fun m A hA => ?_⟩).trans (le_of_eq ?_)
    · simp only [toFlags, List.length_map]; rfl
    · obtain ⟨h2, h3⟩ := hL m A hA
      refine separates_true E hE (fun hy hz => caller_outer X a hd hne hy hz) hC (fun s hs ho => ?_) h2 h3 (hl A (List.mem_of_getElem? hA))
      obtain ⟨t, ht, ho⟩ := mem_iUnion₂.1 ho
      exact ht (hoff s hs t ho)

end CriticalFK.P2003
#print axioms CriticalFK.P2003.Gap5_of
