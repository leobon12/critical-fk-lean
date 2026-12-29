import CriticalFK.S09DefsPlacements
import CriticalFK.P70Naturality

/-! P192: a conformal uniformization of a flag sphere depends only on the map up to
relabelling, and not on the open edges. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P192
open ST1

variable {n : ℕ+} {σ τ : Rotation n}

/-- A homeomorphism which carries flags to flags and keeps the orientation bits. -/
structure FlagHomeo (σ τ : Rotation n) where
  toHomeo : FlagSphere σ ≃ₜ FlagSphere τ
  flags : ST1.Flag n ≃ ST1.Flag n
  bit : ∀ t, (flags t).2 = t.2
  map : ∀ t q, toHomeo (flagInclusion σ t q) = flagInclusion τ (flags t) q

theorem FlagHomeo.cone (h : FlagHomeo σ τ) {x : FlagSphere σ} (hx : x ∈ conePoints σ) :
    h.toHomeo x ∈ conePoints τ := by
  obtain ⟨t, i, rfl⟩ := hx
  exact ⟨h.flags t, i, h.map t _⟩

/-- The flat charts of the target, read in the source. -/
def FlagHomeo.pullFlat (h : FlagHomeo σ τ) (c : FlatChart τ) : FlatChart σ where
  chart := h.toHomeo.transOpenPartialHomeomorph c.chart
  regular := fun _ hx hc => c.regular hx (h.cone hc)
  flat := by
    intro t p hp hpos
    have hp' : flagInclusion τ (h.flags t) p ∈ c.chart.source := by
      rw [← h.map]; exact hp
    obtain ⟨a, b, ha, U, hU, hpU, hq⟩ := c.flat (h.flags t) p hp' hpos
    refine ⟨a, b, ha, U, hU, hpU, fun q hqU => ?_⟩
    obtain ⟨h1, h2⟩ := hq q hqU
    refine ⟨?_, ?_⟩
    · change h.toHomeo (flagInclusion σ t q) ∈ c.chart.source
      rw [h.map]; exact h1
    · change c.chart (h.toHomeo (flagInclusion σ t q)) = _
      rw [h.map, h2, orientedCoordinate, orientedCoordinate, h.bit]

/-- The conformal charts of the source, read in the target. -/
def FlagHomeo.pushConformal (h : FlagHomeo σ τ) (c : ConformalChart σ) : ConformalChart τ where
  chart := h.toHomeo.symm.transOpenPartialHomeomorph c.chart
  compatible := fun d => c.compatible (h.pullFlat d)

theorem FlagHomeo.uniformization (h : FlagHomeo σ τ) {f : FlagSphere τ ≃ₜ Sphere}
    (hf : IsConformalUniformization τ f) :
    IsConformalUniformization σ (h.toHomeo.trans f) :=
  ⟨⟨_, rfl⟩, fun c => hf.2 (h.pushConformal c)⟩

/-- Relabellings give such homeomorphisms. -/
theorem flagHomeo_of_perm (p : Equiv.Perm (Dart n))
    (he : ∀ d, p (edgeFlip n d) = edgeFlip n (p d)) (hv : ∀ d, p (σ d) = τ (p d)) :
    Nonempty (FlagHomeo σ τ) := by
  let P : ST1.Flag n ≃ ST1.Flag n := Equiv.prodCongr p (Equiv.refl Bool)
  have hac (i : Fin 3) (t : ST1.Flag n) : P (across σ i t) = across τ i (P t) := by
    rcases t with ⟨d, b⟩
    have hs : p (σ.symm d) = τ.symm (p d) := by
      apply τ.injective; rw [← hv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    fin_cases i
    · simp [P, P70.across_zero, he]
    · cases b <;> simp [P, P70.across_one, hv, hs]
    · simp [P, P70.across_two]
  have hac' (i : Fin 3) (t : ST1.Flag n) : P.symm (across τ i t) = across σ i (P.symm t) := by
    apply P.injective; rw [hac, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have key {σ τ : Rotation n} (P : ST1.Flag n ≃ ST1.Flag n)
      (hac : ∀ i t, P (across σ i t) = across τ i (P t)) (x y : ST1.Flag n × Triangle)
      (h : Relation.EqvGen (FlagGluing σ) x y) :
      Relation.EqvGen (FlagGluing τ) (P x.1, x.2) (P y.1, y.2) := by
    induction h with
    | rel x y h =>
      obtain ⟨i, hi, rfl⟩ := h
      exact .rel _ _ ⟨i, hi, by simp only [hac]⟩
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  let F : FlagSphere σ → FlagSphere τ :=
    Quotient.map (fun x => (P x.1, x.2)) (fun x y h => key P hac x y h)
  let G : FlagSphere τ → FlagSphere σ :=
    Quotient.map (fun x => (P.symm x.1, x.2)) (fun x y h => key P.symm hac' x y h)
  have cont (R : ST1.Flag n ≃ ST1.Flag n) :
      Continuous (fun x : ST1.Flag n × Triangle => (R x.1, x.2)) :=
    ((continuous_of_discreteTopology (f := R)).comp continuous_fst).prodMk continuous_snd
  have hF : Continuous F := (cont P).quotient_map' (fun x y h => key P hac x y h)
  have hG : Continuous G := (cont P.symm).quotient_map' (fun x y h => key P.symm hac' x y h)
  have hGF : Function.LeftInverse G F := by
    intro x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (by simp)
  have hFG : Function.RightInverse G F := by
    intro x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (by simp)
  exact ⟨⟨⟨⟨F, G, hGF, hFG⟩, hF, hG⟩, P, fun _ => rfl, fun _ _ => rfl⟩⟩

/-- The flag sphere has a conformal uniformization. -/
def Placeable (σ : Rotation n) : Prop :=
  ∃ f : FlagSphere σ ≃ₜ Sphere, IsConformalUniformization σ f

theorem Placeable.of_isom {x y : Decorated n} (h : Isom x y) (hy : Placeable y.1.val) :
    Placeable x.1.val := by
  obtain ⟨p, -, he, hv, -⟩ := h
  obtain ⟨g⟩ := flagHomeo_of_perm p he hv
  obtain ⟨f, hf⟩ := hy
  exact ⟨_, g.uniformization hf⟩

theorem placeable_iff (x : S09.FiniteSample) :
    Placeable (representative x.2.1).1.val ↔ ∃ H, S09.PositivePlacement x H :=
  ⟨fun ⟨f, hf⟩ => ⟨f, f, hf, .refl _⟩, fun ⟨_, f, hf, _⟩ => ⟨f, hf⟩⟩

#print axioms Placeable.of_isom
end CriticalFK.P192
