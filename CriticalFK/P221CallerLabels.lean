import CriticalFK.P221StageLabels

/-! Applying the component-label argument to S11's exact rational readers.
The common-internal mean difference remains an explicit premise; it is not
replaced by finiteness of the scalar alphabet. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem finite_caller_labels_with_internal {T : Type*}
    (C : T → UnroutedCaller) (V B : Window) (hVB : points V ⊆ points B)
    (A : Fin 2 → Set ℂ)
    (hA : ∀ t k, (points (C t).node.domain \ stageTrace (C t) k) ∩ points B = A k)
    (hl : ∀ t i, CellIndex (C t).node.domain
      (halfLayer (C t).node.domain (C t).node.mean (C t).node.field) i →
      (halfLayer (C t).node.domain (C t).node.mean (C t).node.field).label i =
        ((C t).node.mean - 1) * heightGap ∨
      (halfLayer (C t).node.domain (C t).node.mean (C t).node.field).label i =
        ((C t).node.mean + 1) * heightGap)
    (values : Set ℝ) (hvalues : values.Finite)
    (hval : ∀ t k x, x ∈ A k ∩ points V → stageMean (C t) k x ∈ values)
    (hpass : ∀ k, (connectedComponentIn (A k) ''
      {x ∈ A k ∩ points V | ¬ closure (connectedComponentIn (A k) x) ⊆ points B}).Finite)
    (hdiff : ∀ s t k x y, x ∈ A k ∩ points V → y ∈ A k ∩ points V →
      closure (connectedComponentIn (A k) x) ⊆ points B →
      closure (connectedComponentIn (A k) y) ⊆ points B →
      stageMean (C s) k x - stageMean (C s) k y =
        stageMean (C t) k x - stageMean (C t) k y) :
    (range (fun t k => (localLayer (C t) V k).label)).Finite := by
  have hsub (t : T) (k : Fin 2) : A k ⊆ points (C t).node.domain \ stageTrace (C t) k := by
    rw [← hA t k]
    exact inter_subset_left
  have hk (k : Fin 2) : (range (fun t => (localLayer (C t) V k).label)).Finite := by
    have hf := finite_component_labels (A k) (points V) (points B)
      (fun t => stageMean (C t) k) values hvalues (fun t x => hval t k x)
      (fun t x y hx hy he => stageMean_constant_on_component (C t) (hl t) k
        (hsub t k hx.1) (connectedComponentIn_mono x (hsub t k)
          (he.symm ▸ mem_connectedComponentIn hy.1)))
      (hpass k) (fun s t x y => hdiff s t k x y)
    apply (hf.image (fun f : ℂ → ℝ => fun i => f (rationalPoint i))).subset
    rintro _ ⟨t, rfl⟩
    refine ⟨_, ⟨t, rfl⟩, funext fun i => ?_⟩
    have he : rationalPoint i ∈ A k ∩ points V ↔
        rationalPoint i ∈ (points V ∩ points (C t).node.domain) \ stageTrace (C t) k := by
      rw [← hA t k]
      exact ⟨fun h => ⟨⟨h.2, h.1.1.1⟩, h.1.1.2⟩,
        fun h => ⟨⟨⟨h.1.2, h.2⟩, hVB h.1.1⟩, h.1.1⟩⟩
    simp only [localLayer, he]
  apply (Set.Finite.pi' hk).subset
  rintro _ ⟨t, rfl⟩ k
  exact ⟨t, rfl⟩

theorem finite_labels_of_finite_local_complements {T : Type*}
    (C : T → UnroutedCaller) (V B : Window) (hVB : points V ⊆ points B)
    (hlocal : (range (fun t k =>
      (points (C t).node.domain \ stageTrace (C t) k) ∩ points B)).Finite)
    (hl : ∀ t i, CellIndex (C t).node.domain
      (halfLayer (C t).node.domain (C t).node.mean (C t).node.field) i →
      (halfLayer (C t).node.domain (C t).node.mean (C t).node.field).label i =
        ((C t).node.mean - 1) * heightGap ∨
      (halfLayer (C t).node.domain (C t).node.mean (C t).node.field).label i =
        ((C t).node.mean + 1) * heightGap)
    (values : Set ℝ) (hvalues : values.Finite)
    (hval : ∀ t k x, x ∈ (points (C t).node.domain \ stageTrace (C t) k) ∩ points V →
      stageMean (C t) k x ∈ values)
    (hpass : ∀ t k, let A := (points (C t).node.domain \ stageTrace (C t) k) ∩ points B
      (connectedComponentIn A ''
        {x ∈ A ∩ points V | ¬ closure (connectedComponentIn A x) ⊆ points B}).Finite)
    (hdiff : ∀ s t k,
      (points (C s).node.domain \ stageTrace (C s) k) ∩ points B =
        (points (C t).node.domain \ stageTrace (C t) k) ∩ points B →
      let A := (points (C s).node.domain \ stageTrace (C s) k) ∩ points B
      ∀ x y, x ∈ A ∩ points V → y ∈ A ∩ points V →
        closure (connectedComponentIn A x) ⊆ points B →
        closure (connectedComponentIn A y) ⊆ points B →
        stageMean (C s) k x - stageMean (C s) k y =
          stageMean (C t) k x - stageMean (C t) k y) :
    (range (fun t k => (localLayer (C t) V k).label)).Finite := by
  let localSet (t : T) (k : Fin 2) :=
    (points (C t).node.domain \ stageTrace (C t) k) ∩ points B
  have hf (A : Fin 2 → Set ℂ) (hmem : A ∈ range localSet) :
      (range (fun t : {t // localSet t = A} => fun k => (localLayer (C t.val) V k).label)).Finite := by
    obtain ⟨t₀, rfl⟩ := hmem
    apply finite_caller_labels_with_internal
      (fun t : {t // localSet t = localSet t₀} => C t.val) V B hVB (localSet t₀)
      (fun t k => congrFun t.property k) (fun t => hl t.val) values hvalues
    · intro t k x hx
      have hx' := hx
      rw [← congrFun t.property k] at hx'
      exact hval t.val k x ⟨hx'.1.1, hx'.2⟩
    · exact hpass t₀
    · intro s t k x y hx hy hxc hyc
      have hs := congrFun s.property k
      have ht := congrFun t.property k
      have hh := hdiff s.val t.val k (hs.trans ht.symm)
      change ∀ x y, _ at hh
      dsimp only [localSet] at hs
      rw [hs] at hh
      exact hh x y hx hy hxc hyc
  apply (hlocal.biUnion hf).subset
  rintro _ ⟨t, rfl⟩
  exact mem_iUnion₂.mpr ⟨localSet t, ⟨t, rfl⟩, ⟨t, rfl⟩, rfl⟩

end CriticalFK.P221
