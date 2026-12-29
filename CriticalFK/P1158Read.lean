import CriticalFK.P1158Tree

/-! P1158: tree, perimeters and number of triangles outside of the hole do not change. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1158
open I01 P594 S03 P656

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {l : S12.Address}

theorem HoleDisk.perimeter (h : HoleDisk l x D) : diskPerimeter l x = D.filling.1 := by
  obtain ⟨d, hd, he⟩ := h
  have : d.disk.filling = D.filling := congrArg (fun q : Core x => q.1.1) he
  simp [diskPerimeter, hd, this]

theorem HoleDisk.size (h : HoleDisk l x D) : diskSize l x = diskVolume D.filling.2 := by
  obtain ⟨d, hd, he⟩ := h
  have : d.disk.filling = D.filling := congrArg (fun q : Core x => q.1.1) he
  simp only [diskSize, hd, Option.map_some, Option.getD_some]
  rw [this]

theorem HoleDisk.range (h : HoleDisk l x D) {d} (hd : finiteCaller x l = some d) :
    range d.disk.dart = range D.dart := by
  obtain ⟨d', hd', he⟩ := h
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  exact congrArg (fun q : Core x => Set.range q.1.2) he

/-- The triangles outside are the same. -/
theorem Outside.size (h : Outside x x' D D' ρ) :
    2 * (2 * (x'.1 + 1)) + 2 * diskVolume D.filling.2 = 2 * (2 * (x.1 + 1)) + 2 * diskVolume D'.filling.2 := by
  have one : ∀ {y y' : PalmSample} {E : ED y} {E' : ED y'} {σ : Sd y → Sd y' → Prop},
      Outside y y' E E' σ → Nat.card {t : ST1.Flag (ST4.size y.1) // Sum.inl t ∉ Set.range E.dart} ≤
        Nat.card {t : ST1.Flag (ST4.size y'.1) // Sum.inl t ∉ Set.range E'.dart} := by
    intro y y' E E' σ h
    have key : ∀ t : {t : ST1.Flag (ST4.size y.1) // Sum.inl t ∉ Set.range E.dart},
        ∃ t' : {t : ST1.Flag (ST4.size y'.1) // Sum.inl t ∉ Set.range E'.dart},
          σ (.inl t.1) (.inl t'.1) := by
      rintro ⟨t, ht⟩
      obtain ⟨a', ha⟩ := (h.left (.inl t)).2 fun ⟨b, hb, _⟩ => ht ⟨b, hb⟩
      obtain ⟨t', rfl⟩ := (h.link _ _ ha).1 ⟨t, rfl⟩
      exact ⟨⟨t', fun hm => ht ((h.mem ha).2 hm)⟩, ha⟩
    choose f hf using key
    refine Nat.card_le_card_of_injective f fun a b hab => ?_
    have h1 := hf a
    rw [hab] at h1
    exact Subtype.ext (Sum.inl_injective ((h.one _ _ _ _ h1 (hf b)).2 rfl))
  have total : ∀ {y : PalmSample} {E : ED y}, P659.Located E → Function.Injective E.dart →
      Nat.card {t : ST1.Flag (ST4.size y.1) // Sum.inl t ∉ Set.range E.dart} + 2 * diskVolume E.filling.2 =
        2 * (2 * (y.1 + 1)) := by
    intro y E hE hi
    rw [← crosses_card (D := E) hE.cross hi, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    have h3 : Fintype.card (ST1.Flag (ST4.size y.1)) = 4 * (y.1 + 1) := by
      rw [← Nat.card_eq_fintype_card]
      simp [ST1.Flag, ST1.Dart, ST4.size]; ring
    have h4 := Fintype.card_subtype_le fun t : ST1.Flag (ST4.size y.1) => Sum.inl t ∈ Set.range E.dart
    omega
  have h1 := le_antisymm (one h) (one h.symm)
  have h2 := total h.located h.inj
  have h3 := total h.located' h.inj'
  omega

theorem tree_read (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hf : FanLift l x x' D D' ρ)
    (hd : HoleDisk l x D) (P : ℝ) :
    outTree P l x' = outTree P l x ∧ (∀ a, ¬ l <+: a → diskPerimeter a x' = diskPerimeter a x) ∧
      diskPerimeter l x' = diskPerimeter l x ∧
      sphereSize x' - diskSize l x' = sphereSize x - diskSize l x := by
  obtain ⟨φ, hφ⟩ := h.names
  refine ⟨funext fun a => ?_, fun a ha => ?_, ?_, ?_⟩
  · unfold outTree
    by_cases ha : l <+: a
    · simp only [ha, ite_true]
    simp only [ha, ite_false]
    have hr := (hf.callers a fun h => absurd h ha).1
    cases hc : finiteCaller x a with
    | none =>
      cases hc' : finiteCaller x' a with
      | none => simp [finitePrimary, hc, hc', setArea]
      | some c' => rw [hc, hc'] at hr; cases hr
    | some c =>
      cases hc' : finiteCaller x' a with
      | none => rw [hc, hc'] at hr; cases hr
      | some c' =>
        rw [hc, hc'] at hr
        have hr : CallerLift D D' ρ c c' := by cases hr; assumption
        have hn := hr.node ht hφ (finiteCaller_valid hc) (finiteCaller_valid hc') (hf.traces a ha c c' hc hc')
          (Encodable.encode a) P (pairAreaUnit P)
        have e1 : finitePrimary x P (pairAreaUnit P) a = .inr (callerNode x.2.1 c (Encodable.encode a) P (pairAreaUnit P)) := by
          simp [finitePrimary, hc]
        have e2 : finitePrimary x' P (pairAreaUnit P) a = .inr (callerNode x'.2.1 c' (Encodable.encode a) P (pairAreaUnit P)) := by
          simp [finitePrimary, hc']
        obtain ⟨d, hdl, hdc⟩ := id hd
        have hrg := hd.range hdl
        have hne : (Set.range D.dart).Nonempty := by
          obtain ⟨b, -⟩ := P490.bd_exists D.filling.2 h.pos 0
          exact ⟨_, b, rfl⟩
        rw [e1, e2]
        by_cases hA : Above a l
        · simp only [hA, ite_true]
          have hs : (diskSize a x' : ℝ) - diskSize l x' = diskSize a x - diskSize l x := by
            have hv : diskVolume c'.disk.filling.2 + diskVolume D.filling.2 =
                diskVolume c.disk.filling.2 + diskVolume D'.filling.2 := by
              rcases hr.disk.cases with ⟨h1, -, -⟩ | ⟨-, -, h1⟩
              · exfalso
                obtain ⟨c0, hc0, hsub⟩ := above_subset hA hdl
                obtain rfl : c = c0 := Option.some.inj (hc.symm.trans hc0)
                obtain ⟨b, hb⟩ := hne
                exact disjoint_left.1 h1 (hsub (hrg ▸ hb)) hb
              · exact h1
            have e3 : diskSize a x = diskVolume c.disk.filling.2 := by simp [diskSize, hc]
            have e4 : diskSize a x' = diskVolume c'.disk.filling.2 := by simp [diskSize, hc']
            rw [hd.size, hf.hole.size, e3, e4]
            have : (diskVolume c'.disk.filling.2 : ℝ) + diskVolume D.filling.2 =
                diskVolume c.disk.filling.2 + diskVolume D'.filling.2 := by exact_mod_cast hv
            linarith
          rw [hs]
          exact hn _
        · simp only [hA, ite_false]
          have hv : diskVolume c'.disk.filling.2 = diskVolume c.disk.filling.2 := by
            rcases hr.disk.cases with ⟨-, -, h1, -⟩ | ⟨h1, -, -⟩
            · rw [h1]
            · exfalso
              obtain ⟨b, hb⟩ := hne
              exact disjoint_left.1 (callers_apart hc hdl ha hA) (h1 hb) (hrg ▸ hb)
          have hn1 := hn (ENNReal.ofReal (pairAreaUnit P * (diskVolume c.disk.filling.2 : ℝ)))
          calc _ = setArea (ENNReal.ofReal (pairAreaUnit P * (diskVolume c.disk.filling.2 : ℝ)))
                (.inr (callerNode x'.2.1 c' (Encodable.encode a) P (pairAreaUnit P))) := by rw [← hv]; rfl
            _ = _ := hn1
            _ = _ := rfl
  · have hr := (hf.callers a fun h => absurd h ha).1
    unfold diskPerimeter
    cases hc : finiteCaller x a <;> cases hc' : finiteCaller x' a <;> rw [hc, hc'] at hr
    · rfl
    · cases hr
    · cases hr
    · cases hr with
      | some hr => simpa using hr.disk.per
  · rw [hd.perimeter, hf.hole.perimeter, h.per]
  · rw [hd.size, hf.hole.size]
    have := h.size
    unfold sphereSize
    omega

end CriticalFK.P1158
