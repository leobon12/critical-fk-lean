import CriticalFK.P1858Sign
import CriticalFK.P539Read
import CriticalFK.P1861

/-! P1858: along sizes at which the uniformizations converge, the loops of the finite maps with sign s converge to those of the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1858
open I01 S09 ST3 K13 P1832 P1828 P539

/-- A matching by an injective choice on a set of loops of the limit. -/
theorem match_limit {Γ : ℕ → LoopCollection} {Δ : LoopCollection} {I : ℕ → Type} {J : Type} (e : ∀ n, Occurrence (Γ n) ≃ I n)
    (e' : Occurrence Δ ≃ J) (a : ∀ n, I n → Loop) (b : J → Loop) (h1 : ∀ n i, occurrenceLoop i = a n (e n i))
    (h2 : ∀ j, occurrenceLoop j = b (e' j)) (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ (F : Set J) (c : F → I n), Function.Injective c ∧
      (∀ k, dLoop (a n (c k)) (b k) ≤ ε) ∧ (∀ i, (∀ k, i ≠ c k) → (a n i).diameter ≤ ε) ∧ ∀ k, k ∉ F → (b k).diameter ≤ ε) :
    Tendsto Γ atTop (𝓝 Δ) := by
  rw [collection_tendsto_iff]
  intro ε hε
  filter_upwards [h ε hε] with n ⟨F, c, h3, h4, h5, h6⟩
  let m : (e n ⁻¹' range c : Set _) ≃ (e' ⁻¹' F : Set _) :=
    ((e n).subtypeEquiv fun _ => Iff.rfl).trans ((Equiv.ofInjective c h3).symm.trans (e'.subtypeEquiv fun _ => Iff.rfl).symm)
  refine ⟨⟨_, _, m⟩, fun i => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨k, hk⟩ := (Equiv.ofInjective c h3).surjective ⟨e n i.val, i.property⟩
    have h7 : c k = e n i.val := congrArg Subtype.val hk
    have h8 : e' (m i).val = k.val := by
      change e' (e'.symm ((Equiv.ofInjective c h3).symm ⟨e n i.val, i.property⟩).val) = _
      rw [Equiv.apply_symm_apply, ← hk, Equiv.symm_apply_apply]
    rw [h1, h2, h8, ← h7]
    exact h4 _
  · rw [h1]
    exact h5 _ fun k he => hi ⟨k, he.symm⟩
  · rw [h2]
    exact h6 _ hj

/-- The loops with sign b are the loops which have this sign. -/
theorem signed_occurrence (v : Input) (b : Bool) : ∃ e : Occurrence (signed v b) ≃ {q : Occurrence (loops v) // HasSign v b (occurrenceLoop q).trace},
    ∀ i, occurrenceLoop i = occurrenceLoop (e i).val := by
  have h1 : ∀ p : NonconstantLoop × ℕ, p.2 < (signed v b).multiplicity p.1 ↔ p.2 < (loops v).multiplicity p.1 ∧ HasSign v b p.1.val.trace := by
    intro p
    change p.2 < (if HasSign v b p.1.val.trace then (loops v).multiplicity p.1 else 0) ↔ _
    split_ifs with h <;> simp [h]
  exact ⟨⟨fun p => ⟨⟨p.1, ((h1 _).1 p.2).1⟩, ((h1 _).1 p.2).2⟩, fun q => ⟨q.1.1, (h1 _).2 ⟨q.1.2, q.2⟩⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {η : ∀ j, Loops (x.primary.finite j ω) → ParametrizedLoop}
  {c : ∀ j, Occ x ω → Loops (x.primary.finite j ω)}

/-- From the placement to the uniformization. -/
def turn (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : ST3.Sphere ≃ₜ ST3.Sphere := (x.primary.placement ω j).symm.trans (unif (x.primary.finite j ω))

theorem Good.signed_limit (G : Good x ω η c) (hC : Closed (surfaceInput x ω)) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hu : TendstoUniformly (fun j => (turn x ω (s j) : ST3.Sphere → ST3.Sphere)) (frame (x.sphere ω).1) atTop) (b : Bool) :
    Tendsto (fun j => P704.signedLoops (x.primary.finite (s j) ω).2.1 b) atTop (𝓝 (signed (surfaceInput x ω) b)) := by
  choose σ h1 h2 using G.sign hC
  obtain ⟨e₀, he₀⟩ := mapCollection_spec (frame (x.sphere ω).1) (x.sphere ω).1.1.2
  obtain ⟨e₁, he₁⟩ := signed_occurrence (surfaceInput x ω) b
  let D : ∀ j, Loops (x.primary.finite (s j) ω) → Bool := fun j L => physicalDirection (x.primary.finite (s j) ω).2.1 L.out
  let e₂ : {q : Occurrence (loops (surfaceInput x ω)) // HasSign (surfaceInput x ω) b (occurrenceLoop q).trace} ≃ {k : Occ x ω // σ k = b} :=
    (e₀.subtypeEquiv fun k => by
      have h5 : HasSign (surfaceInput x ω) b (occurrenceLoop (e₀ k)).trace ↔ b = σ k := by
        rw [he₀, P38.loop_map_trace]; exact h2 k b
      exact eq_comm.trans h5.symm).symm
  have hfin : ∀ j, ∃ e : Occurrence (P704.signedLoops (x.primary.finite (s j) ω).2.1 b) ≃ {L // D j L = b},
      ∀ i, occurrenceLoop i = (loopOf (η (s j) (e i).val)).map (turn x ω (s j)) := by
    intro j
    set y := (x.primary.finite (s j) ω).2.1 with hy
    have h3 := P1861.signedLoops_eq y.1.1 y.1.2 y.2 b
    obtain ⟨e, he⟩ := P266.occurrence_equiv (fun L : {L // D j L = b} =>
      P266.ringLoop (ST1.representative y.1.1).1 (ST1.representative y.1.1).2 y.1.2 L.1)
    rw [show P704.signedLoops y b = _ from h3]
    exact ⟨e, fun i => (he i).trans (tour_moved (G.chosen.tour (s j) (e i).val))⟩
  choose e he using hfin
  refine match_limit e (e₁.trans e₂) (fun j L => (loopOf (η (s j) L.val)).map (turn x ω (s j)))
    (fun k => (occurrenceLoop k.val).map (frame (x.sphere ω).1)) he (fun i => ?_) fun ε hε => ?_
  · rw [he₁, Equiv.trans_apply, ← he₀]
    exact congrArg occurrenceLoop (congrArg Subtype.val (e₂.symm_apply_apply (e₁ i))).symm
  obtain ⟨δ, hδ, hmod⟩ := P352.modulus hu hε
  have hF := finite_large_occurrences (x.sphere ω).1.1.2 (δ / 4) (by positivity)
  have ev := fun {P : ℕ → Prop} (h : ∀ᶠ j in atTop, P j) => hs.eventually h
  have h3 : ∀ᶠ j in atTop, ∀ k ∈ hF.toFinset, D j (c (s j) k) = σ k ∧ dLoop (loopOf (η (s j) (c (s j) k))) (occurrenceLoop k) < δ ∧
      ∀ l ∈ hF.toFinset, k ≠ l → c (s j) k ≠ c (s j) l := by
    refine (Finset.eventually_all _).2 fun k _ => (ev (h1 k)).and ((ev (Metric.tendsto_nhds.1 (G.chosen.conv k) δ hδ)).and
      ((Finset.eventually_all _).2 fun l _ => ?_))
    by_cases hkl : k = l
    · exact .of_forall fun _ h => (h hkl).elim
    · exact (ev (G.chosen.ne hkl)).mono fun _ h _ => h
  filter_upwards [hmod, h3, ev (G.chosen.large (δ / 2) (by positivity))] with j m1 m2 m3
  refine ⟨{k | k.val ∈ hF.toFinset}, fun k => ⟨c (s j) k.val.val, (m2 _ k.2).1.trans k.val.2⟩, fun k l hkl => ?_, fun k => ?_, fun L hL => ?_, fun k hk => ?_⟩
  · by_contra hn
    exact (m2 _ k.2).2.2 _ l.2 (fun h => hn (Subtype.ext (Subtype.ext h))) (congrArg Subtype.val hkl)
  · exact P352.dLoop_map_le hε.le (fun x y hxy => (m1 x y hxy).1) (m2 _ k.2).2.1
  · refine P352.diameter_map_le hε.le (fun x y hxy => (m1 x y hxy).2.1) (lt_of_le_of_lt (not_lt.1 fun hd => ?_) (half_lt_self hδ))
    obtain ⟨k, h4, h5⟩ := m3 _ hd
    have hk : k ∈ hF.toFinset := hF.mem_toFinset.2 (show δ / 4 < _ by linarith)
    exact hL ⟨⟨k, (m2 k hk).1.symm.trans (h5 ▸ L.2)⟩, hk⟩ (Subtype.ext h5)
  · refine P352.diameter_map_le hε.le (fun x y hxy => (m1 x y hxy).2.2) (lt_of_le_of_lt (not_lt.1 fun hd => ?_) (show δ / 4 < δ by linarith))
    exact hk (hF.mem_toFinset.2 hd)

end CriticalFK.P1858
#print axioms CriticalFK.P1858.Good.signed_limit
