import CriticalFK.P2256Tip
import CriticalFK.P2177

/-! P2256: **`P2180.Gap3`**, the active slot of a consumer. The assembly: requests and parts, the side which leads (`heads_of`), and the case split of `P2256Tip`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P1548 (Stop Part Reads ReadsFrom ReadsTo)
open P2180 (Lead Shape Tip)
open P2036 (nd)
open P2177 (Site)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {A a : S12.Address} {h : ℕ}

theorem early_of {v : SurfaceInput} {q : MosaicRequests} {t : MosaicTime} {e : Stop} (H : ReadsFrom v q u A a t e) : Early t := by
  cases t <;> cases e <;> trivial

theorem late_of {v : SurfaceInput} {q : MosaicRequests} {t : MosaicTime} {e : Stop} (H : ReadsTo v q u A a t e) : Late t := by
  cases t <;> cases e <;> trivial

/-- **Which side leads.** -/
theorem heads_of (S : Site y ω u) (E : Gem y.primary ω h u) (hn : Here y.primary ω A) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = A)
    (hb : P1995.TreeName (surfaceInput y ω) A a) {t : MosaicTime} {e : Stop} (H : ReadsFrom (surfaceInput y ω) (mosaicRequests h) u A a t e) {lead : ℕ → Prop}
    (h1 : e = .start → ∀ ℓ < 2, lead ℓ ↔ ℓ = 0) (h2 : ∀ k τ, e = .mark k τ → ∀ ℓ, lead ℓ) (h3 : ∀ i, e = .jump i → ∀ ℓ, lead ℓ ↔ ∃ (k : Fin 2) (τ : ℝ≥0), P598.BornAt (surfaceInput y ω) a i k τ ∧ ℓ = k.val) :
    Heads y.primary ω h u A lead t := by
  cases t <;> cases e <;> first | exact H.elim | skip
  · exact .mark _ _ _ fun ℓ _ => h2 _ _ rfl ℓ
  · exact .start (h1 rfl)
  · obtain ⟨k₀, k1, k2, J, ⟨r', q1, q2, q3⟩, k3⟩ := lead_jump S E E.gen.env.set.legal hn hr ha hb H
    exact .jump _ k₀ r' q1 q2 q3 k1 (fun ℓ _ => (h3 _ rfl ℓ).trans (k2 ℓ)) J k3

/-- The created list. -/
theorem made_eq {i : ℕ} {t t' : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep A t t')) {k : ℕ} (hk : k < 2) (x : PalmSample) (P : ℝ) :
    chartInterface x P h u (i, true, k) = newLabels x P h u A t t' (sd k) := by
  have e : chartInterface x P h u (i, true, k) = ((match mosaicState x A (requestStep x P (mosaicRequests h) u A t), mosaicState x A (requestStep x P (mosaicRequests h) u A t') with
      | some z, some w => w.freshSides z.disk.boundary
      | _, _ => [])[k]?).getD [] := by rw [interface_eq x P hi]; rfl
  rw [e, newLabels]
  interval_cases k <;> cases mosaicState x A (requestStep x P (mosaicRequests h) u A t) <;> cases mosaicState x A (requestStep x P (mosaicRequests h) u A t') <;> rfl

/-- **One passage and one later piece.** -/
theorem tip_of (S : Site y ω u) (E : Gem y.primary ω h u) {i : ℕ} {a₀ : S12.Address} {c d : Stop} (r1 : Reads (surfaceInput y ω) (mosaicRequests h) u i (.sweep a₀ c d)) {j : ℕ} {Q : Part}
    (hQ : P2180.Runs Q) (r2 : Reads (surfaceInput y ω) (mosaicRequests h) u j Q) {k : ℕ} (hk : k < 2) {σ : ℕ → Bool}
    (sh : ∀ l < 2, Shape y.primary.scale (fun j' => chartInterface (y.primary.finite j' ω) (y.primary.scale j') h u (i, true, k)) (fun j' => chartInterface (y.primary.finite j' ω) (y.primary.scale j') h u (j, false, l)) (σ l)) :
    Tip y.primary.scale (fun j' => chartInterface (y.primary.finite j' ω) (y.primary.scale j') h u (i, true, k)) (fun l j' => chartInterface (y.primary.finite j' ω) (y.primary.scale j') h u (j, false, l)) σ
      (Lead (surfaceInput y ω) Q) := by
  obtain ⟨A, t, t', hi, -, -, ht⟩ := r1
  have hlate := late_of ht
  simp only [made_eq hi hk] at sh ⊢
  have F := P2066.facts_of S.fit
  cases Q with
  | sweep a e f =>
    obtain ⟨A', t₁, u₁, hj, hb, hF, -⟩ := r2
    have hv := E.gen.env.set.legal.at hj
    have hc : ¬ IsCentral (.sweep A' t₁ u₁) := by rintro ⟨_, _, h⟩; cases h
    have hl := live_of E.gen.env hj hc (hv.mono fun j hj => hj.2.1)
    have see := seen_three E hi (sd k) hj hc (by rintro _ h; cases h) (t' := t₁) ⟨hj, rfl, .inl rfl⟩ (.of_forall fun j => rfl) (fun j h => h.2.2.2.2.2.1.le) (.inl ⟨_, _, _, rfl⟩)
    refine tip_eats E hi (sd k) hlate see hl (.sweep_first (List.mem_of_getElem? hj)) (heads_of S E (live_here hl) hj rfl hb hF ?_ ?_ ?_) (fun l hl => sweep_eats E hj (early_of hF) hl) sh
    · rintro rfl ℓ -; exact Iff.rfl
    · rintro k τ rfl ℓ; trivial
    · rintro i rfl ℓ; exact Iff.rfl
  | rest a e =>
    obtain ⟨A', t₁, hj, hb, hF⟩ := r2
    have hv := E.gen.env.set.legal.at hj
    have hc : ¬ IsCentral (.terminal A' t₁) := by rintro ⟨_, _, h⟩; cases h
    have hl := live_of E.gen.env hj hc (hv.mono fun j hj => hj.2.1)
    have see := seen_three E hi (sd k) hj hc (by rintro _ h; cases h) (t' := t₁) ⟨hj, rfl, .inr (.inr ⟨t₁, rfl⟩)⟩ (.of_forall fun j => rfl) (fun j _ => le_rfl) (.inr ⟨_, _, rfl⟩)
    have hf : P873.Follows y.primary ω A' a := P2135.follows_of S.fit E.gen.env.set.legal hj hb
    have hfr := P2222.fresh_iff S hf
    rcases terminal_two E hj hl with ⟨rfl, f1, f2, f3⟩ | ⟨f1, f2⟩
    · refine tip_fresh E hi (sd k) see hl (fun ℓ _ hL => ?_) f2 f3 sh
      cases e with
      | start =>
        obtain ⟨-, p, q1, q2⟩ := hL
        cases Option.some.inj ((F.node_at a).symm.trans q1)
        obtain ⟨j, q3, q4⟩ := (f1.and hfr).exists
        exact q4.1 q3 q2
      | _ => exact hF.elim
    · refine tip_eats E hi (sd k) hlate see hl (.stop (List.mem_of_getElem? hj)) (heads_of S E (live_here hl) hj rfl hb hF ?_ ?_ ?_) f2 sh
      · rintro rfl ℓ -
        have h0 : P598.sourceOf (nd (surfaceInput y ω) a) = 0 := by
          by_contra h
          have : t₁ = .start := by cases t₁ <;> first | rfl | exact hF.elim
          exact f1 ⟨this, (hfr.mono fun j hj => hj.2 h).frequently⟩
        exact ⟨fun h => h.1, fun h => ⟨h, _, F.node_at a, h0⟩⟩
      · rintro k τ rfl ℓ; trivial
      · rintro i rfl ℓ; exact Iff.rfl
  | _ => exact hQ.elim

/-- **`P2180.Gap3`**: the active slot. -/
theorem Gap3_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2180.Gap3 := by
  intro Ω _ _ y hy q hq K W hK hKW
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  have hG : ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible y.primary ω h u → Gem y.primary ω h u := by
    have : SFinite mosaicMarkLaw := P599.marks_sfinite
    exact Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible y.primary z.1 h z.2 → Gem y.primary z.1 h z.2) (ae_all_iff.2 fun h => gem_ae hT hF (.inl hp.1) hp.2 h)
  refine ⟨_, univ, hG.and (P2177.site_ae hT hF hy), .of_forall fun _ => trivial, fun ω hω r _ e => ?_⟩
  filter_upwards [hω.1, hω.2] with u hu S c J π ok p i P s j Q s1 t1 g g' k hk σ sh
  have E := hu _ (P2176.ok_admitted ok)
  have r1 := P2176.spot_reads (p := p) (i := i) (P := P) ok s1
  have r2 := P2176.spot_reads (p := s) (i := j) (P := Q) ok t1
  change Reads r.1.1 _ _ _ _ at r1 r2
  rw [← e] at r1 r2
  change Tip _ _ _ _ (Lead r.1.1 Q)
  rw [← e]
  cases P with
  | sweep a c d => exact tip_of S E r1 g' r2 hk sh
  | _ => exact g.elim

end CriticalFK.P2256
#print axioms CriticalFK.P2256.Gap3_of
#check (CriticalFK.P2256.Gap3_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2180.Gap3)
