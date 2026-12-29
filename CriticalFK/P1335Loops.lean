import CriticalFK.P1335Chart

/-! P1335: the whole rings of a relation as distinct long loops of the sphere. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

section
variable {h : ℕ} {n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest}
  {γ : IntVec (mosaicSchema (mosaicRequests h)).chunks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The enumeration of the whole rings. -/
def en (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest) (γ : IntVec (mosaicSchema (mosaicRequests h)).chunks)
    (i : Fin (stops n γ).card) : Fin (mosaicSchema (mosaicRequests h)).chunks := ((stops n γ).equivFin.symm i).1

theorem en_mem (i : Fin (stops n γ).card) : en n γ i ∈ stops n γ := ((stops n γ).equivFin.symm i).2

theorem en_inj : Function.Injective (en n γ) := fun _ _ h => (stops n γ).equivFin.symm.injective (Subtype.ext h)

theorem en_sum (f : Fin (mosaicSchema (mosaicRequests h)).chunks → ℤ) : ∑ a ∈ stops n γ, f a = ∑ i, f (en n γ i) := by
  rw [← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (stops n γ).equivFin.symm fun a => f a.1).symm

def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- All long rings of the callers of the chart have both sides in the window. -/
def Window (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest) (δ P : ℝ) (x : PalmSample) : Prop :=
  ∀ a, ¬ Central (n a).2 → ∀ e ∈ mosaicTrace x (n a).2.address, ∀ side runs, e.step = .face side runs →
    (P1343.cut (n a).2 : ℝ) * P < max runs.length runs.sum →
      (δ * P ≤ runs.length ∧ (runs.length : ℝ) ≤ P / δ) ∧ (δ * P ≤ runs.sum ∧ (runs.sum : ℝ) ≤ P / δ)

theorem central_reading (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) {a} (hc : Central (n a).2) :
    reading x P m (n a).1 (n a).2 .stop = (palmRed x : ℤ) - palmBlue x := by
  have S := slice_at hn H a
  have hv := (P865.fine_of H).valid _ _ (hn.get a)
  obtain ⟨t, u, h2⟩ := hc
  rw [h2] at S hv ⊢
  obtain ⟨pair, hp⟩ := P1343.cut_exists hv rfl
  obtain ⟨-, ⟨f, g, hR⟩, -⟩ := P1343.central_tidy hp
  have hpos : 0 < palmBlue x := lt_of_lt_of_le (Nat.zero_lt_of_lt S.lt) S.le
  unfold reading
  rw [cutAt_stop]
  change (P965.innerBefore (centralPanel x) (palmBlue x) : ℤ) - palmBlue x = _
  rw [hR.before_all hpos]

/-- **A relation without marks is a relation between loops.** -/
theorem to_rel (H3 : RingFact) (hbit : x.2.2.2 = false) (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) (h0 : ∀ k, coef n γ k = 0) {κ : ℤ}
    (hrel : comb n γ x P m + κ = 0) {δ : ℝ} {d : ℕ} (hw : Window n δ P x) (hd : ∀ a, (n a).2.address.length ≤ d) :
    ∃ σ : Fin (stops n γ).card → Bool, Rel (stops n γ).card (fun i => sgn (σ i) * γ (en n γ i)) (-κ) δ P d x := by
  obtain ⟨φ, hφ, hinj⟩ := H3 x hbit
  let fst : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ := fun a => (readMosaicPiece x P (mosaicRequests h) m (n a).1 (n a).2).first
  let L : Fin (mosaicSchema (mosaicRequests h)).chunks → Loop x := fun a => if Central (n a).2 then center x else φ (n a).2.address (fst a)
  have key : ∀ a, (L a = center x ∨ Big δ P d x (L a)) ∧ ∃ b : Bool, reading x P m (n a).1 (n a).2 .stop = sgn b * ((blue x (L a) : ℤ) - red x (L a)) := by
    intro a
    by_cases hc : Central (n a).2
    · simp only [L, ite_eq_left hc]
      refine ⟨.inl trivial, false, ?_⟩
      rw [central_reading hn H hc]
      change _ = sgn false * ((palmBlue x : ℤ) - palmRed x)
      simp [sgn]
    · simp only [L, ite_eq_right hc]
      obtain ⟨e, side, E⟩ := exposed_at hn H hc
      obtain ⟨h1, h2, h3⟩ := hφ _ _ e side _ E.read E.step
      have h4 := hw a hc e (List.mem_of_getElem? E.read) side _ E.step E.large.2
      have h5 : reading x P m (n a).1 (n a).2 .stop = ((ringRuns x P (n a).2 (m.2[(n a).1]?.getD 0)).sum : ℤ) -
          (ringRuns x P (n a).2 (m.2[(n a).1]?.getD 0)).length := by
        have hne : ∀ t u, (n a).2 ≠ .central t u := fun t u h' => hc ⟨t, u, h'⟩
        unfold reading
        rw [cutAt_stop, disc_ring hne, ringSize_ring hne, List.take_length]
      rw [h5]
      rcases h3 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · refine ⟨.inr ⟨h1, by rw [h6]; exact h4.1, by rw [h7]; exact h4.2, h2.trans (hd a)⟩, false, ?_⟩
        rw [h6, h7]; simp [sgn]
      · refine ⟨.inr ⟨h1, by rw [h6]; exact h4.2, by rw [h7]; exact h4.1, h2.trans (hd a)⟩, true, ?_⟩
        rw [h6, h7]; simp [sgn]
  have hL : ∀ a ∈ stops n γ, ∀ b ∈ stops n γ, L a = L b → a = b := by
    intro a ha b hb hab
    by_contra hne
    have hR : OneRing n x P m a b := by
      by_cases hc : Central (n a).2 <;> by_cases hc' : Central (n b).2
      · exact .inl ⟨hc, hc'⟩
      · obtain ⟨e, side, E⟩ := exposed_at hn H hc'
        simp only [L, ite_eq_left hc, ite_eq_right hc'] at hab
        exact absurd hab.symm (hφ _ _ e side _ E.read E.step).1
      · obtain ⟨e, side, E⟩ := exposed_at hn H hc
        simp only [L, ite_eq_right hc, ite_eq_left hc'] at hab
        exact absurd hab (hφ _ _ e side _ E.read E.step).1
      · obtain ⟨e, side, E⟩ := exposed_at hn H hc
        obtain ⟨e', side', E'⟩ := exposed_at hn H hc'
        simp only [L, ite_eq_right hc, ite_eq_right hc'] at hab
        obtain ⟨h1, c, c', h2, h3, h4⟩ := hinj _ _ e side _ _ _ e' side' _ E.read E.step E'.read E'.step hab
        have occ : ∀ a, ¬ Central (n a).2 → P865.Occurs (mosaicRequests h) (n a).2.address := fun a hc =>
          ⟨(n a).2, List.mem_of_getElem? (hn.get a), fun h' => hc h', Relation.ReflTransGen.refl⟩
        have h5 := P865.unique_of H _ _ (occ a hc) (occ b hc') c c' h2 h3 h4
        exact .inr ⟨hc, hc', h5, h1 h5⟩
    have h1 := apart hn H hne hR
    have ea := (Finset.mem_filter.1 ha).2.2
    have eb := (Finset.mem_filter.1 hb).2.2
    have Sa := slice_at hn H a
    have Sb := slice_at hn H b
    have la := Sa.lt.trans_le Sa.le
    have lb := Sb.lt.trans_le Sb.le
    have hsize : ringSize x P (n a).2 (m.2[(n a).1]?.getD 0) = ringSize x P (n b).2 (m.2[(n b).1]?.getD 0) := by
      rcases hR with ⟨⟨t, u, h2⟩, ⟨t', u', h3⟩⟩ | ⟨h2, h3, h4, h5⟩
      · rw [h2, h3]; rfl
      · obtain ⟨e, side, E⟩ := exposed_at hn H h2
        obtain ⟨e', side', E'⟩ := exposed_at hn H h3
        have h6 := E.read
        rw [h4, h5, E'.read] at h6
        cases h6
        have h7 := E.step.symm.trans E'.step
        rw [ringSize_ring fun t u h' => h2 ⟨t, u, h'⟩, ringSize_ring fun t u h' => h3 ⟨t, u, h'⟩, (F14.Step.face.inj h7).2]
    unfold place at h1
    rw [ea, eb, cutAt_stop, cutAt_stop] at h1
    omega
  choose b hb using fun a => (key a).2
  refine ⟨fun i => b (en n γ i), fun i => L (en n γ i), fun i j hij => en_inj (hL _ (en_mem i) _ (en_mem j) hij), fun i => (key _).1, ?_⟩
  have h1 := comb_whole hn H h0
  rw [en_sum] at h1
  rw [show -κ = comb n γ x P m by linarith, h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb]; ring

end
end CriticalFK.P1335
