import CriticalFK.P1893Plan
import CriticalFK.P1988Places
import CriticalFK.P1988Seen

/-! P1988: `P1893.Gap8`, the loose targets can be chosen alike. The statement `P1893.Matched` is proved without `P1893.Relist`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P965 P1893 P1920 P1649
open P1302 (callers childStep readsTarget setTape)

theorem ev_list {A : Type*} {p : A → ℕ → Prop} : ∀ L : List A, (∀ a ∈ L, ∀ᶠ j in atTop, p a j) → ∀ᶠ j in atTop, ∀ a ∈ L, p a j
  | [], _ => .of_forall fun _ _ h => absurd h List.not_mem_nil
  | a :: L, h => ((h a List.mem_cons_self).and (ev_list L fun b hb => h b (List.mem_cons_of_mem _ hb))).mono fun j h => by simpa using h

theorem sharp_neg {y : ℕ → ℤ} (h : Sharp y) : Sharp fun j => -y j := by
  rcases h with ⟨d, h⟩ | h | h
  · exact .inl ⟨-d, h.mono fun _ h => by simp only [h]⟩
  · exact .inr (.inr (tendsto_neg_atTop_atBot.comp h))
  · exact .inr (.inl (tendsto_neg_atBot_atTop.comp h))

theorem source_move {x : PalmSample} {u : Seeds} {a : S12.Address} (h : mosaicCaller (setTape x u) a = mosaicCaller x a) :
    sourceAt (setTape x u) a = sourceAt x a :=
  congrArg (fun o : Option (FanCaller (ST1.representative x.2.1.1.1)) => (o.map fun c : FanCaller (ST1.representative x.2.1.1.1) => (c.sourceIndex : ℤ)).getD 0) h

/-- The old tape. -/
theorem retaped_self {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} (D : Draft c P m x) : Retaped c P m x x.2.1.2 :=
  ⟨D, rfl, rfl, rfl, fun _ => rfl, rfl, SameKind.refl c P m x, fun _ _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

section seq
variable {c : FiniteChartCode} {Q Q' : ℕ → ℝ} {M M' : ℕ → MosaicMarks} {x y : ℕ → PalmSample}

/-- **The chosen places are allowed places of the second charts**, from some place on. -/
theorem place_late (E : Firm c (inter Q Q') (inter M M') (inter x y)) {a : S12.Address} (ha : a ∈ callers c) {U V : List (ℕ → ℤ)}
    (H : Span c (inter Q Q') (inter M M') (inter x y) a U V) (hG : ∀ᶠ j in atTop, ∃ v, May (inter x y j) a v) {φ : ℕ → ℕ} (hφ : StrictMono φ) {T : ℕ → ℤ}
    (hT : ∀ r, Seen c (inter Q Q') (inter M M') (inter x y) a r → Sharp fun j => inter ((fun i => targetAt (x i) a) ∘ φ) T j - r (mix φ j)) :
    ∀ᶠ i in atTop, ∃ p v : ℕ, Rim (y (φ i)) a p v ∧ May (y (φ i)) a v ∧ (p : ℤ) = T i := by
  obtain ⟨h1, h2, h3⟩ := H
  have he : Tendsto (fun i => 2 * φ i) atTop atTop := (strictMono_nat_of_lt_succ fun n => by have := hφ (Nat.lt_succ_self n); simp only [Nat.succ_eq_add_one] at this; omega).tendsto_atTop
  have ho : Tendsto (fun i => 2 * φ i + 1) atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ _) he
  have h2i : Tendsto (fun i : ℕ => 2 * i + 1) atTop atTop := (strictMono_nat_of_lt_succ fun n => by omega).tendsto_atTop
  -- at the first charts
  have first : ∀ᶠ i in atTop, (∀ r ∈ U, r (2 * φ i) ≤ targetAt (x (φ i)) a) ∧ ∀ r ∈ V, targetAt (x (φ i)) a < r (2 * φ i) := by
    filter_upwards [he.eventually (h3.and hG)] with i ⟨k1, k2⟩
    obtain ⟨p, v, k3, k4, k5⟩ := target_place (E.draft (2 * φ i)).2 ha k2
    rw [inter_even] at k5
    rw [k5]
    exact (k1.1 p v k3).1 k4
  have low : ∀ r ∈ U, ∀ᶠ j in atTop, 0 ≤ inter ((fun i => targetAt (x i) a) ∘ φ) T j - r (mix φ j) := fun r hr =>
    sharp_sign' (hT r (h1 r hr)) 0 (first.mono fun i h => by
      rw [inter_even, mix_even]; have := h.1 r hr; simp only [Function.comp_apply]; omega)
  have high : ∀ r ∈ V, ∀ᶠ j in atTop, 1 ≤ -(inter ((fun i => targetAt (x i) a) ∘ φ) T j - r (mix φ j)) := fun r hr =>
    sharp_sign' (sharp_neg (hT r (h2 r hr))) 1 (first.mono fun i h => by
      rw [inter_even, mix_even]; have := h.2 r hr; simp only [Function.comp_apply]; omega)
  have pos := sharp_sign' (hT _ (.const a 0)) 0 (.of_forall fun i => by
      rw [inter_even]; have := (target_bounds (x (φ i)) a).1; simp only [Function.comp_apply]; omega)
  filter_upwards [h2i.eventually ((ev_list U low).and ((ev_list V high).and pos)), ho.eventually h3] with i ⟨k1, k2, k3⟩ ⟨g1, g2, _⟩
  simp only [inter_odd, mix_odd, sub_zero] at k1 k2 k3 g1 g2
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le k3
  have hb : (∀ r ∈ U, r (2 * φ i + 1) ≤ (p : ℤ)) ∧ ∀ r ∈ V, (p : ℤ) < r (2 * φ i + 1) :=
    ⟨fun r hr => by have := k1 r hr; omega, fun r hr => by have := k2 r hr; omega⟩
  obtain ⟨v, hv⟩ := g2 p hb
  exact ⟨p, v, hv, (g1 p v hv).2 hb, hp.symm⟩

/-- **THE LOOSE TARGETS CAN BE CHOSEN ALIKE.** -/
theorem matched_at (E : Firm c (inter Q Q') (inter M M') (inter x y)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → Seeds,
    (∀ i, Retaped c (Q' (φ i)) (M' (φ i)) (y (φ i)) (u i)) ∧
    LooseSharp c (inter (Q ∘ φ) (Q' ∘ φ)) (inter (M ∘ φ) (M' ∘ φ)) (inter (x ∘ φ) fun i => setTape (y (φ i)) (u i)) := by
  have Dx : ∀ k, Draft c (Q k) (M k) (x k) := fun k => by have := (E.draft (2 * k)).2; simpa only [inter_even] using this
  have Dy : ∀ k, Draft c (Q' k) (M' k) (y k) := fun k => by have := (E.draft (2 * k + 1)).2; simpa only [inter_odd] using this
  -- the disks which are kept whole, and those which have an allowed slot
  let L : List S12.Address := (callers c).filter fun a => Loose c (inter x y 0) a ∧ ∀ᶠ j in atTop, ∃ v, May (inter x y j) a v
  have hL : ∀ {a}, a ∈ L ↔ a ∈ callers c ∧ Loose c (inter x y 0) a ∧ ∀ᶠ j in atTop, ∃ v, May (inter x y j) a v := fun {a} => by simp [L]
  obtain ⟨φ, hφ, T, hT⟩ := choose_all E.scale (fun a => {r | Seen c (inter Q Q') (inter M M') (inter x y) a r}) (fun a i => targetAt (x i) a)
    (fun a j => P965.rimLen (inter x y j) a) L fun a ha => ⟨fun r hr r' hr' => Seen.sub hr hr', fun r hr => E.tame a (hL.1 ha).1 r hr, Seen.rim a,
      fun i => by rw [inter_even]; exact target_bounds (x i) a⟩
  have late : ∀ a ∈ L, ∀ᶠ i in atTop, ∃ p v : ℕ, Rim (y (φ i)) a p v ∧ May (y (φ i)) a v ∧ (p : ℤ) = T a i := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hL.1 ha
    obtain ⟨-, U, V, H⟩ := span_ex E h1 h2.2.1
    exact place_late E h1 H h3 hφ fun r hr => hT a ha r hr
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (ev_list L late)
  have hψ : StrictMono fun i : ℕ => i + n1 := fun _ _ h => Nat.add_lt_add_right h n1
  set ψ : ℕ → ℕ := fun i => i + n1 with hψd
  have slots : ∀ i a, ∃ v : ℕ, a ∈ L → ∃ p : ℕ, Rim (y (φ (ψ i))) a p v ∧ May (y (φ (ψ i))) a v ∧ (p : ℤ) = T a (ψ i) := by
    intro i a
    by_cases ha : a ∈ L
    · obtain ⟨p, v, h⟩ := hn1 (ψ i) (Nat.le_add_left _ _) a ha
      exact ⟨v, fun _ => ⟨p, h⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose S hS using slots
  have tapes : ∀ i, ∃ u, Retaped c (Q' (φ (ψ i))) (M' (φ (ψ i))) (y (φ (ψ i))) u ∧
      ∀ a ∈ L, ∀ d, mosaicCaller (y (φ (ψ i))) a = some d → targetAt (setTape (y (φ (ψ i))) u) a = d.disk.boundary.idxOf (S i a) := fun i =>
    tape_ex (Dy _) fun a ha => ⟨(hL.1 ha).1, (hL.1 ha).2.1.2.2, (hS i a ha).choose_spec.2.1⟩
  choose u hu hut using tapes
  have hut' : ∀ i, ∀ a ∈ L, targetAt (setTape (y (φ (ψ i))) (u i)) a = T a (ψ i) := by
    intro i a ha
    obtain ⟨p, h1, -, h3⟩ := hS i a ha
    have h1' := h1
    obtain ⟨d, hd, hp⟩ := h1
    have h4 : Rim (y (φ (ψ i))) a (d.disk.boundary.idxOf (S i a)) (S i a) := ⟨d, hd, List.getElem?_idxOf (List.mem_of_getElem? hp)⟩
    rw [hut i a ha d hd, rim_inj h4 h1', h3]
  refine ⟨φ ∘ ψ, hφ.comp hψ, u, hu, ?_⟩
  -- the new charts in turn
  set θ : ℕ → ℕ := mix (φ ∘ ψ) with hθd
  have hθ : Tendsto θ atTop atTop := (mix_mono (hφ.comp hψ)).tendsto_atTop
  let w : ℕ → Seeds := inter (fun i => (x (φ (ψ i))).2.1.2) u
  have hX : (inter (x ∘ (φ ∘ ψ)) fun i => setTape (y ((φ ∘ ψ) i)) (u i)) = fun j => setTape (inter x y (θ j)) (w j) := by
    funext j
    revert j
    refine inter_all (fun i => ?_) fun i => ?_
    · simp only [w, hθd, inter_even, mix_even, Function.comp_apply]; rfl
    · simp only [w, hθd, inter_odd, mix_odd, Function.comp_apply]
  have R : ∀ j, Retaped c (inter Q Q' (θ j)) (inter M M' (θ j)) (inter x y (θ j)) (w j) := by
    refine inter_all (fun i => ?_) fun i => ?_
    · simp only [w, hθd, inter_even, mix_even, Function.comp_apply]; exact retaped_self (Dx _)
    · simp only [w, hθd, inter_odd, mix_odd, Function.comp_apply]; exact hu i
  rw [hX, inter_mix, inter_mix]
  intro n hn y' hy'
  have hnc : n ∈ callers c := hn.1
  have hn0 : Loose c (inter x y 0) n := by
    refine ⟨hnc, fun h => hn.2.1 ?_, hn.2.2⟩
    dsimp only
    rw [(R 0).kind.birth n hnc, (E.alike 0 (θ 0)).birth n hnc]; exact h
  obtain ⟨y0, k1, k2⟩ := seen_back E R hy' n hnc (.of_forall fun _ => rfl)
  by_cases hnL : n ∈ L
  · have k3 := sharp_comp (hT n hnL y0 k1) (mix_mono hψ)
    refine sharp_congr k3 (k2.mono fun j k2 => ?_)
    have e1 : ∀ j, targetAt (setTape (inter x y (θ j)) (w j)) n = inter ((fun i => targetAt (x i) n) ∘ φ) (T n) (mix ψ j) := by
      refine inter_all (fun i => ?_) fun i => ?_
      · simp only [w, hθd, inter_even, mix_even, Function.comp_apply]; rfl
      · simp only [w, hθd, inter_odd, mix_odd, Function.comp_apply]; exact hut' i n hnL
    have e2 : θ j = mix φ (mix ψ j) := congrFun (mix_comp φ ψ) j
    dsimp only [Function.comp_apply]
    rw [e1 j, k2, e2]
  · obtain ⟨h0, U, V, H⟩ := span_ex E hnc hn0.2.1
    have hno := (span_settles E hnc H).resolve_left fun h => hnL (hL.2 ⟨hnc, hn0, h⟩)
    have k3 := sharp_neg (sharp_comp ((E.tame n hnc y0 k1).sharp E.scale) (mix_mono (hφ.comp hψ)))
    refine sharp_congr k3 ?_
    filter_upwards [k2, hθ.eventually hno] with j k2 hno
    have hc := (R j).caller n hnc
    have e0 : sourceAt (setTape (inter x y (θ j)) (w j)) n = sourceAt (inter x y (θ j)) n :=
      source_move hc
    rw [h0] at e0
    have e1 := target_zero e0 fun ⟨v, d, hd, hv⟩ => hno ⟨v, d, hc.symm.trans hd, hv⟩
    rw [e1, k2]; simp [hθd]
end seq

theorem matched : CriticalFK.P1893.Matched := fun _ _ _ _ _ _ _ _ E => matched_at E

/-- **`P1893.Gap8`.** -/
theorem Gap8_of : CriticalFK.P1893.Gap8 := fun _ => matched

end CriticalFK.P1988
#print axioms CriticalFK.P1988.Gap8_of
