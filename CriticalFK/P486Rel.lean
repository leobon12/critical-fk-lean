import CriticalFK.P486Fan

/-! P486: the relation `Rel` of two collared disks is a homeomorphism. -/
noncomputable section
open Set Topology
namespace CriticalFK.P486
open ST1

variable {T X T' Y K B : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Sheet T X} {S' : Sheet T' Y}
  {nx : B → B} {st : Fin 3 → K ⊕ (B × Bool) → K ⊕ (B × Bool)}
  {F : Fan S K B nx st} {F' : Fan S' K B nx st}

theorem Rel.copy {t t' : T} {p p' : Triangle} {z z' : Y} (h : Rel F F' t p z) (h1 : t = t') (h2 : p = p')
    (h3 : z = z') : Rel F F' t' p' z' := by subst h1 h2 h3; exact h

theorem param_mem {m j : ℕ} (hj : j ≤ 2 * m + 1) (σ : II) :
    0 ≤ ((j:ℝ) + σ.1) / (2 * m + 2) ∧ ((j:ℝ) + σ.1) / (2 * m + 2) ≤ 1 := by
  have h1 := σ.2.1
  have h2 := σ.2.2
  have hp : (0:ℝ) < 2 * m + 2 := by positivity
  have h3 : (j:ℝ) ≤ 2 * m + 1 := by exact_mod_cast hj
  exact ⟨by positivity, by rw [div_le_one hp]; linarith⟩

theorem tr_coord (σ ρ : II) : (tr σ ρ).val = (2 * ρ.1 * σ.1 / 3, ρ.1 / 3) := rfl
theorem we_coord (σ ρ : II) : (we σ ρ).val = (ρ.1 * σ.1 / 3, ρ.1 * (1 - σ.1) / 3) := rfl

/-- The apex of a fan, at any of its triangles. -/
theorem rel_apex (F : Fan S K B nx st) (F' : Fan S' K B nx st) (b : B) {j : ℕ} (hj : j ≤ 2 * F.m b + 1) :
    Rel F F' (F.arc b j) (triangleCorner 0) (S'.inc (F'.fl (.inr (b, true))) (triangleCorner 0)) := by
  have h := Rel.fan (F := F) (F' := F') b j hj 0 0
  rw [cpt_apex, F'.sweep_apex b (param_mem hj 0).1 (param_mem hj 0).2] at h
  exact h

theorem apex_eq (F : Fan S K B nx st) (b : B) : S.inc (F.fl (.inr (nx b, false))) (triangleCorner 0) =
    S.inc (F.fl (.inr (b, true))) (triangleCorner 0) := by
  have h1 := F.sweep_apex b zero_le_one le_rfl
  rw [F.sweep_one] at h1
  rw [← h1]
  congr 1
  exact Subtype.ext (Prod.ext (by simp [tr, triangleCorner]) (by simp [tr, triangleCorner]))

theorem corner_side (p : Triangle) (h : 2 * p.val.2 ≤ p.val.1) (h0 : p.val.1 = 0) : p = triangleCorner 0 := by
  have := p.2.2.1
  exact Subtype.ext (Prod.ext (by simp [triangleCorner, h0]) (by simp [triangleCorner]; linarith))

/-- The fan triangles at the two ends meet the triangles at the disk along `σ' = 1`. -/
theorem rel_end (b : B) {j : ℕ} (hj : j = 0 ∨ j = 2 * F.m b + 1) {σ ρ : II} (h : ρ = 0 ∨ ori j σ = 1) :
    ∃ b' x, F.arc b j = F.fl (.inr (b', x)) ∧
      2 * (cpt (2 * F.m b + 1) j σ ρ).val.2 ≤ (cpt (2 * F.m b + 1) j σ ρ).val.1 ∧
      F'.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ = S'.inc (F'.fl (.inr (b', x))) (cpt (2 * F.m b + 1) j σ ρ) := by
  have hj' : j ≤ 2 * F.m b + 1 := by omega
  have hc : cpt (2 * F.m b + 1) j σ ρ = tr (ori j σ) ρ := by unfold cpt; exact ite_eq_left hj
  have hs : 2 * (cpt (2 * F.m b + 1) j σ ρ).val.2 ≤ (cpt (2 * F.m b + 1) j σ ρ).val.1 := by
    rw [hc, tr_coord]
    rcases h with rfl | h
    · simp
    · rw [h]; simp only [Set.Icc.coe_one]; linarith
  have hp : (0:ℝ) < 2 * F.m b + 2 := by positivity
  rcases hj with rfl | rfl
  · refine ⟨b, true, F.first b, hs, ?_⟩
    rcases h with rfl | h
    · rw [F'.sweep_apex b (param_mem hj' σ).1 (param_mem hj' σ).2, cpt_apex]
    · have h1 : σ = 0 := by
        have : ori 0 σ = unitInterval.symm σ := by simp [ori]
        rw [this] at h
        rw [← unitInterval.symm_symm σ, h]; simp
      rw [hc, h, h1]
      simpa using F'.sweep_zero b ρ
  · refine ⟨nx b, false, F.last b, hs, ?_⟩
    rcases h with rfl | h
    · rw [F'.sweep_apex b (param_mem hj' σ).1 (param_mem hj' σ).2, cpt_apex, apex_eq]
    · have h1 : σ = 1 := by
        have : ori (2 * F.m b + 1) σ = σ := by simp [ori]
        rwa [this] at h
      have e : (((2 * F.m b + 1 : ℕ) : ℝ) + (1 : II).1) / (2 * F.m b + 2) = 1 := by
        rw [div_eq_one_iff_eq hp.ne']; push_cast
        have h3 : ((1 : II) : ℝ) = 1 := rfl
        linarith
      rw [hc, h, h1, e, F'.sweep_one]

/-- A step across a side from a triangle at the disk. -/
theorem rel_side_step (hC : Core nx st) (b : B) (x : Bool) (p : Triangle) (hp : 2 * p.val.2 ≤ p.val.1) (i : Fin 3)
    (hi : barycentric p i = 0) :
    Rel F F' (S.acr i (F.fl (.inr (b, x)))) p (S'.inc (F'.fl (.inr (b, x))) p) := by
  have base : ∀ i : Fin 3, i ≠ 1 → barycentric p i = 0 →
      S'.inc (F'.fl (.inr (b, x))) p = S'.inc (F'.fl (st i (.inr (b, x)))) p := fun i h1 h2 => by
    rw [← F'.step i _ (fun h => (h1 h).elim), S'.glue _ _ _ h2]
  fin_cases i
  · refine (Rel.side b (!x) p hp).copy ?_ rfl ?_
    · rw [F.step _ _ (by simp), show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hC.zero]
    · rw [base 0 (by decide) hi, hC.zero]
  · have h0 : p.val.1 = 0 := hi
    obtain rfl := corner_side p hp h0
    cases x
    · obtain ⟨b, rfl⟩ := hC.nx_surj b
      refine (rel_apex F F' b (j := 2 * F.m b) (by omega)).copy ?_ rfl (apex_eq F' b).symm
      have h1 := F.next b (2 * F.m b) le_rfl
      rw [F.last, ite_eq_left (by simp)] at h1
      change _ = S.acr 1 _
      rw [h1, S.inv]
    · refine (rel_apex F F' b (j := 1) (by omega)).copy ?_ rfl rfl
      have h1 := F.next b 0 (Nat.zero_le _)
      rw [F.first, ite_eq_left (by simp)] at h1
      exact h1
  · have h0 : p.val.2 = 0 := hi
    change Rel F F' (S.acr 2 _) p _
    rw [F.step _ _ (by simp), base 2 (by decide) hi]
    rcases st 2 (.inr (b, x)) with a | ⟨b', x'⟩
    · exact Rel.core a p
    · exact Rel.side b' x' p (by have := p.2.1; linarith)

theorem rel_step (hC : Core nx st) {t : T} {p : Triangle} {z : Y} (h : Rel F F' t p z) (i : Fin 3)
    (hi : barycentric p i = 0) : Rel F F' (S.acr i t) p z := by
  cases h with
  | core a p =>
    have e : S'.inc (F'.fl (.inl a)) p = S'.inc (F'.fl (st i (.inl a))) p := by
      rw [← F'.step i _ (fun _ => rfl), S'.glue _ _ _ hi]
    rw [F.step i _ (fun _ => rfl), e]
    rcases hs : st i (.inl a) with a' | ⟨b', x'⟩
    · exact Rel.core a' p
    · obtain rfl := hC.base i a _ hs
      have h0 : p.val.2 = 0 := hi
      exact Rel.side b' x' p (by have := p.2.1; linarith)
  | side b x p hp => exact rel_side_step hC b x p hp i hi
  | fan b j hj σ ρ =>
    have hp : (0:ℝ) < 2 * F.m b + 2 := by positivity
    have viaEnd : (j = 0 ∨ j = 2 * F.m b + 1) → (ρ = 0 ∨ ori j σ = 1) →
        Rel F F' (S.acr i (F.arc b j)) (cpt (2 * F.m b + 1) j σ ρ) (F'.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ) := by
      intro h1 h2
      obtain ⟨b', x, e1, e2, e3⟩ := rel_end (F := F) (F' := F') b h1 h2
      rw [e1, e3]
      exact rel_side_step hC b' x _ e2 i hi
    have up : j ≤ 2 * F.m b → i = (if Even j then 1 else 2) → σ = 1 →
        Rel F F' (S.acr i (F.arc b j)) (cpt (2 * F.m b + 1) j σ ρ) (F'.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ) := by
      rintro h1 rfl rfl
      refine (Rel.fan b (j+1) (by omega) 0 ρ).copy (F.next b j h1)
        (Fan.cpt_link _ j (Fan.odd_last _) (by omega) ρ).2 ?_
      congr 2
      push_cast
      have h3 : ((1 : II) : ℝ) = 1 := rfl
      have h4 : ((0 : II) : ℝ) = 0 := rfl
      linarith
    have down : ∀ j', j = j' + 1 → i = (if Even j' then 1 else 2) → σ = 0 →
        Rel F F' (S.acr i (F.arc b j)) (cpt (2 * F.m b + 1) j σ ρ) (F'.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ) := by
      rintro j' rfl rfl rfl
      refine (Rel.fan b j' (by omega) 1 ρ).copy ?_
        (Fan.cpt_link _ j' (Fan.odd_last _) (by omega) ρ).2.symm ?_
      · rw [F.next b j' (by omega), S.inv]
      · congr 2
        push_cast
        have h3 : ((1 : II) : ℝ) = 1 := rfl
        have h4 : ((0 : II) : ℝ) = 0 := rfl
        linarith
    -- the inner end of the parameter: link side
    have link : ori j σ = 0 → i = 1 →
        Rel F F' (S.acr i (F.arc b j)) (cpt (2 * F.m b + 1) j σ ρ) (F'.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ) := by
      intro h1 h2
      by_cases he : Even j
      · have : σ = 1 := by
          rw [ori, ite_eq_left he] at h1
          rw [← unitInterval.symm_symm σ, h1]; simp
        refine up ?_ (by rw [h2, ite_eq_left he]) this
        rcases Nat.lt_or_ge (2 * F.m b) j with h3 | h3
        · exact ((by obtain rfl : j = 2 * F.m b + 1 := by omega
                     exact Fan.odd_last _ he : False)).elim
        · exact h3
      · have : σ = 0 := by rwa [ori, ite_eq_right he] at h1
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
          have : j ≠ 0 := by rintro rfl; exact he (by simp)
          omega⟩
        refine down j' rfl ?_ this
        rw [Nat.even_add_one, not_not] at he
        rw [h2, ite_eq_left he]
    by_cases hj0 : j = 0 ∨ j = 2 * F.m b + 1
    · have hc : cpt (2 * F.m b + 1) j σ ρ = tr (ori j σ) ρ := by unfold cpt; exact ite_eq_left hj0
      rw [hc] at hi
      have hr := ρ.2.2
      have hr0 := ρ.2.1
      have ho := (ori j σ).2.2
      have ho0 := (ori j σ).2.1
      fin_cases i
      · apply viaEnd hj0; right
        have h1 : 1 - 2 * ρ.1 * (ori j σ).1 / 3 - ρ.1 / 3 = 0 := hi
        apply Subtype.ext
        change (ori j σ).1 = 1
        nlinarith
      · have h1 : 2 * ρ.1 * (ori j σ).1 / 3 = 0 := hi
        have h2 : ρ.1 * (ori j σ).1 = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h2 | h2
        · exact viaEnd hj0 (Or.inl (Subtype.ext h2))
        · exact link (Subtype.ext h2) rfl
      · have h1 : ρ.1 / 3 = 0 := hi
        exact viaEnd hj0 (Or.inl (Subtype.ext (by change ρ.1 = 0; linarith)))
    · have hc : cpt (2 * F.m b + 1) j σ ρ = we (ori j σ) ρ := by unfold cpt; exact ite_eq_right hj0
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hi' := hi
      rw [hc] at hi
      have hr := ρ.2.2
      have hr0 := ρ.2.1
      have ho := (ori (j'+1) σ).2.2
      have ho0 := (ori (j'+1) σ).2.1
      have apex : ρ = 0 → (i = 1 ∨ i = 2) → Rel F F' (S.acr i (F.arc b (j'+1))) (cpt (2 * F.m b + 1) (j'+1) σ ρ)
          (F'.sweep b (((j'+1 : ℕ) + σ.1) / (2 * F.m b + 2)) ρ) := by
        rintro rfl h2
        rw [cpt_apex, F'.sweep_apex b (param_mem hj σ).1 (param_mem hj σ).2]
        have h3 : i = (if Even (j'+1) then 1 else 2) ∨ i = (if Even j' then 1 else 2) := by
          have h4 : Even (j'+1) ↔ ¬ Even j' := Nat.even_add_one
          by_cases he : Even j'
          · rw [ite_eq_right (fun h => h4.1 h he), ite_eq_left he]; exact h2.symm
          · rw [ite_eq_left (h4.2 he), ite_eq_right he]; exact h2
        rcases h3 with rfl | rfl
        · rw [← F.next b _ (by omega)]; exact rel_apex F F' b (by omega)
        · rw [F.next b j' (by omega), S.inv]; exact rel_apex F F' b (by omega)
      fin_cases i
      · have h1 : 1 - ρ.1 * (ori (j'+1) σ).1 / 3 - ρ.1 * (1 - (ori (j'+1) σ).1) / 3 = 0 := hi
        nlinarith
      · have h1 : ρ.1 * (ori (j'+1) σ).1 / 3 = 0 := hi
        have h2 : ρ.1 * (ori (j'+1) σ).1 = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h2 | h2
        · exact apex (Subtype.ext h2) (Or.inl rfl)
        · exact link (Subtype.ext h2) rfl
      · have h1 : ρ.1 * (1 - (ori (j'+1) σ).1) / 3 = 0 := hi
        have h2 : ρ.1 * (1 - (ori (j'+1) σ).1) = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h2 | h2
        · exact apex (Subtype.ext h2) (Or.inr rfl)
        · have h3 : ori (j'+1) σ = 1 := Subtype.ext (by change _ = (1:ℝ); linarith)
          by_cases he : Even (j'+1)
          · have : σ = 0 := by
              rw [ori, ite_eq_left he] at h3
              rw [← unitInterval.symm_symm σ, h3]; simp
            refine down j' rfl ?_ this
            rw [Nat.even_add_one] at he
            rw [ite_eq_right he]; rfl
          · have : σ = 1 := by rwa [ori, ite_eq_right he] at h3
            refine up (by omega) (by rw [ite_eq_right he]; rfl) this

end CriticalFK.P486
