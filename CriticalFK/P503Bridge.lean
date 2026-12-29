import CriticalFK.P503Boundary

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open ST1 S03 Equiv

variable {p q : ℕ} (D : Disk p) (E : Disk q)

def bridgeLabels : P73.BridgeDart D E ≃ I01.BridgeDart D E where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inr (.inl a) => .inl (.inr a)
    | .inl (.inr _) => .inr true
    | .inr (.inr _) => .inr false
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr a) => .inr (.inl a)
    | .inr true => .inl (.inr ())
    | .inr false => .inr (.inr ())
  left_inv := by rintro ((a | ⟨⟩) | (a | ⟨⟩)) <;> rfl
  right_inv := by rintro ((a | a) | (_ | _)) <;> rfl

theorem bridgeLabels_flip (a : P73.BridgeDart D E) :
    bridgeLabels D E (P73.bridgeJoinFlip D E a) = I01.bridgeFlip D E (bridgeLabels D E a) := by
  rcases a with ((a | ⟨⟩) | (a | ⟨⟩))
  · rw [P73.bridgeJoinFlip_left]
    cases D with
    | inl D => exact Fin.elim0 a
    | inr D => rfl
  · rw [P73.bridgeJoinFlip_left_new]; rfl
  · rw [P73.bridgeJoinFlip_right]
    cases E with
    | inl E => exact Fin.elim0 a
    | inr E => rfl
  · rw [P73.bridgeJoinFlip_right_new]; rfl

theorem bridgeLabels_next (a : P73.BridgeDart D E) :
    bridgeLabels D E (P73.bridgeJoinFace D E a) = I01.bridgeNext D E (bridgeLabels D E a) := by
  rw [P73.bridgeJoinFace_eq]
  rcases a with ((a | ⟨⟩) | (a | ⟨⟩))
  · simp only [Perm.mul_apply,sumCongr_apply,swap_apply_def,Sum.inl.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,↓reduceIte,Sum.map_inl]
    rw [capFace_old]
    change bridgeLabels D E (.inl (if _ then _ else _)) = if _ then _ else _
    split_ifs <;> rfl
  · simp only [Perm.mul_apply,swap_apply_left,sumCongr_apply,Sum.map_inr]
    rw [capFace_new]
    cases h : boundaryDart E 0 <;> simp [I01.bridgeNext,bridgeLabels,h]
  · simp only [Perm.mul_apply,sumCongr_apply,swap_apply_def,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,↓reduceIte,Sum.map_inr]
    rw [capFace_old]
    change bridgeLabels D E (.inr (if _ then _ else _)) = if _ then _ else _
    split_ifs <;> rfl
  · simp only [Perm.mul_apply,swap_apply_right,sumCongr_apply,Sum.map_inl]
    rw [capFace_new]
    cases h : boundaryDart D 0 <;> simp [I01.bridgeNext,bridgeLabels,h]

theorem bridgeLabels_crossed (a : P73.BridgeDart D E) :
    P73.bridgeJoinCrossed D E a ↔ I01.bridgeCrossed D E (bridgeLabels D E a) := by
  rcases a with ((a | ⟨⟩) | (a | ⟨⟩)) <;> rfl

theorem bridgeAssembly_iff {T : Disk (p+q+2)} :
    I01.BridgeAssembly D E T ↔
      I01.DiskIsomorphism T (P73.bridgeJoinFlip D E) (P73.bridgeJoinFace D E)
        (P73.bridgeJoinCrossed D E) (.inr (.inr ())) := by
  constructor
  · intro h
    have h' := isom_transport (bridgeLabels D E).symm
      (fun a => by apply (bridgeLabels D E).injective
                   rw [apply_symm_apply,bridgeLabels_flip,apply_symm_apply])
      (fun a => by apply (bridgeLabels D E).injective
                   rw [apply_symm_apply,bridgeLabels_next,apply_symm_apply])
      (P' := P73.bridgeJoinCrossed D E)
      (fun a => by rw [bridgeLabels_crossed,apply_symm_apply]) h
    exact h'
  · exact isom_transport (bridgeLabels D E) (bridgeLabels_flip D E)
      (bridgeLabels_next D E) (bridgeLabels_crossed D E)

theorem bridgeAssembly_exists : ∃ T, I01.BridgeAssembly D E T := by
  obtain ⟨T,⟨e⟩⟩ := P73.bridgeJoin_realize D E
  obtain ⟨f⟩ := P72.enc_representative e
  let A : PositiveDisk (p+q+2) := ⟨_,⟨Quotient.mk _ T,
    P71.isDisk_of_isom (isom_symm (P73.representative_mk_isom T)) (P73.bridgeJoin_isDisk D E e)⟩⟩
  exact ⟨.inr A,(bridgeAssembly_iff D E).mpr ((isom_enc A _ _ _ _).mpr ⟨f⟩)⟩

end CriticalFK.P503
