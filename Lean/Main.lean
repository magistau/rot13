inductive CharCase
| upper
| lower
deriving
  DecidableEq,
  BEq,
  Ord,
  Repr,
  Inhabited

def CharCase.base : CharCase → {c : Char // c.isAlpha}
  | .lower => ⟨'a', by decide⟩
  | .upper => ⟨'A', by decide⟩

theorem Char.isUpper_iff (c : Char) : c.isUpper ↔ 'A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'Z'.toNat := by
  unfold Char.isUpper
  simp only [
    decide_eq_true_iff,
    ge_iff_le,
    UInt32.le_iff_toNat_le,
    Char.toNat_val,
  ]

theorem Char.isLower_iff (c : Char) : c.isLower ↔ 'a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'z'.toNat := by
  unfold Char.isLower
  simp only [
    Bool.and_eq_true_iff,
    decide_eq_true_iff,
    ge_iff_le,
    UInt32.le_iff_toNat_le,
    Char.toNat_val,
  ]

def CharCase.ofChar (c : {c : Char // c.isAlpha}) : CharCase :=
  if c.val.isLower then .lower else .upper

theorem CharCase.ofChar_lower_iff : ∀c, ofChar c = lower ↔ c.val.isLower := by
  intro c
  obtain ⟨c, hc⟩ := c
  unfold ofChar
  simp only
  rw [ite_eq_left_iff]
  simp only [reduceCtorEq]
  rw [Bool.not_eq_true, imp_false, Bool.not_eq_false]

theorem CharCase.ofChar_upper_iff : ∀c, ofChar c = upper ↔ c.val.isUpper := by
  intro c
  obtain ⟨c, hc⟩ := c
  unfold ofChar
  simp only
  rw [ite_eq_right_iff]
  simp only [reduceCtorEq]
  rw [imp_false]
  unfold Char.isAlpha at hc
  rw [Bool.or_eq_true_iff] at hc
  rw [Char.isLower_iff, Char.isUpper_iff] at *
  simp only [↓Char.isValue, Char.reduceToNat] at *
  omega

theorem Char.ofNatAux_toNat (n : Nat) (h : n.isValidChar) : (Char.ofNatAux n h).toNat = n := by
  unfold ofNatAux
  rw [Char.toNat, UInt32.toNat]
  simp only
  apply BitVec.toNat_ofNatLT

def CharCase.toChar (c : CharCase) (s : Fin 26) : {c : Char // c.isAlpha} where
  val :=
    Char.ofNatAux (c.base.val.toNat + s.val)
    <| by
      unfold base Nat.isValidChar
      split
      all_goals
        simp only [↓Char.isValue, Char.reduceToNat]
        omega

  property := by
    unfold Char.isAlpha
    rw [
      Bool.or_eq_true_iff,
      Char.isLower_iff,
      Char.isUpper_iff,
      Char.ofNatAux_toNat
    ]
    cases c
    <;> unfold base
    <;> simp only [↓Char.isValue, Char.reduceToNat]
    <;> omega

def CharCase.splitChar (c : {c : Char // c.isAlpha}) : CharCase × Fin 26 where
  fst := ofChar c
  snd := {
    val := c.val.toNat - (ofChar c).base.val.toNat,
    isLt := by
      obtain ⟨c, hc⟩ := c
      simp only
      rw [base.eq_def]
      cases h: ofChar _
      all_goals
        first
        | rw [ofChar_upper_iff, Char.isUpper_iff] at h
        | rw [ofChar_lower_iff, Char.isLower_iff] at h
        simp only [
          ↓Char.isValue,
          Char.reduceToNat,
        ] at *
        omega
  }

def rot13 (s : String) : String :=
  s.map aux
  where
    aux c :=
      if h: c.isAlpha then
        let ⟨case, s⟩ := CharCase.splitChar ⟨c, h⟩
        CharCase.toChar case (s + 13)
      else c

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout

  stdout.putStrLn "Enter string to encode:"
  let line ← stdin.getLine
  stdout.putStrLn "Encoded string:"
  stdout.putStr <| rot13 line

example: rot13 "NOWHERE abjurer 123." = "ABJURER nowhere 123." := by
  unfold rot13
  rw [← String.toList_inj, String.toList_map]
  decide

theorem CharCase.splitChar_linv_toChar : splitChar.LeftInverse toChar.uncurry := by
  intro ⟨cc, s⟩
  rw [Function.uncurry_apply_pair]
  unfold splitChar
  have hcc : ofChar (cc.toChar s) = cc := by
    cases h: cc
    case' upper => rw [ofChar_upper_iff, Char.isUpper_iff]
    case' lower => rw [ofChar_lower_iff, Char.isLower_iff]
    all_goals
      rw [
        toChar,
        Char.ofNatAux_toNat,
        base,
      ]
      simp only [↓Char.isValue, Char.reduceToNat]
      omega

  ext <;> simp only
  · exact hcc
  · rw [hcc]
    unfold toChar
    rw [Char.ofNatAux_toNat, Nat.add_sub_cancel_left]

theorem CharCase.toChar_linv_splitChar : toChar.uncurry.LeftInverse splitChar := by
  intro ⟨c, hc⟩
  rw [
    Function.uncurry_apply_pair,
    toChar,
  ]
  congr
  rw [splitChar]
  simp only [UInt32.toFin_toBitVec, UInt32.toFin_val, Char.toNat_val]
  rw [Nat.add_sub_cancel']
  cases h : ofChar ⟨c, hc⟩
  case' upper => rw [ofChar_upper_iff, Char.isUpper_iff] at h
  case' lower => rw [ofChar_lower_iff, Char.isLower_iff] at h
  all_goals
    unfold base
    simp only [Char.reduceToNat] at *
    omega

theorem rot13_aux_inv : rot13.aux ∘ rot13.aux = id := by
  funext c
  rw [
    id_eq,
    Function.comp_apply,
  ]
  unfold rot13.aux
  split <;> rename_i h
  · rw [dite_eq_left <| (CharCase.toChar ..).property]
    simp only [← Function.uncurry_apply_pair CharCase.toChar]
    repeat rw [CharCase.splitChar_linv_toChar]
    have hf : ∀x : Fin 26, x + 13 + 13 = x := by omega
    simp only
    rw [hf, CharCase.toChar_linv_splitChar]
  · rfl

theorem rot13_inv : rot13 ∘ rot13 = id := by
  unfold rot13
  unfold Function.comp
  simp only [String.map_map, rot13_aux_inv, String.map_id]
  rfl
