{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.RemoveColumns where

-- Add back an additive choice of lift of the differential. Over F₂
-- this fixes cycles and kills every column recovered by that choice.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)

module At (G H : AbGroup ℓ-zero) (D : AbGroupHom G H) (s : AbGroupHom H G)
  (two : (x : G .fst) → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
  module A = AbGroupStr (G .snd)
  module B = AbGroupStr (H .snd)
  correction : AbGroupHom G G
  correction = addGroupHom G G idGroupHom (compGroupHom D s)
  private
    fixed : (x : G .fst) → D .fst x ≡ B.0g → correction .fst x ≡ x
    fixed x eq = cong (x A.+_) (cong (s .fst) eq ∙ IsGroupHom.pres1 (s .snd)) ∙ A.+IdR x

  module On (P : G .fst → Type₀) (prop : (x : G .fst) → isProp (P x))
    (zero : P A.0g) (plus : {x y : G .fst} → P x → P y → P (x A.+ y)) where
    Q : G .fst → Type₀
    Q x = P (correction .fst x)
    is-prop : (x : G .fst) → isProp (Q x)
    is-prop x = prop (correction .fst x)
    origin : Q A.0g
    origin = subst P (sym (IsGroupHom.pres1 (correction .snd))) zero
    add : {x y : G .fst} → Q x → Q y → Q (x A.+ y)
    add {x} {y} a b = subst P (sym (IsGroupHom.pres· (correction .snd) x y)) (plus a b)
    cycle : {x : G .fst} → D .fst x ≡ B.0g → P x → Q x
    cycle {x} eq = subst P (sym (fixed x eq))
    column : {x : G .fst} {w : H .fst} → D .fst x ≡ w → s .fst w ≡ x → Q x
    column {x} eq p = subst P (sym (cong (x A.+_) (cong (s .fst) eq ∙ p) ∙ two x)) zero
    recover : (x : G .fst) → D .fst x ≡ B.0g → Q x → P x
    recover x eq = subst P (fixed x eq)
