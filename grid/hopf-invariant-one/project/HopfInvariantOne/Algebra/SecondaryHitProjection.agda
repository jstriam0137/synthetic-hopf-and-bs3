{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.SecondaryHitProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)

module At {S T U V A B : AbGroup ℓ-zero} (d : AbGroupHom S T) (d′ : AbGroupHom U V) (f : AbGroupHom S U) (g : AbGroupHom T V)
  (square : (x : S .fst) → g .fst (d .fst x) ≡ d′ .fst (f .fst x)) (s : AbGroupEquiv S A) (u : AbGroupEquiv U A) (v : AbGroupEquiv V B)
  (a : A .fst) (b : B .fst) (z : U .fst) (read : u .fst .fst z ≡ a) (hit : v .fst .fst (d′ .fst z) ≡ b)
  (unit : u .fst .fst (f .fst (invEq (s .fst) a)) ≡ a) where
  observation : AbGroupHom T B
  observation = compGroupHom g (GroupEquiv→GroupHom v)
  generator = invEq (s .fst) a
  private
    chosen : f .fst generator ≡ z
    chosen = sym (retEq (u .fst) (f .fst generator)) ∙ cong (invEq (u .fst)) (unit ∙ sym read) ∙ retEq (u .fst) z
  value : observation .fst (d .fst generator) ≡ b
  value = cong (v .fst .fst) (square generator ∙ cong (d′ .fst) chosen) ∙ hit
