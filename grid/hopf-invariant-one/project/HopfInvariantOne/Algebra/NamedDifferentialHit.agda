{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.NamedDifferentialHit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
import Cubical.HITs.PropositionalTruncation as PT

module At {S T A B : AbGroup ℓ-zero} (d : AbGroupHom S T) (s : AbGroupHom S A) (t : AbGroupHom T B)
  (a : A .fst) (b : B .fst)
  (names-s : (x : S .fst) → ¬ (x ≡ AbGroupStr.0g (S .snd)) → s .fst x ≡ a)
  (names-t : (y : T .fst) → ¬ (y ≡ AbGroupStr.0g (T .snd)) → t .fst y ≡ b) where
  Witness = Σ[ x ∈ S .fst ] (s .fst x ≡ a) × (t .fst (d .fst x) ≡ b)
  abstract
    identify : (y : T .fst) → ¬ (y ≡ AbGroupStr.0g (T .snd)) → isInIm d y → PT.∥ Witness ∥₁
    identify y nz = PT.map λ { (x , p) → x , names-s x (λ e → nz (sym p ∙ cong (d .fst) e ∙ IsGroupHom.pres1 (d .snd)))
      , cong (t .fst) p ∙ names-t y nz }
