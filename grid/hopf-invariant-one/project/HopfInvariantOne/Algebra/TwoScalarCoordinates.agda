{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.TwoScalarCoordinates where

-- Two F₂-valued linear functions with identity evaluation matrix
-- distinguish every scalar combination of the selected elements.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.AugmentedTensorContraction as A

module Construction (H : AbGroup ℓ-zero) (f g : AbGroupHom H A.Scalars)
  (x y : H .fst) (fx : f .fst x ≡ true) (fy : f .fst y ≡ false)
  (gx : g .fst x ≡ false) (gy : g .fst y ≡ true) where
  private module G = AbGroupStr (H .snd)
  coordinates : H .fst → Bool × Bool
  coordinates z = f .fst z , g .fst z
  combination : Bool × Bool → H .fst
  combination (false , false) = G.0g
  combination (true , false) = x
  combination (false , true) = y
  combination (true , true) = x G.+ y
  recovers : (p : Bool × Bool) → coordinates (combination p) ≡ p
  recovers (false , false) = cong₂ _,_ (IsGroupHom.pres1 (f .snd)) (IsGroupHom.pres1 (g .snd))
  recovers (true , false) = cong₂ _,_ fx gx
  recovers (false , true) = cong₂ _,_ fy gy
  recovers (true , true) = cong₂ _,_
    (IsGroupHom.pres· (f .snd) x y ∙ cong₂ (AbGroupStr._+_ (A.Scalars .snd)) fx fy)
    (IsGroupHom.pres· (g .snd) x y ∙ cong₂ (AbGroupStr._+_ (A.Scalars .snd)) gx gy)
  independent : (p q : Bool × Bool) → combination p ≡ combination q → p ≡ q
  independent p q equal = sym (recovers p) ∙ cong coordinates equal ∙ recovers q
  zero-test : (p : Bool × Bool) → combination p ≡ G.0g → p ≡ (false , false)
  zero-test p = independent p (false , false)
