{-# OPTIONS --safe --cubical --guardedness #-}
module OrderTwoThirdImage where

-- Any homomorphism from a cyclic group of order 24 to a group
-- of exponent two annihilates all involutions.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)

module Given {H Y : Group₀} (e : GroupEquiv (ℤGroup/ 24) H) where
  module A = GroupStr (snd H)
  module B = GroupStr (snd Y)
  module C = Chart 23 H e

  abstract
    vanishes : ((x : fst Y) → x B.· x ≡ B.1g) → (h : GroupHom H Y) →
      (x : fst H) → pos 2 ℤ[ H ]· x ≡ A.1g → fst h x ≡ B.1g
    vanishes two h x p = let w = C.divide 1 12 refl x p in
      cong (fst h) (sym (snd w)) ∙ homPresℤ· h (fst w) (pos 12) ∙ twelve (fst h (fst w))
      where
      twelve : (y : fst Y) → pos 12 ℤ[ Y ]· y ≡ B.1g
      twelve y = multiply Y y 6 2
        ∙ cong (pos 6 ℤ[ Y ]·_) (cong (y B.·_) (B.·IdR y) ∙ two y)
        ∙ rUnitℤ· Y (pos 6)
