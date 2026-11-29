{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.OrientedDiagonals where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; _and_; isSetBool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits

-- The eight oriented body diagonals and their actual rotation action.
Oriented : Type
Oriented = Diagonal × Bool

oriented-act : Rotation → Oriented → Oriented
oriented-act r (d , b) = diagonal-act r d , bool-eqb b (image-sign r d x-axis)

choose : Diagonal → Vertex → Oriented
choose d (j , b) = d , bool-eqb b (positive d j)

oriented-eqb : Oriented → Oriented → Bool
oriented-eqb (d , b) (e , c) = diagonal-eqb d e and bool-eqb b c

oriented-eqb-sound : (x y : Oriented) → oriented-eqb x y ≡ true → x ≡ y
oriented-eqb-sound (d , b) (e , c) h i =
  diagonal-eqb-sound d e (fst parts) i , bool-eqb-sound b c (snd parts) i
  where parts = both-true (diagonal-eqb d e) (bool-eqb b c) h

oriented-exhaustion : Exhaustion Oriented
oriented-exhaustion = product-exhaustion diagonal-exhaustion bool-exhaustion

oriented-unit : (x : Oriented) → oriented-act identity x ≡ x
oriented-unit ((true , true) , true) = refl
oriented-unit ((true , true) , false) = refl
oriented-unit ((true , false) , true) = refl
oriented-unit ((true , false) , false) = refl
oriented-unit ((false , true) , true) = refl
oriented-unit ((false , true) , false) = refl
oriented-unit ((false , false) , true) = refl
oriented-unit ((false , false) , false) = refl

abstract
  choose-equivariant : (r : Rotation) (d : Diagonal) (v : Vertex)
    → choose (diagonal-act r d) (act r v) ≡ oriented-act r (choose d v)
  choose-equivariant r d v = check-equality
    (product-exhaustion rotation-exhaustion
      (product-exhaustion diagonal-exhaustion (product-exhaustion (fin-exhaustion 3) bool-exhaustion)))
    oriented-eqb oriented-eqb-sound
    (λ { (r , d , v) → choose (diagonal-act r d) (act r v) })
    (λ { (r , d , v) → oriented-act r (choose d v) }) refl (r , d , v)


private
  choose-section : (x : Oriented) → choose (fst x) (x-axis , snd x) ≡ x
  choose-section (d , true) = refl
  choose-section (d , false) = refl

  product-on-choice : (r s : Rotation) (d : Diagonal) (v : Vertex)
    → oriented-act (compose r s) (choose d v)
    ≡ oriented-act r (oriented-act s (choose d v))
  product-on-choice r s d v =
    sym (choose-equivariant (compose r s) d v)
    ∙ cong₂ choose (diagonal-product r s d) (action-product r s v)
    ∙ choose-equivariant r (diagonal-act s d) (act s v)
    ∙ cong (oriented-act r) (choose-equivariant s d v)

abstract
  oriented-product : (r s : Rotation) (x : Oriented)
    → oriented-act (compose r s) x ≡ oriented-act r (oriented-act s x)
  oriented-product r s x =
    cong (oriented-act (compose r s)) (sym (choose-section x))
    ∙ product-on-choice r s (fst x) (x-axis , snd x)
    ∙ cong (λ w → oriented-act r (oriented-act s w)) (choose-section x)
