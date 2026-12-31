{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSeventhProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (_·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (Period)
open IsGroupHom

-- Bilinearity on suspensions and the specified square imply
-- 2-torsion for every composite of two seventh-stem factors.
open import Cubical.Foundations.Equiv using (invEq)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.TorsionTransfer using (module Torsion)
open import MarkedSigmaSquare using (twice-σ²; marked-product)
open import StablePrecomposition using (module StableRight)
open ST using (∣_∣₂)

Stable = π'Gr 29 (S₊∙ 16)
private
  module A = Chart 239 (Stem.G 7 7) (seventh-stem 7)
  module B = Chart 239 (Stem.G 7 14) (seventh-stem 14)
  right = StableRight.precompose 7 14 (σ 14) (S₊∙ 16)
  double = Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 2

  abstract
    generator : isInKer (compGroupHom right double) A.generator
    generator = cong (fst double) (cong (fst right) (seventh-stem-at-one 7) ∙ marked-product) ∙ twice-σ²

    twice : (x : fst (Stem.G 7 7)) → Period 2 Stable (fst right x)
    twice x = let f = compGroupHom right double
                  n = pos (fst (invEq (fst (seventh-stem 7)) x)) in
      cong (fst f) (sym (A.generates x)) ∙ homPresℤ· f A.generator n
        ∙ cong (n ℤ[ Stable ]·_) generator ∙ rUnitℤ· Stable n

abstract
  product : (f : S₊∙ 23 →∙ S₊∙ 16) (x : π' 30 (S₊∙ 23)) →
    Period 2 Stable (fst (π'∘∙Hom 29 f) x)
  product f x = let h = compGroupHom (π'∘∙Hom 29 f) double
                    n = pos (fst (invEq (fst (seventh-stem 14)) x)) in
    cong (fst h) (sym (B.generates x)) ∙ homPresℤ· h B.generator n
      ∙ cong (n ℤ[ Stable ]·_) (cong (fst h) (seventh-stem-at-one 14) ∙ twice ∣ f ∣₂)
      ∙ rUnitℤ· Stable n
