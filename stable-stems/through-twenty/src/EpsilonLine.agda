{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EpsilonLine where

-- The cone of η kills exactly the ησ line. In particular every
-- order-two lift of η has σ-composites detected faithfully on this line.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import MarkedProducts using (module SigmaEta)
open import LowProducts using (η; module Product; module StableRight)
open import ThreeByThree using (Period)
import ConeMarked as M
import EtaSigma
import EighthStem as Eight
import InvolutionScalar
open ST using (∣_∣₂)
open IsGroupHom

D = Stem.G 8 11
R = Stem.G 7 13
C = π'Gr 17 M.Cη₁₀
up = Stem.stabilize 8 11
abstract
  test : GroupHom D C
  test = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv up)) Eight.i₊

  pull : (x : fst (Stem.G 8 0)) → fst test (fst (fst up) x) ≡ fst Eight.i₊ x
  pull x = cong (fst Eight.i₊) (retEq (fst up) x)
by-η = π'∘∙Hom 28 (η 18)
module Bit = SigmaEta.Sphere 11
module S = Chart 239 R (seventh-stem 13)

private
  abstract
    since : {B : Group₀} (a : GroupHom R B) → isInKer a S.generator → (x : fst R) → isInKer a x
    since {B} a z x = let n = pos (fst (invEq (fst (seventh-stem 13)) x)) in
      cong (fst a) (sym (S.generates x)) ∙ homPresℤ· a S.generator n
        ∙ cong (n ℤ[ B ]·_) z ∙ rUnitℤ· B n

  module P = Product 8 10 M.η₁₀ EtaSigma.σ₁₁
  module Z = GroupStr (snd D)
  abstract
    base : fst by-η S.generator ≡ Bit.class
    base = cong (fst by-η) (seventh-stem-at-one 13) ∙ P.image EtaSigma.commute 11

abstract
  bit : fst by-η ∣ σ 13 ∣₂ ≡ Bit.class
  bit = P.image EtaSigma.commute 11

  vanishes : isInKer test Bit.class
  vanishes = pull Eight.ση ∙ EtaSigma.killed

  kills : (x : fst R) → isInKer test (fst by-η x)
  kills = since (compGroupHom by-η test) (cong (fst test) base ∙ vanishes)

module Along {X : Pointed₀} (f : S₊∙ 22 →∙ X) (p : Period 2 (π'Gr 21 X) ∣ f ∣₂) where
  G = π'Gr 28 X
  post = π'∘∙Hom 28 f
  private
    pre = StableRight.precompose 7 13 (σ 13) X
    abstract
      twice : Period 2 G (fst post S.generator)
      twice = cong (pos 2 ℤ[ G ]·_) (cong (fst post) (seventh-stem-at-one 13))
        ∙ sym (homPresℤ· pre ∣ f ∣₂ (pos 2)) ∙ cong (fst pre) p ∙ pres1 (snd pre)
    module V = InvolutionScalar.At.With {D} {G} Bit.class (fst post S.generator)
      Bit.nonzero Bit.twice twice

  abstract
    faithful : (x : fst R) → isInKer by-η x → isInKer post x
    faithful x q = let n = pos (fst (invEq (fst (seventh-stem 13)) x)) in
      cong (fst post) (sym (S.generates x)) ∙ homPresℤ· post S.generator n
        ∙ V.transfer n (cong (n ℤ[ D ]·_) (sym base) ∙ sym (homPresℤ· by-η S.generator n)
          ∙ cong (fst by-η) (S.generates x) ∙ q)
