{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesCoefficient where

open import Cubical.Foundations.Prelude
import StemSeven.JamesMixedCup as M
import StemSeven.JamesMixedDegree as Pair

private
  module JamesPairingUnit where
    open import Cubical.Foundations.Function
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int using (abs)
    import StemSeven.JamesPairing as X
    import StemSeven.JamesMixedBoundary as C
    import StemSeven.JamesBottomCover as K
    open import StemSeven.JamesInteger using (u)
    import Cubical.HITs.SetTruncation as ST

    open import StemSeven.JamesProductUnit using (module Along)

    -- The pair evaluates to a unit since a homomorphism sends its value
    -- on the spherical cover to the cross generator of the product.
    abstract
      pairing-unit : (h : M.Trivialization) (ext : M.Extension h) →
        abs (fst (Pair.pairing (fst ext)) u) ≡ 1
      pairing-unit h ext = cong abs (Pair.evaluate-map (fst ext) K.spherical-cover)
        ∙ Along.cross-unit X.coordinates (C.deloop (fst (fst ext) ∘ fst K.spherical-cover))
          (Iso.inv ST.PathIdTrunc₀Iso (X.product h ext))

-- The numerical coefficient of the actual third attaching map is
-- determined up to orientation, without any uniqueness assumption.
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·)
import Cubical.Data.Nat as N
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·ℤ)
open import StemSeven.JamesInteger hiding (exact)
open import StemSeven.JamesKernel using (Lifts)
import StemSeven.JamesAttaching as Att
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (Third; AtOne; EtaOnto)
open JamesPairingUnit using (pairing-unit)
open import StemSeven.JamesExplicitThree using (test)

open import Cubical.Algebra.Group.Base using (Group₀)

module Arithmetic (V : Group₀) (e : GroupEquiv V ℤGroup) (a : fst V)
  (norm : fst (fst e) a ≡ pos 1) where
  private
    express : (c : fst V) → fst (fst e) c ℤ[ V ]· a ≡ c
    express c = sym (retEq (fst e) _)
      ∙ cong (invEq (fst e)) (homPresℤ· (GroupEquiv→GroupHom e) a z
        ∙ cong (z ℤ[ ℤGroup ]·_) norm ∙ rUnitℤ·ℤ z)
      ∙ retEq (fst e) c
      where
      z : ℤ
      z = fst (fst e) c
  abstract
    magnitude : (pair : GroupHom V ℤGroup) (c : fst V)
      → abs (fst pair a) ≡ 1 → abs (fst pair c) ≡ 3 → abs (fst (fst e) c) ≡ 3
    magnitude pair c unit three = sym (N.·-identityʳ (abs z))
      ∙ cong (abs z N.·_) (sym unit) ∙ sym (abs· z (fst pair a))
      ∙ cong abs (ℤ·≡· z (fst pair a) ∙ sym (homPresℤ· pair a z) ∙ cong (fst pair) (express c))
      ∙ three
      where
      z : ℤ
      z = fst (fst e) c

abstract
  absolute : (x : Lifts) → abs (fst number (fst x)) ≡ 3
  absolute x = PT.rec (N.isSetℕ _ _) (λ { (h , ext) →
    Arithmetic.magnitude U degree u normalized (Pair.pairing (fst ext)) (fst axis (fst x))
      (pairing-unit h ext) (test x h ext) }) M.relative-mixed-map

module On (q : Map) (s : Chart q) (e : Third) (one : AtOne q e) (onto : EtaOnto) where
  module A = Att.On q s e one onto
  exact : abs A.coefficient ≡ 3
  exact = absolute A.point
