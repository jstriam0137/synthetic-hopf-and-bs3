{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenUpperSection where

-- Lift the stable 2-primary subgroup as a whole. The section
-- may depend on the bracket member, but the specified stable
-- coordinates are unchanged on projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import HigherBinary using (module Stem18)
open import DyadicPowers using (dyadic; natural)
open import CyclicDyadic using (module Powers)
open import ThreeByThree using (Period)
open import NuStarPrimary using (A; module P)
open import NuStarSuspension using (early; late)
open import NuStarUnstableDetection using (c; rise; project; value; pair; eight)
import EighteenBinary as B
import EighteenUpper
import EighteenEtaLift as E
import EighteenEtaReading as Eta
import SeventeenFiltrationLine as Line
import NuStarUnstable as U
import CyclicDyadicPair
import LiftDyadicPair
open IsGroupHom

module Base = Stem18.Sphere 0
Section = Σ[ f ∈ GroupHom A U.X ] ((u : fst A) → fst early (fst f u) ≡ fst Base.put u)

module With (x : fst U.X) (m : U.InBracket x)
    (y : fst U.X) (t : Period 2 U.X y) (q : fst rise y ≡ Eta.product) where
  private
    module L = LiftDyadicPair.Along 2 0 6 0 refl refl c B.comm project EighteenUpper.binary
      (value x) y (sym (Powers.read U.X 3 (value x)) ∙ eight x m)
      (sym (Powers.read U.X 1 y) ∙ t)
      (subst (λ z → CyclicDyadicPair.Independent A 2 0 (fst project (value x)) z)
        (sym (cong (fst P.binary) q)) (pair x m))
    f = L.section
    abstract
      hit : (u : fst A) → fst rise (fst f u) ≡ fst P.put u
      hit u = sym (P.read (fst rise v) T.∣ 4 , sym (natural rise 4 v)
        ∙ cong (fst rise) (L.primary u) ∙ pres1 (snd rise) ∣₁)
        ∙ cong (fst P.put) (L.right u)
        where
        v : fst U.X
        v = fst f u

      down : (u : fst A) → fst early (fst f u) ≡ fst Base.put u
      down u = sym (retEq late (fst early (fst f u))) ∙ cong (invEq late) (hit u)
        ∙ retEq late (fst Base.put u)

  section : Section
  section = f , down

abstract
  exists : T.∥ Section ∥₁
  exists = T.map2 (λ { (x , m) (y , t , e) → With.section x m y t e })
    U.member (E.lifts Line.generator)
