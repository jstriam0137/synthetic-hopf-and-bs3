{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CohomologyLayerComplex where

-- Actual degree-shifted cofiber layer differentials, their geometric
-- pullback formula, and the exactness argument which forces the next
-- layer-to-stage map to be surjective.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.Susp.Base using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Basic
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.LayerDifferentialCompatibility as Geometry

private
  variable
    ℓ : Level

module Differential {A B C : Pointed ℓ} (f : A →∙ B) (g : B →∙ C)
  (G : AbGroup ℓ) (d : ℕ) where
  module F = PointedArrow f
  module Q = PointedArrow g
  module S = LES.Suspension G d
  module L = LES.Sequence g G d
  module E = Basic.Exact f G d
  module H = Basic.Functor G (suc d)
  module Geometric = Geometry.Differential f g

  differential : AbGroupHom (coHomRedGr d G F.Cofiber) (coHomRedGr (suc d) G Q.Cofiber)
  differential = compGroupHom E.quotient-pullback L.connecting

  geometric-pullback : AbGroupHom (coHomRedGr d G F.Cofiber) (coHomRedGr (suc d) G Q.Cofiber)
  geometric-pullback = compGroupHom S.up (coHomHom∙ (suc d) Geometric.layer-differential)

  differential-is-layer-pullback : differential ≡ geometric-pullback
  differential-is-layer-pullback = GroupHom≡ (funExt λ x →
    cong (L.T.connecting-pullback .fst) (sym (S.up-natural F.quotient x))
    ∙ H.compose (connecting∙ (g .fst)) (suspFun∙ (F.quotient .fst)) (S.up .fst x))

  augmentation-zero : (x : coHomRed d G F.Cofiber)
    → L.E⁺.quotient-pullback .fst (differential .fst x) ≡ 0ₕ∙ (suc d)
  augmentation-zero x = L.quotient-connecting-zero (E.quotient-pullback .fst x)

  -- A helper used below only with the displayed actual geometric maps.
  onto-from-exact : {K : AbGroup ℓ}
    (outgoing : AbGroupHom (coHomRedGr (suc d) G Q.Cofiber) K)
    (cycles : (x : coHomRed d G B)
      → isInKer outgoing (L.connecting .fst x))
    (exact : (z : coHomRed (suc d) G Q.Cofiber)
      → isInKer outgoing z → isInIm differential z)
    → isSurjective L.E.quotient-pullback → isSurjective E.quotient-pullback
  onto-from-exact outgoing cycles exact previous-onto x = PT.map
    (λ { (y , equal) → y , isInjective→isMono L.connecting
      (L.connecting-injective-if-quotient-surjective previous-onto) equal })
    (exact (L.connecting .fst x) (cycles x))

  onto-from-augmentation-exact :
    ((z : coHomRed (suc d) G Q.Cofiber)
      → isInKer L.E⁺.quotient-pullback z → isInIm differential z)
    → isSurjective L.E.quotient-pullback → isSurjective E.quotient-pullback
  onto-from-augmentation-exact = onto-from-exact L.E⁺.quotient-pullback L.quotient-connecting-zero

module Consecutive {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : B →∙ C) (h : C →∙ D) (G : AbGroup ℓ) (d : ℕ) where
  module First where
    module F = PointedArrow f
    module Q = PointedArrow g
    module L where
      open LES.Sequence g G d public using (connecting; quotient-connecting-zero)
      module E = Basic.Exact g G d using (quotient-pullback)
    module E = Basic.Exact f G d using (quotient-pullback)
    open Differential f g G d public using (differential; onto-from-exact)
  module Next where
    module F = PointedArrow g
    module Q = PointedArrow h
    module L = LES.Sequence h G (suc d) using (connecting)
    open Differential g h G (suc d) public using (differential)

  next-kills-connecting : (x : coHomRed d G B)
    → isInKer Next.differential (First.L.connecting .fst x)
  next-kills-connecting x =
    cong (Next.L.connecting .fst) (First.L.quotient-connecting-zero x)
    ∙ IsGroupHom.pres1 (Next.L.connecting .snd)

  differential-square-zero : (x : coHomRed d G First.F.Cofiber)
    → Next.differential .fst (First.differential .fst x) ≡ 0ₕ∙ (suc (suc d))
  differential-square-zero x = next-kills-connecting (First.E.quotient-pullback .fst x)

  onto-from-layer-exact :
    ((z : coHomRed (suc d) G First.Q.Cofiber)
      → isInKer Next.differential z → isInIm First.differential z)
    → isSurjective First.L.E.quotient-pullback → isSurjective First.E.quotient-pullback
  onto-from-layer-exact = First.onto-from-exact Next.differential next-kills-connecting
