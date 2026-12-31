{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CriticalSection where

-- Recover a canonical zero-invariant section from mere surjectivity
-- on a family of double suspensions. No choices of lifts are needed.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Data.Int using (ℤ; abs)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.CyclicCoordinateBound using (modulo)
import HopfInvariantSection
import EvenHopfSplitting as Split

module At {D A B : Group₀} (first : GroupHom D A)
  (H : GroupHom A ℤGroup) (E : GroupHom A B)
  (w : fst A) (absolute : abs (fst H w) ≡ 2)
  (parity : (a : fst A) → isInKer (compGroupHom H (modulo 1)) a)
  (dies : isInKer E w)
  (kernel : (a : fst A) → isInKer E a → T.∥ Σ[ k ∈ ℤ ] k ℤ[ A ]· w ≡ a ∥₁)
  (first-invariant : (x : fst D) → isInKer H (fst first x))
  (double : isSurjective (compGroupHom first E)) where

 private
   module Detect = HopfInvariantSection.Detect H E w
     (λ z → snotz (sym absolute ∙ cong abs z)) kernel
   include : GroupHom (kerGroup H) A
   include = fst , makeIsGroupHom (λ _ _ → refl)
   project = compGroupHom include E
   abstract
     inj : isInjective project
     inj (x , h) p = kerGroup≡ H (Detect.distinguishes x _
       h (IsGroupHom.pres1 (snd H)) (p ∙ sym (IsGroupHom.pres1 (snd E))))

     onto : isSurjective project
     onto y = T.map (λ { (v , t) → (fst first v , first-invariant v) , t })
       (double y)

   e : GroupEquiv (kerGroup H) B
   e = BijectionIsoToGroupEquiv (bijIso project inj onto)

 lift : GroupHom B A
 lift = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) include

 abstract
   section : (x : fst B) → fst E (fst lift x) ≡ x
   section = secEq (fst e)

   lift-zero : (x : fst B) → isInKer H (fst lift x)
   lift-zero x = snd (invEq (fst e) x)

 private
   module J = Split.Split H E w absolute parity dies kernel lift section lift-zero

 open J public using (half; twice-half; free; free-sign; free-H; free-E; unique;
   coordinates; free-point; section-point)
