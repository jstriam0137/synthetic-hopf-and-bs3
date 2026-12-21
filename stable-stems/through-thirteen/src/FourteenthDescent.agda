{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthDescent where

-- All classes in the fourteenth stable stem desuspend to S⁹.
-- At S⁸ one more James coordinate is available, with target a
-- quotient of π₂₁(S¹⁵). In particular all doubles desuspend to S⁸.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compSurjective; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import SuspensionComposition using (iterate)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import HopfKernel.AttachmentKernel using (post-surjective)
import StemSeven.JamesStage as Stage
import JamesInvariant as J
import FourteenthLifts as L
import FourteenthCorrection as C
open IsGroupHom

Stable = Stem.G 14 0
A₈ = π'Gr 21 (S₊∙ 8)
A₉ = π'Gr 22 (S₊∙ 9)
module Nine = J.James 7 20 (2 , refl) (1 , refl)
module Ten = J.James 8 21 (4 , refl) (3 , refl)
E₈ = suspMapπ'Hom {A = S₊∙ 8} 21
rise = iterate 22 8 7
from-eight = iterate 21 7 8

abstract
  nine : isSurjective Nine.E
  nine x = Nine.exact x (isContr→isProp (fifth-stem 10) _ _)

  ten : isSurjective Ten.E
  ten x = Ten.exact x (isContr→isProp (fourth-stem 13) _ _)

  eleven : isSurjective (iterate 24 10 5)
  eleven x = T.rec T.squash₁ (λ { (v , t) → T.map
    (λ { (u , p) → u , cong (fst (iterate 26 12 3)) p ∙ t })
    (C.descend v) }) (L.through x)

  onto : isSurjective rise
  onto = compSurjective Nine.E (iterate 23 9 6) nine
    (compSurjective Ten.E (iterate 24 10 5) ten eleven)

module Eight where
  module M = Stage.At 6
  module R = M.InDegree 21
  F = π'Gr 20 M.Q.fib
  rim = π'∘∙Hom 20 M.rim
  read = R.equiv (0 , refl)
  δ = M.Q.B→fib 20
  H = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv read)) δ

  abstract
    onto-rim : isSurjective rim
    onto-rim = post-surjective 20 M.rim M.rim-connected

    period : (x : fst F) → pos 2 ℤ[ F ]· x ≡ 1π' 21
    period x = T.rec (S.squash₂ _ _) (λ { (y , p) →
      cong (pos 2 ℤ[ F ]·_) (sym p) ∙ sym (homPresℤ· rim y (pos 2))
      ∙ cong (fst rim) (Chart.period 1 _ (sixth-stem 7) y) ∙ pres1 (snd rim) }) (onto-rim x)

    exact : (x : fst A₉) → isInKer H x → isInIm E₈ x
    exact x p = T.map (λ { (y , t) → y ,
      sym (R.realize-bottom y) ∙ cong (fst R.realize) t ∙ secEq (fst read) x })
      (M.Q.Ker-B→fib⊂Im-A→B 20 (invEq (fst read) x) p)

    suspends : (x : fst A₈) → isInKer H (fst E₈ x)
    suspends x = M.Q.Im-A→B⊂Ker-B→fib 20 _ T.∣ x ,
      sym (retEq (fst read) _) ∙ cong (invEq (fst read)) (R.realize-bottom x) ∣₁

    twice : (x : fst A₉) → isInIm E₈ (pos 2 ℤ[ A₉ ]· x)
    twice x = exact _ (homPresℤ· H x (pos 2) ∙ period _)

abstract
  doubles : (x : fst Stable) → isInIm from-eight (pos 2 ℤ[ Stable ]· x)
  doubles x = T.rec T.squash₁ (λ { (y , t) → T.map (λ { (v , p) → v ,
    cong (fst rise) p ∙ homPresℤ· rise y (pos 2) ∙ cong (pos 2 ℤ[ Stable ]·_) t })
      (Eight.twice y) }) (onto x)
