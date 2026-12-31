{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RepresentedSteenrodBasis where

-- Passing from an operation calculation to the induced map on
-- cohomology. The coordinates retain the represented operation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import AdamsTerms using (H)
open import SingleEMBasis using (K; module Window)
open import SteenrodOnClasses using (module AtClass)
import SteenrodRightOne as Words
import SteenrodTransport as Shift
open IsGroupHom

module At (n r : ℕ) (h : r < suc n) where
  private
    X = K n
    universal = ST.∣ idfun∙ X ∣₂
  module A = AtClass (K n) (suc n) universal
  d = n + r
  evaluation = A.act r d
  private
    chart = Window.chart n r h
    e = fst (fst chart)

    agrees : (z : fst (Words.V r)) → fst evaluation z ≡ fst e z
    agrees = Words.agreement {r = r} {W = H X (suc d)} evaluation (GroupEquiv→GroupHom (fst chart))
      (λ t → A.on-basis r d t ∙ sym (snd chart t))

  inverse : fst (H X (suc d)) → fst (Words.V r)
  inverse = invEq e

  abstract
    onto : (y : fst (H X (suc d))) → fst evaluation (inverse y) ≡ y
    onto y = agrees (inverse y) ∙ secEq e y

    mono : isInjective evaluation
    mono z p = sym (retEq e z) ∙ cong (invEq e)
      (sym (agrees z) ∙ p ∙ sym (pres1 (snd evaluation)) ∙ agrees _) ∙ retEq e _

  module Class {Y : Pointed₀} (f : Y →∙ K n) (x : fst (H Y (suc n))) (p : ST.∣ f ∣₂ ≡ x) where
    module B = AtClass Y (suc n) x
    g = coHomHom∙ {G = ℤ/2} (suc d) f
    op = B.act r d

    abstract
      formula : (v : fst (Words.V r)) → fst g (fst evaluation v) ≡ fst op v
      formula v = Shift.Along.natural f (suc n) universal r d refl v
        ∙ cong (λ z → fst (AtClass.act Y (suc n) z r d) v)
          (cong ST.∣_∣₂ (∘∙-idʳ f) ∙ p)

      full : isSurjective op → isSurjective g
      full u y = T.map (λ z → fst evaluation (fst z) , formula (fst z) ∙ snd z) (u y)

      realizes : isSurjective g → isSurjective op
      realizes u y = T.map (λ z → inverse (fst z) , sym (formula (inverse (fst z)))
        ∙ cong (fst g) (onto (fst z)) ∙ snd z) (u y)

      faithful : isInjective op → isInjective g
      faithful u y p = sym (onto y) ∙ cong (fst evaluation)
        (u (inverse y) (sym (formula (inverse y)) ∙ cong (fst g) (onto y) ∙ p))
        ∙ pres1 (snd evaluation)
