{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberSphereProductEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Coefficient
import HopfInvariantOne.Geometry.SphericalSmashProductEvaluation as Smash
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Eval
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.RelativeCohomologyEvaluation as Relative
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)

module At (i j : ℕ) (A B : Pointed₀) where
  p = 2 + i
  q = 2 + j
  t = i + q
  module P = Reps.At {ℓ-zero} i
  module Q = Reps.At {ℓ-zero} j
  module T = Reps.At {ℓ-zero} t
  M = A ⋀∙ B
  private
    module S = Smash.At p q {A} {B}
    module C = Coefficient.At p q
    module O = C.Oriented C.orientation
    module R = RingStr (ℤ/2Ring .snd)

  product : πAb i A .fst → πAb j B .fst → πAb t M .fst
  product x y = Iso.fun (T.model M) (S.product (Iso.inv (P.model A) x) (Iso.inv (Q.model B) y))

  computation : (f : P.A →∙ A) (g : Q.A →∙ B)
    → product (P.cl f) (Q.cl g) ≡ T.cl ((f ⋀→∙ g) ∘∙ ≃∙map C.orientation)
  computation f g = cong (Iso.fun (T.model M)) (cong₂ S.product (Iso.ret (P.model A) ST.∣ f ∣₂) (Iso.ret (Q.model B) ST.∣ g ∣₂))

  abstract
    on-classes : (u : coHomRed p ℤ/2 A) (v : coHomRed q ℤ/2 B)
      (x : πAb i A .fst) (y : πAb j B .fst)
      → E.Evaluation.evaluate ℤ/2 t (Cross.At.cross A B p q u v) .fst (product x y)
         ≡ E.Evaluation.evaluate ℤ/2 i u .fst x R.· E.Evaluation.evaluate ℤ/2 j v .fst y
    on-classes u v x y = PT.rec (AbGroupStr.is-set (ℤ/2 .snd) _ _) (λ { (f , path) →
      PT.rec (AbGroupStr.is-set (ℤ/2 .snd) _ _) (λ { (g , track) →
        cong (E.Evaluation.evaluate ℤ/2 t (Cross.At.cross A B p q u v) .fst)
          (sym (cong₂ product path track) ∙ computation f g)
        ∙ Eval.At.evaluate t ((f ⋀→∙ g) ∘∙ ≃∙map C.orientation) (Cross.At.cross A B p q u v)
        ∙ O.on-representatives f g u v
        ∙ cong₂ R._·_ (sym (Eval.At.evaluate i f u) ∙ cong (E.Evaluation.evaluate ℤ/2 i u .fst) path)
                      (sym (Eval.At.evaluate j g v) ∙ cong (E.Evaluation.evaluate ℤ/2 j v .fst) track) })
        (Q.representative B y) }) (P.representative A x)

module OnRelative {X U Y V : Pointed₀} (a : X →∙ U) (b : Y →∙ V) (i j : ℕ) where
  module A = Relative.Relative a
  module B = Relative.Relative b
  module Pair = At (suc i) (suc j) A.E.layer B.E.layer
  private module R = RingStr (ℤ/2Ring .snd)

  evaluate : (u : coHomRed (3 + i) ℤ/2 A.E.layer) (v : coHomRed (3 + j) ℤ/2 B.E.layer)
    (x : πAb i (fiber∙ A.E.fiber-inclusion) .fst) (y : πAb j (fiber∙ B.E.fiber-inclusion) .fst)
    → E.Evaluation.evaluate ℤ/2 Pair.t (Cross.At.cross A.E.layer B.E.layer (3 + i) (3 + j) u v) .fst
        (Pair.product (A.relative-to-layer i .fst x) (B.relative-to-layer j .fst y))
      ≡ E.Evaluation.evaluate ℤ/2 (suc i) u .fst (A.relative-to-layer i .fst x)
          R.· E.Evaluation.evaluate ℤ/2 (suc j) v .fst (B.relative-to-layer j .fst y)
  evaluate u v x y = Pair.on-classes u v (A.relative-to-layer i .fst x) (B.relative-to-layer j .fst y)

module Natural (i j : ℕ) {A B A′ B′ : Pointed₀} (f : A →∙ A′) (g : B →∙ B′) where
  private
    module U = At i j A B
    module V = At i j A′ B′
    module C = Coefficient.At U.p U.q
    o = ≃∙map C.orientation
    action = πAbMap U.t (f ⋀→∙ g) .fst
    l = πAbMap i f .fst
    r = πAbMap j g .fst

  abstract
    map : (x : πAb i A .fst) (y : πAb j B .fst)
      → action (U.product x y) ≡ V.product (l x) (r y)
    map x y = PT.rec (ST.squash₂ _ _) (λ { (a , ea) →
      PT.rec (ST.squash₂ _ _) (λ { (b , eb) →
        cong action (sym (cong₂ U.product ea eb) ∙ U.computation a b)
        ∙ U.T.natural (f ⋀→∙ g) ((a ⋀→∙ b) ∘∙ o)
        ∙ cong U.T.cl (sym (∘∙-assoc (f ⋀→∙ g) (a ⋀→∙ b) o)
          ∙ cong (_∘∙ o) (sym (⋀→∙-comp a f b g)))
        ∙ sym (V.computation (f ∘∙ a) (g ∘∙ b))
        ∙ cong₂ V.product (sym (U.P.natural f a) ∙ cong l ea) (sym (U.Q.natural g b) ∙ cong r eb) })
        (U.Q.representative B y) }) (U.P.representative A x)
