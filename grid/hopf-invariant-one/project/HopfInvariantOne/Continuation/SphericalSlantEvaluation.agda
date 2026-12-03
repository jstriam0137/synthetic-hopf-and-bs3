{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSlantEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-identity-point)
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Coeff
import HopfInvariantOne.Continuation.ReaderSphereCupFactor as Factor

module At (X Y : Pointed₀) (p q : ℕ) where
  private
    P = 2 + p
    Q = 2 + q
    s = p + Q
    D = P + Q
    module S = Reps.At {ℓ-zero} q using (A; cl; natural; model; representative)
    module M = Mixed.At p q X Y using (loop-product; degree)
    module MS = Mixed.At p q X S.A using (loop-product; on-classes)
    module U = Pair.Universal X S.A p q using (universal)
    module T = Pair.Universal X Y p q using (universal)
    module E (n : ℕ) = Eval.Evaluation ℤ/2 n using (evaluate; evaluate-natural)
    γ = S.cl (idfun∙ S.A)
    H = coHomRed D ℤ/2 (X ⋀∙ Y)
    G = coHomRed P ℤ/2 X
    module R = RingStr (ℤ/2Ring .snd)
    one : E.evaluate q (Gen.Top.generator Q) .fst γ ≡ R.1r
    one = Coeff.At.on-sphere q (Gen.Top.generator Q) ∙ Gen.Top.read-one Q

  module On (g : S.A →∙ Y) where
    private
      inc = idfun∙ X ⋀→∙ g
      source = X ⋀∙ S.A
      target = X ⋀∙ Y
      class-g : πAbMap q g .fst γ ≡ S.cl g
      class-g = S.natural g (idfun∙ S.A) ∙ cong S.cl (∘∙-idˡ g)
      natural : (x : πAb p X .fst) → πAbMap s inc .fst (MS.loop-product x γ) ≡ M.loop-product x (S.cl g)
      natural x = sym (substCommSlice (λ n → πAb n source .fst) (λ n → πAb n target .fst)
          (λ n → πAbMap n inc .fst) M.degree (U.universal x γ))
        ∙ cong (subst (λ n → πAb n target .fst) M.degree)
          (Pair.natural (idfun∙ X) g inc (idfun∙ source) (idfun∙ target)
            (∘∙-idˡ inc ∙ sym (∘∙-idʳ inc)) p q x γ
           ∙ cong₂ T.universal (map-identity-point p X x) class-g)
    coefficient : H → G
    coefficient = ST.map λ h → Factor.At.From.coefficient P Q X (h ∘∙ inc)
    abstract
      expansion : (u : H) → coHomFun∙ D inc u ≡ Cross.At.cross X S.A P Q (coefficient u) (Gen.Top.generator Q)
      expansion = ST.elim (λ _ → ST.isSetPathImplicit) λ h → cong ST.∣_∣₂ (Factor.At.From.factors P Q X (h ∘∙ inc))
      computes : (u : H) (x : πAb p X .fst) →
        E.evaluate s u .fst (M.loop-product x (S.cl g)) ≡ E.evaluate p (coefficient u) .fst x
      computes u x = cong (E.evaluate s u .fst) (sym (natural x))
        ∙ sym (cong (λ h → h .fst (MS.loop-product x γ)) (E.evaluate-natural s inc u))
        ∙ cong (λ z → E.evaluate s z .fst (MS.loop-product x γ)) (expansion u)
        ∙ MS.on-classes (coefficient u) (Gen.Top.generator Q) x γ
        ∙ cong (R._·_ (E.evaluate p (coefficient u) .fst x)) one ∙ R.·IdR _

  slant : H → πAb q Y .fst → G
  slant u y = ST.rec ST.squash₂ (λ g → On.coefficient g u) (Iso.inv (S.model Y) y)
  abstract
    evaluate : (u : H) (x : πAb p X .fst) (y : πAb q Y .fst) →
      E.evaluate s u .fst (M.loop-product x y) ≡ E.evaluate p (slant u y) .fst x
    evaluate u x y = PT.rec (AbGroupStr.is-set (ℤ/2 .snd) _ _) (λ { (g , e) →
      cong (λ z → E.evaluate s u .fst (M.loop-product x z)) (sym e) ∙ On.computes g u x
      ∙ cong (λ z → E.evaluate p z .fst x) (sym (cong (ST.rec ST.squash₂ (λ k → On.coefficient k u))
        (Iso.ret (S.model Y) ST.∣ g ∣₂)) ∙ cong (slant u) e) }) (S.representative Y y)
