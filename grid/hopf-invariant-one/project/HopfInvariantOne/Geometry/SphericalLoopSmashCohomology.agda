{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphericalLoopSmashCohomology where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (compEquiv; retEq)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
open import HopfInvariantOne.Geometry.EMModTwoRigidity using (EM-mod2-self-equivalence-identity)
import HopfInvariantOne.Geometry.SphereLoopSmashOrientation as Loop
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.EvaluationBilinearity as Bilinear
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as SphereMap
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Spheres

module At (p q : ℕ) where
  private
    module P = Loop.Sphere p
    module Q = Loop.Sphere q
    X = P.S ⋀∙ Q.S
    k = (2 + p) + q
    d = 2 + k
    module K = SphereMap.At {ℓ-zero} k
    module M = Pair.Universal P.S Q.S p q
    module E = Eval.Evaluation ℤ/2 k
    module L = Loop.At p q (EM∙ ℤ/2 d)
    module G = AbGroupStr (ℤ/2 .snd)
    one = M.universal P.fundamental Q.fundamental
    e = Eval.Coefficients.EM-homotopy-equivalence ℤ/2 k .fst
    H : Pointed₀
    H = coHomRed d ℤ/2 X , 0ₕ∙ d
    χ = compEquiv L.chart e
    loop-computes : (u : typ H) → E.evaluate u .fst one ≡ χ .fst u
    loop-computes = ST.elim (λ _ → isProp→isSet (G.is-set _ _)) λ u →
      cong (e .fst) (M.evaluates u P.fundamental Q.fundamental ∙ L.computes u)
    loop-test : H ≃∙ EM∙ ℤ/2 0
    loop-test = χ , sym (loop-computes _) ∙ Bilinear.Pairing.evaluation-zero k one
  module With (o : K.A ≃∙ X) where
    private
      α = K.cl (≃∙map o)
      ψ = compEquiv (Spheres.pull ℤ/2 d o .fst) (compEquiv (isoToEquiv (K.model (EM∙ ℤ/2 d))) e)
      sphere-computes : (u : typ H) → E.evaluate u .fst α ≡ ψ .fst u
      sphere-computes = ST.elim (λ _ → isProp→isSet (G.is-set _ _)) λ u →
        cong (e .fst) (K.natural u (≃∙map o))
      sphere-test : H ≃∙ EM∙ ℤ/2 0
      sphere-test = ψ , sym (sphere-computes _) ∙ Bilinear.Pairing.evaluation-zero k α
      rigid = EM-mod2-self-equivalence-identity 0 (compEquiv∙ (invEquiv∙ sphere-test) loop-test)
    -- Every orientation acts identically on these actual F₂ homotopy evaluations.
    agrees : (u : typ H) → E.evaluate u .fst one ≡ E.evaluate u .fst α
    agrees u = loop-computes u ∙ cong (χ .fst) (sym (retEq (sphere-test .fst) u))
      ∙ cong (λ h → h .fst (ψ .fst u)) rigid ∙ sym (sphere-computes u)
    module Test {A B : Pointed₀} (f : P.S →∙ A) (g : Q.S →∙ B) where
      private
        module V = Pair.Universal A B p q
        module PL = SphereMap.At {ℓ-zero} p
        module QL = SphereMap.At {ℓ-zero} q
        both = f ⋀→∙ g
        x = PL.cl f
        y = QL.cl g
        pair = V.universal x y
        square : πAbMap k both .fst one ≡ pair
        square = Pair.natural f g both (idfun∙ X) (idfun∙ (A ⋀∙ B)) (∘∙-idˡ both ∙ sym (∘∙-idʳ both)) p q P.fundamental Q.fundamental
          ∙ cong₂ V.universal (PL.natural f (idfun∙ P.S) ∙ cong PL.cl (∘∙-idˡ f))
                             (QL.natural g (idfun∙ Q.S) ∙ cong QL.cl (∘∙-idˡ g))
      on-representatives : (u : coHomRed d ℤ/2 (A ⋀∙ B)) → E.evaluate u .fst pair
        ≡ E.evaluate u .fst (K.cl (both ∘∙ ≃∙map o))
      on-representatives u = cong (E.evaluate u .fst) (sym square)
        ∙ sym (cong (λ h → h .fst one) (E.evaluate-natural both u))
        ∙ agrees (coHomFun∙ d both u) ∙ cong (λ h → h .fst α) (E.evaluate-natural both u)
        ∙ cong (E.evaluate u .fst) (K.natural both (≃∙map o))
