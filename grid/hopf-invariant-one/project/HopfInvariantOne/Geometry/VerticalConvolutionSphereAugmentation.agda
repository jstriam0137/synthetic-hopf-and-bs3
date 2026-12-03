{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.VerticalConvolutionSphereAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm; discreteℕ)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as First
import HopfInvariantOne.Geometry.FirstFiberSharpConnectivity as Sharp
import HopfInvariantOne.Geometry.SmashIntersectionNullity as Null
import HopfInvariantOne.Geometry.SmashSphereFirstRestriction as Left
import HopfInvariantOne.Geometry.SmashSphereSecondRestriction as Right
import HopfInvariantOne.Geometry.PointedPushoutNull as Extend
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.SmashSphereCoconeNullity as Test
import HopfInvariantOne.Geometry.PointedPushout as Push
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Orientation
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Equiv
open import HopfInvariantOne.Serre.SmashConnected using (smash-connected)

-- Raw staircase orientation, including its supplied pushout glue.
-- The rest of the two source towers does not enter the first stage.
module At (k t : ℕ) where
  N = 3 + k
  M = 3 + t
  B = N + M
  private
    module I = First.Initial (2 + k) using (module S)
    module J = First.Initial (2 + t) using (module S)
    module T = First.Initial ((2 + k) + M) using (zero-degree; other-degree)
    X = S₊∙ N
    Y = S₊∙ M
    F = I.S.next
    G = J.S.next
    Z = X ⋀∙ Y
    p = I.S.projection
    q = J.S.projection
    xs ys : ℕ → Pointed₀
    xs zero = X
    xs (suc _) = F
    ys zero = Y
    ys (suc _) = G
    f : (i : ℕ) → xs (suc i) →∙ xs i
    f zero = p
    f (suc _) = idfun∙ F
    g : (i : ℕ) → ys (suc i) →∙ ys i
    g zero = q
    g (suc _) = idfun∙ G
    grid = Grid.smashGrid xs ys f g
    module S = Stair.Construction grid using (Stair; step-cocone; module JoinNatural)
    module D = Down.Construction grid using (step)
    K = EM∙ ℤ/2 B
    a = p ⋀→∙ idfun∙ G
    b = idfun∙ (F ⋀∙ Y) ∘∙ (idfun∙ F ⋀→∙ q)
    module P = S.JoinNatural 0 0 0 using (post; rec-post)
    module E = Extend.Construction a b K using (null-from-arms)
    maps-set = Null.mapping-set ((2 + k) + M) (F ⋀∙ G) (smash-connected F G (2 + k) (2 + t) (Sharp.At.connected k) (Sharp.At.connected t))
    left-type : ℕ → Type₀
    left-type m = (v : Z →∙ EM∙ ℤ/2 m) → PT.∥ v ∘∙ (p ⋀→∙ idfun∙ Y) ≡ const∙ (F ⋀∙ Y) (EM∙ ℤ/2 m) ∥₁
    left-null : left-type B
    left-null = subst left-type (+-comm M N) (Left.At.smash-restriction (2 + k) M N)
  source = S.Stair 1 0 0
  step : source →∙ Z
  step = D.step 0 0 0
  private
    c : Push.Cocone a b Z
    c = S.step-cocone 0 0 0
    module Test′ = Test.At a b Z B c maps-set using (kill)
    abstract
      top : (x : coHomRed B ℤ/2 Z) → coHomFun∙ B step x ≡ 0ₕ∙ B
      top = Test′.kill (λ v → PT.map (λ r → cong (v ∘∙_) (∘∙-idʳ (idfun∙ X ⋀→∙ q)) ∙ r)
        (Right.At.right-restriction (2 + t) N M v)) left-null
  kills = Test.Sphere.Map.every (2 + k) M step top
  augmentation : ∀ d → isSurjective (Exact.Exact.quotient-pullback step ℤ/2 d)
  augmentation d = Exact.Exact.zero-restriction-surjective-quotient step ℤ/2 d (kills d)
