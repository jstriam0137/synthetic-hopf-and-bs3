{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaEpsilon where

-- Transport iε = 2Vν through the eight suspensions from S¹⁰ to S¹⁸.
-- The two-cell square tests and a representative of the comparison
-- are available together, without choosing a global coextension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.DegreeTwoSquareDetection using (doubling)
open import SuspendedClasses using (up∙; compose; pointed)
open import SuspensionComposition using (raise; module Along)
open import EpsilonBracket using (Representative)
import Epsilon
import EighthStem as Eight
import ConeMarked as M
import LiftTransport
open import JoinInterchange using (normalize-many)
open import HopfProducts using (module Suspensions)
import NuBar
open NuBar.Detection using (module E; module W)
import CayleyDicksonPointedProjection as Hopf
import StemThree.SphereThomSqFour as Thom

private
  module N = Suspensions 3 Hopf.projection-pointed
  module Q = Hopf.Q.Hopf.Uniform
  module V = N.S.Square 4 4 ≤-refl (Thom.Family.witness Q.family Q.northChart Q.totalEquiv)


private module L = LiftTransport.At M.η₁₀ M.ν₁₂ M.ν₁₅
open L public using (η₁₈; ν₂₀; h; Cη₁₈; i; q)

b₁ : 2 ≤ 18
b₁ = W.bound 16
b₂ : 4 ≤ 20
b₂ = V.bound 16
b₃ : 4 ≤ 24
b₃ = V.bound 20

abstract
  first : Witness Cη₁₈ 18 2 b₁
  first = subst (λ u → Witness (PointedArrow.Cofiber u) 18 2 b₁) (cong (Along.ordinary 10 9 8) (E.agrees 7) ∙ L.agrees) (W.persists 16)

  second : (v : S₊∙ 23 →∙ Cη₁₈) → q ∘∙ v ≡ ν₂₀ →
    Witness (PointedArrow.Cofiber (q ∘∙ v)) 20 4 b₂
  second v p = subst (λ u → Witness (PointedArrow.Cofiber u) 20 4 b₂)
    (cong (Along.ordinary 14 11 8) (N.agrees 7) ∙ normalize-many 14 11 8 M.ν₁₂ ∙ sym p) (V.persists 16)

  third : Witness (PointedArrow.Cofiber (suspMap 25 h)) 24 4 b₃
  third = subst (λ u → Witness (PointedArrow.Cofiber u) 24 4 b₃)
    (cong (Along.ordinary 17 14 9) (N.agrees 10) ∙ normalize-many 17 14 9 M.ν₁₅) (V.persists 20)

private
  abstract
    base : (w : Representative) (v : S₊∙ 15 →∙ M.Cη₁₀) (p : M.q ∘∙ v ≡ M.ν₁₂) →
      ∣ L.j ∘∙ fst w ∣₂ ≡ pos 2 ℤ[ π'Gr 17 M.Cη₁₀ ]· ∣ v ∘∙ M.ν₁₅ ∣₂
    base w v p = cong (fst Eight.i₊) (snd w) ∙ Epsilon.detect
      ∙ cong (pos 2 ℤ[ π'Gr 17 M.Cη₁₀ ]·_) (cong (ST.map (_∘∙ M.ν₁₅)) (Eight.Cone.computes v p))

abstract
  comparison : (w : Representative) →
    PT.∥ Σ[ v ∈ (S₊∙ 23 →∙ Cη₁₈) ] (q ∘∙ v ≡ ν₂₀) ×
      (i ∘∙ raise 17 9 8 (fst w) ≡ (v ∘∙ h) ∘∙ doubling 25) ∥₁
  comparison w = PT.rec PT.squash₁ (λ { (v , p) →
    L.With.comparison (fst w) v p (base w v p) }) M.lifts
