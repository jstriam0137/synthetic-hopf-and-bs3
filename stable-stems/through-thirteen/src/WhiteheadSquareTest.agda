{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadSquareTest where

-- Replace the homotopy question by a sufficient test on a fixed
-- space. The double counit lets one work two degrees below the
-- quotient class, without making any choices of desuspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import DoubleLoopColumn
import BinarySquare
import DoubleLoopGap
open import Cubical.Data.Nat.Order using (isProp≤)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import StableStems.ClassicalLow using (first-at-one)
open import SuspensionComposition using (raise)
open import LowProducts using (η)
open import TenSquareEta using (module Coextension; module Hopf)
open import SquareLifting using (H; unit; module Along)
import TwelfthUpper
import TwelfthStem

module Double (Y : Pointed₀) where
  Σ² : Pointed₀ → Pointed₀
  Σ² A = Susp∙ (typ (Susp∙ (typ A)))
  X = Σ² (Ω (Ω Y))
  module Source (A : Pointed₀) where
    i = ΩSuspAdjointIso {A = A} {B = Ω Y}
    j = ΩSuspAdjointIso {A = Susp∙ (typ A)} {B = Y}
    up : (A →∙ Ω (Ω Y)) → Σ² A →∙ Y
    up f = Iso.fun j (Iso.fun i f)
    down : (Σ² A →∙ Y) → A →∙ Ω (Ω Y)
    down f = Iso.inv i (Iso.inv j f)
    section : (f : Σ² A →∙ Y) → up (down f) ≡ f
    section f = cong (Iso.fun j) (Iso.sec i _) ∙ Iso.sec j f

  ε : X →∙ Y
  ε = Source.up (Ω (Ω Y)) (idfun∙ _)

  module At (A : Pointed₀) (f : Σ² A →∙ Y) where
    open Source A
    g = down f
    factor : Σ² A →∙ X
    factor = suspFun∙ (fst (suspFun∙ (fst g)))
    abstract
      triangle : ε ∘∙ factor ≡ f
      triangle = adjoint-precompose (Iso.fun ΩSuspAdjointIso (idfun∙ (Ω (Ω Y)))) (suspFun∙ (fst g))
        ∙ cong (Iso.fun j) (adjoint-precompose (idfun∙ (Ω (Ω Y))) g
          ∙ cong (Iso.fun i) (∘∙-idʳ g)) ∙ section f

module For {Y : Pointed₀} (f : S₊∙ 23 →∙ Y) where
  module C = Coextension f (Hopf.eta 21)
  module B = Double C.C
  module A = PointedArrow (Hopf.eta 22)
  q : B.X →∙ S₊∙ 24
  q = C.q ∘∙ B.ε
  Pullback = Σ[ x ∈ H 22 B.X ] SqRed⁺ 22 2 x ≡ coHomFun∙ 24 q unit
  Gap = (z : H 25 B.X) → z ≡ 0ₕ∙ 25

  private
    sq : Witness A.Cofiber 24 2 (22 , refl)
    sq = subst (Witness A.Cofiber 24 2) (isProp≤ _ _) (Hopf.witness 22)

    impossible : Gap → Pullback → C.Lift → ⊥
    impossible gap (x , two) (v , p) =
      Along.Over.impossible q x gap two F.factor (Hopf.eta 22)
        (∘∙-assoc C.q B.ε F.factor ∙ cong (C.q ∘∙_) F.triangle ∙ p)
        sq
      where module F = B.At (S₊∙ 23) v

  abstract
    obstruction : Gap → Pullback → ST.∣ f ∘∙ Hopf.eta 21 ∣₂ ≡ 1π' 24 → ⊥
    obstruction gap w z = T.rec isProp⊥ (impossible gap w) (C.coextend z)

open TwelfthUpper.Diagram using (module Twelve)
module Test = For Twelve.J.W.w
open Test using (Gap; Pullback)
private
  abstract
    align₅ : η 5 ≡ Hopf.eta 6
    align₅ = refl
    align₁₁ : η 11 ≡ Hopf.eta 12
    align₁₁ = cong (raise 8 7 6) align₅
    align₁₆ : η 16 ≡ Hopf.eta 17
    align₁₆ = cong (raise 14 13 5) align₁₁
    align₂₀ : η 20 ≡ Hopf.eta 21
    align₂₀ = cong (raise 19 18 4) align₁₆

abstract
  nonzero : Gap → Pullback → TwelfthStem.Bounds.Nonzero
  nonzero g h z = Test.obstruction g h (sym (cong (fst Twelve.Current.attaching)
    (first-at-one 20) ∙ cong ST.∣_∣₂ (cong (Twelve.J.W.w ∘∙_) align₂₀)) ∙ z)

-- Only a nonzero square is needed. The quotient class itself need
-- not be identified. If zero, take the zero preimage. Otherwise
-- the two-value theorem forces agreement with the given square.
module Detection (w : S₊∙ 23 →∙ S₊∙ 12) where
  module A = For w
  module L = DoubleLoopGap.Attachment w
  module R = DoubleLoopColumn.Attachment w
  X = L.X
  Target = BinarySquare.On.Target X

  abstract
    read : Target → T.∥ A.Pullback ∥₁
    read = BinarySquare.On.read X R.column (coHomFun∙ 24 A.q unit)

    rules-out : Target → ST.∣ w ∘∙ Hopf.eta 21 ∣₂ ≡ 1π' 24 → ⊥
    rules-out t p = T.rec isProp⊥ (λ v → A.obstruction L.gap v p) (read t)

module Whitehead = Detection Twelve.J.W.w
open Whitehead public using (X; Target)
abstract
  sufficient : Target → TwelfthStem.Bounds.Nonzero
  sufficient t z = T.rec isProp⊥ (λ v → nonzero Whitehead.L.gap v z) (Whitehead.read t)
