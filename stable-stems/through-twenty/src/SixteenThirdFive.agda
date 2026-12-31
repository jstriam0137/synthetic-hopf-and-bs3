{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenThirdFive where

-- The incidence-five pair lies just outside the immediate cone
-- range. Suspend the circle model twice before comparing that pair.
-- Evaluation and quaternionic splitting then return to π₁₉(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp; Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import DivisibleExtension using (quotient)
open import FourteenThirdCircle using (module On)
open import SixteenThirdFinite using (G; exponent)
open import StemSeven.TorsionTransfer using (inverse)
open import SuspendedComparison using (S²; twice)
import NineIncidence as Nine
import BoundedDivision
import DivisibleComparison
import SuspendedCircleReach
import FifthMooreColumns

private
  module Model (s : Nine.Model) where
    module J = On s using (module A₅; module A₉; module B₅; module Five; connected; read)
    open J.Five using (X; U; f; comparison; support; Supported; small; module A)
    module V = FifthMooreColumns.At A.g using (Y; bound; divide; reduced)
    module Read = SuspendedCircleReach.At 15 J.read J.connected using (Y; onto; read)
    D = Susp∙ (Susp (typ X))
    E = Read.Y
    h : D →∙ E
    h = S² f , refl

    abstract
      base : isConnected 5 (typ V.Y)
      base = isConnectedSubtr 5 2 (isConnectedSusp 6 (isConnectedSusp 5 support))

      high : isConnected 5 (typ E)
      high = isConnectedSubtr 5 1 (isConnectedSusp 5 (isConnectedSusp 4 J.A₉.next))

      middle : isConnected 4 (typ D)
      middle = isConnectedSubtr 4 2 (isConnectedSusp 5 (isConnectedSusp 4 J.A₅.next))

      conn : isConnectedFun 4 (fst h)
      conn = isConnectedFunCancel' (fst h) (λ _ → tt) 4 (isConnected→isConnectedFun 5 high)
        (isConnected→isConnectedFun 4 middle)

      stage : Divisible 5 (π'Gr 19 E)
      stage x = T.rec {A = Supported} T.squash₁ (λ { (q , a) →
        DivisibleComparison.Through.target 15 5 {A = V.Y} {X = D} {B = E} base middle
          (isConnectedSubtr 3 2 high) (S² q) (twice (pt X) q 5 a) h conn (twice (pt X) f 5 comparison)
          4 (inverse 5 4 4 3 refl) V.reduced V.bound V.divide x }) (J.B₅.retain 5 small)

      divide : Divisible 5 G
      divide = quotient 5 Read.read Read.onto stage

abstract
  divide : Divisible 5 G
  divide x = T.rec T.squash₁ (λ s → Model.divide s x) Nine.stages

  free : Free 5 G
  free x t = T.rec (S.squash₂ _ _) (λ { (d , k) → BoundedDivision.On.cancel 5 G divide d k x t }) exponent
