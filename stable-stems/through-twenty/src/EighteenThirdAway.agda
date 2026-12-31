{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenThirdAway where

-- π₂₁(S³) has no torsion prime to 2, 3 and 5.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemSeven.TorsionTransfer using (Inverse; compose)
open import MooreUnitLayers using (module Pair)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import CircleSevenTransfer using (module Read)
import TenthCircleBounds
open TenthCircleBounds.TwentyOne using (G; cancel)
open import SeventhMooreGaps using (nineteen; twenty)
import CircleSevenTransfer
import TenIncidence as Ten
import NineIncidence as Nine
import FourteenCircleLayer as L

module At (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) where
  private
    module Model (s : Ten.Model) where
      open Ten.Model s
      module R = CircleSevenTransfer.At p u v w previous using (module In; module J)
      module A = L.Pair 14 (Nine.Model.a₁₈ previous) a₁₉ R.J.A₉.next using (B; connected; next)
      module B = Pair 14 9 (Nine.Model.a₁₈ previous) a₁₉ pointed
      U : Pointed₀
      U = A.B , B.f (pt R.J.Seven.U)
      abstract
        stage : Divisible p (π'Gr 19 U)
        stage = R.In.next 15 nineteen twenty {B = U} (B.f , refl) (isConnectedSubtr 3 1 A.next)
          (isConnectedFunSubtr 4 1 B.f A.connected) (B.unit p (compose {m = 2} {n = 5} u w))

        divide : Divisible p G
        divide = Read.surject 15 p U (Ten.On.read s) (Ten.On.connected s) stage

  abstract
    divide : Divisible p G
    divide x = T.rec T.squash₁ (λ s → Model.divide s x) Ten.stages

    free : Free p G
    free = cancel p divide
