{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenThirdPrimes where

-- Divisibility in π₂₀(S³) away from 2 and 3. Keep the Moore
-- pair of incidence seven away from 5, and use the twice-suspended
-- pair of incidence five at 5. The last two cells are treated
-- together by the mod-five obstruction in TenthCircleImage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp; Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StemSeven.TorsionTransfer using (Inverse; inverse; compose)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import MarkedSixth using (sixth-stem)
open import PrimeCofibreTransfer using (Comparison)
open import PrimeTransfer using (Reduced)
open import MooreUnitLayers using (Trivial)
open import RelativeMultiple using (Divisible; Killed)
open import FourteenThirdCircle using (module On)
open import TenthCircleImage using (G)
open import SuspendedComparison using (S²; twice)
open import PeriodCharts using (along; both; period; times)
open import ChosenCharts using (C; _⊕_)
open import PrimaryHeight using (cancel)
open import TenthUnstable using (twenty-one-eleven)
import NineIncidence as Nine
import MooreCyclic
import DivisibleComparison
import FifthMooreColumns
import TenthCircleImage as Top

private
  module Seven = MooreCyclic.Model 11 7
  module Upper = Seven.At 15 (7 , refl) (6 , refl) (7 , refl) (6 , refl) using (G; b; cover)
  module Lower = Seven.At 16 (6 , refl) (5 , refl) (6 , refl) (5 , refl) using (F; G; b; cover; kill)

  abstract
    eighteen : isContr (fst Upper.G)
    eighteen = 1π' 18 , λ x → T.rec (S.squash₂ _ _) (λ { (v , t) →
       sym (IsGroupHom.pres1 (snd Upper.b)) ∙ cong (fst Upper.b) (isContr→isProp (fifth-stem 6) _ v) ∙ t })
       (Upper.cover 1 (inverse 7 1 1 0 refl) (λ _ → isContr→isProp (fourth-stem 7) _ _) x)

    seven : (x : fst Lower.F) → pos 7 ℤ[ Lower.F ]· x ≡ x
    seven x = sym (GroupStr.·IdR (snd Lower.F) _) ∙ snd (inverse 2 7 1 3 refl) Lower.F x
      (Chart.period 1 _ (sixth-stem 5) x)

    nineteen : isContr (fst Lower.G)
    nineteen = 1π' 19 , λ x → T.rec (S.squash₂ _ _) (λ { (v , t) →
      sym (Lower.kill v) ∙ cong (fst Lower.b) (seven v) ∙ t })
      (Lower.cover 1 (inverse 7 1 1 0 refl) (λ _ → isContr→isProp (fifth-stem 6) _ _) x)

    six : Killed 6 (π'Gr 20 (S₊∙ 11))
    six = along 6 twenty-one-eleven
      (both {C 2} {C 2 ⊕ C 3} 6 (period 1 3) (both {C 2} {C 3} 6 (period 1 3) (period 2 2)))

module Away (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) where
  private
    module Model (s : Nine.Model) where
      module J = On s
        using (module At; module A₆; module A₇; module A₉; module B₅; module B₆; module B₇; module Seven)
      open J.Seven using (X; U; f; conn; support)
      Supported = Σ[ q ∈ (typ X → typ Seven.Y) ] Comparison p q

      abstract
        small : Trivial p J.A₆.B
        small = J.B₆.erase p (compose {m = 2} {n = 3} u v) (J.B₅.erase p w
          (J.At.first p u v (compose {m = 2} {n = 2} u u)))

        change : Comparison p f
        change = J.At.last p (compose {m = 2} {n = 4} u (compose {m = 2} {n = 2} u u))
          (compose {m = 3} {n = 3} v v)

        stage : Divisible p (π'Gr 18 U)
        stage x = T.rec {A = Supported} T.squash₁ (λ { (q , a) →
          DivisibleComparison.From.target 14 p {A = Seven.Y} {X = X} {B = U}
            support J.A₇.next (isConnectedSubtr 3 1 J.A₉.next) q a
            (f , refl) conn change eighteen nineteen x }) (J.B₇.retain p small)

  abstract
    divide : Divisible p G
    divide x = T.rec T.squash₁ (λ s → Top.On.direct s p u (Model.stage s) x) Nine.stages

private
  module Five (s : Nine.Model) where
    module J = On s using (module A₅; module A₉; module B₅; module Five)
    open J.Five using (X; U; f; comparison; support; Supported; small; module A)
    module V = FifthMooreColumns.At A.g using (D; R; Y; four; twelve)
    D = Susp∙ (Susp (typ X))
    E = Top.On.Y s
    h : D →∙ E
    h = S² f , refl

    abstract
      twelve : Killed 12 V.R
      twelve = V.twelve six

      reduced : Reduced 5 V.D
      reduced x t = cancel {V.D} 5 4 (inverse 5 4 4 3 refl) _ t (V.four _)

      divide : Divisible 5 V.R
      divide x = T.∣ pos 5 ℤ[ V.R ]· x , snd (inverse 12 5 5 2 refl) V.R x (twelve x) ∣₁

      base : isConnected 5 (typ V.Y)
      base = isConnectedSubtr 5 2 (isConnectedSusp 6 (isConnectedSusp 5 support))

      high : isConnected 5 (typ E)
      high = isConnectedSubtr 5 1 (isConnectedSusp 5 (isConnectedSusp 4 J.A₉.next))

      middle : isConnected 4 (typ D)
      middle = isConnectedSubtr 4 2 (isConnectedSusp 5 (isConnectedSusp 4 J.A₅.next))

      conn : isConnectedFun 4 (fst h)
      conn = isConnectedFunCancel' (fst h) (λ _ → tt) 4 (isConnected→isConnectedFun 5 high)
        (isConnected→isConnectedFun 4 middle)

      stage : Divisible 5 (π'Gr 20 E)
      stage x = T.rec {A = Supported} T.squash₁ (λ { (q , a) →
        DivisibleComparison.Through.target 16 5 {A = V.Y} {X = D} {B = E} base middle
          (isConnectedSubtr 3 2 high) (S² q) (twice (pt X) q 5 a) h conn (twice (pt X) f 5 comparison)
          12 (inverse 5 12 3 7 refl) reduced (times {A = V.R} 5 12 twelve) divide x }) (J.B₅.retain 5 small)

abstract
  five : Divisible 5 G
  five x = T.rec T.squash₁ (λ s → Top.On.suspended s 5 (inverse 5 2 3 1 refl) (Five.stage s) x) Nine.stages
