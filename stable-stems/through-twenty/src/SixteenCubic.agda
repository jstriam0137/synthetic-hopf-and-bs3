{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenCubic where

-- The sixteenth stable stem has no 3-primary part. The same
-- argument supplies each odd-dimensional sphere from S⁵ onwards.

open import Cubical.Foundations.Prelude
open import StemSeven.TorsionTransfer using (inverse)

private module SixteenNinth where
  -- The two comparison squares after S⁷ preserve the vanishing at three.
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import ThreeByThree using (Period)
  open import RelativeMultiple using (Killed)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StableStems.ClassicalLow using (first)
  open import StableSecond using (second-stem)
  open import MultipleLift using (Divides; module By)
  open import ChosenCharts using (C; K; P; module All)
  open import RimProjection using (complete)
  open import PeriodCharts using (along; both; period)
  open import BS3OctonionicProjection using (projection)
  open import EighthClassification using (eighth-stem)
  open import FifteenNinth using (correction)
  import EighthTernaryComparison as V
  import EightLetterComparison as J
  import CyclicMooreComparison as Moore
  import CofibrePowers as B
  import OctonionicSplitting as Oct
  import TorsionLifts
  import PrimarySummand
  import SixteenSeventh as X
  open IsGroupHom using (pres1)

  private
    open Moore using (M) renaming (module P to P₀)
    module Cone = B.Cone 23 22 3 refl P₀.degree (isConnectedSubtr 4 19 (sphereConnected 22))
      (sphereConnected 22) (isConnectedSubtr 2 21 Moore.connected) using (quotient)

    abstract
      four : Killed 4 (π'Gr 23 M)
      four = Cone.quotient 2 2
        (B.based 23 2 {X = S₊∙ 22} (isConnectedSubtr 2 21 (sphereConnected 22))
          (Chart.period 1 _ (second-stem 18)))
        (B.based 23 2 {X = S₊∙ 23} (isConnectedSubtr 2 22 (sphereConnected 23))
          (Chart.period 1 _ (first 20))) (pt M)

  G = π'Gr 24 (S₊∙ 9)
  Y = π'Gr 23 (S₊∙ 8)
  step = suspMapπ'Hom {A = S₊∙ 7} 22
  E² = compGroupHom step V.next

  private
    module A = All complete using (nine)
    module O = GroupStr (snd Y)
    module R = By 3 using (compose)

    abstract
      klein : Killed 2 K
      klein = both {C 2} {C 2} 2 (period 1 1) (period 1 1)

      cube : Killed 2 P
      cube = both {C 2} {K} 2 (period 1 1) klein

      tail : (x : fst X.G) → fst (fst (Oct.splitting 22)) (1π' 24 , x) ≡ fst step x
      tail x = Oct.formula 22 _ x ∙ cong (O._· fst step x)
        (pres1 (snd (π'∘∙Hom 23 projection))) ∙ O.·IdL _

  abstract
    entrance : Divides 3 step
    entrance = PrimarySummand.At.along 3 {π'Gr 23 (S₊∙ 15)} {X.G} 2
      (inverse 3 2 2 1 refl) (along 2 (A.nine 4) cube) (Oct.splitting 22) step tail

    next : Divides 3 V.next
    next b c r = T.rec T.squash₁ (λ { (h , p) → V.On.At.square h p four (correction h p)
      (along 2 (eighth-stem 7) klein) (along 2 (A.nine 6) cube) b c r }) J.extension

    square : Divides 3 E²
    square = R.compose step V.next entrance next

    vanishes : (x : fst G) → Period 3 G x → x ≡ 1π' 25
    vanishes x t = T.rec (S.squash₂ _ _) (λ { (y , p , q) → sym q
      ∙ cong (fst E²) (X.vanishes y p) ∙ pres1 (snd E²) })
      (TorsionLifts.lift E² 3 square x t)

open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import PrimaryVanishing using (Free; module At)
open import StableStems.Range using (module Stem)
import OddGraph16 as O
import SixteenFifth as F
import SixteenSeventh as S

module R = Stem 16 using (G; stabilize; step)
G = R.G 0
private
  module A = At 3 using (along; powers; via)
  half = inverse 3 2 2 1 refl

abstract
  five : Free 3 (π'Gr 20 (S₊∙ 5))
  five = F.vanishes

  seven : Free 3 (π'Gr 22 (S₊∙ 7))
  seven = S.vanishes

  nine : Free 3 (π'Gr 24 (S₊∙ 9))
  nine = SixteenNinth.vanishes

  eleven : Free 3 (π'Gr 26 (S₊∙ 11))
  eleven = A.along (O.E² 6) (O.From9.lift 3 half) nine

  thirteen : Free 3 (π'Gr 28 (S₊∙ 13))
  thirteen = A.along (O.E² 8) (O.From11.lift 3 half) eleven

  fifteen : Free 3 (π'Gr 30 (S₊∙ 15))
  fifteen = A.along (O.E² 10) (O.From13.lift 3 half) thirteen

  seventeen : Free 3 (π'Gr 32 (S₊∙ 17))
  seventeen = A.along (O.E² 12) (O.From15.lift 3 half) fifteen

  nineteen : Free 3 (π'Gr 34 (S₊∙ 19))
  nineteen = A.along (O.E² 14) (O.From17.lift 3 half) seventeen

  vanishes : Free 3 G
  vanishes = A.via (invGroupEquiv (R.step 0)) nineteen

  power : (n : ℕ) → Free (3 ^ n) G
  power = A.powers vanishes

  stable : (k : ℕ) → Free 3 (R.G k)
  stable k = A.via (R.stabilize k) vanishes
