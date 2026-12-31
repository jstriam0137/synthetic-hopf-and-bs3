{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenRhoLift where

-- The involution 16ρ₂ admits a lift of period two on S⁵.

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.Base using (1π')
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import DyadicScale using (doubles)

private module FifteenFifthDescent where
  -- Every eightfold multiple of a class killed by 16 on S¹¹
  -- lifts to an involution on S⁵. The three descents cost factors
  -- 2, 2 and 30. The excess factor 15 fixes the resulting involution.
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
  open import ThreeByThree using (send; Period)
  open import PeriodCharts using (both; period) renaming (along to transport-period)
  open import ChosenCharts using (C; _⊕_)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import DyadicPowers using (dyadic)
  open import FifteenSixExact using (A₅; A₆; Y; E₅; H; module On)
  open import FifteenSixLift using (A₇; E₆)
  open import FifteenFifthMono using (injective)
  open import FiveDouble using (division)
  open import FifteenNineDescent using (B₁₁)
  open import FifteenOctonionCoordinates using (D)
  open import FifteenMiddleDifferential using (rise; module At)
  open import TenthUnstable using (twenty-one-eleven)
  import FifteenSixIntegral
  import FifteenSixLift
  import FifteenSevenLower as Lower
  import FifteenThroughSeven
  import SixJames
  import NineSeparation

  up = compGroupHom E₅ (compGroupHom E₆ rise)

  private
    module K = At NineSeparation.live FifteenThroughSeven.injective using (low; reduce)
    module A = GroupStr (snd B₁₁)
    module B = GroupStr (snd A₇)
    pre = compGroupHom E₆ rise

    abstract
      six : (y : fst Y) → Period 6 Y y
      six = transport-period 6 twenty-one-eleven
        (both {C 2} {C 2 ⊕ C 3} 6 (period 1 3) (both {C 2} {C 3} 6 (period 1 3) (period 2 2)))

      lift : (x : fst A₆) → isInIm E₅ (pos 30 ℤ[ A₆ ]· x)
      lift x = T.rec T.squash₁ (λ { (h , p) → On.exact h p _
        (homPresℤ· (H h) x (pos 30) ∙ multiply Y (fst (H h) x) 5 6
          ∙ cong (pos 5 ℤ[ Y ]·_) (six (fst (H h) x)) ∙ rUnitℤ· Y (pos 5)) })
        SixJames.extension

      two : (x : fst A₆) (y : fst A₅) → fst E₅ y ≡ pos 30 ℤ[ A₆ ]· x → dyadic A₅ 1 y ≡ 1π' 20
      two x y e = injective _ (cong (fst E₅) (doubles A₅ 1 y) ∙ homPresℤ· E₅ y (pos 2)
        ∙ cong (pos 2 ℤ[ A₆ ]·_) e ∙ sym (multiply A₆ x 2 30) ∙ FifteenSixIntegral.With.exponent division x)

      small : (v : fst A₇) → isInKer rise v → Period 2 A₇ v
      small v h = T.rec (B.is-set _ _) (λ { (a , p) → subst (Period 2 A₇) p
        (send {n = 2} D a (Lower.two a)) }) (K.low v h)

    module From (v : fst B₁₁) (order : Period 16 B₁₁ v) where
      abstract
        hit : isInIm rise (pos 2 ℤ[ B₁₁ ]· v)
        hit = T.map (λ { (x , q) → fst Lower.back x , sym (K.reduce x) ∙ q })
          (Lower.twice NineSeparation.live v)

        bounded : (r : fst A₇) → fst rise r ≡ pos 2 ℤ[ B₁₁ ]· v → Period 64 A₇ r
        bounded r e = multiply A₇ r 2 32 ∙ small _ (homPresℤ· rise r (pos 32)
          ∙ cong (pos 32 ℤ[ B₁₁ ]·_) e ∙ sym (multiply B₁₁ v 32 2)
          ∙ multiply B₁₁ v 4 16 ∙ cong (pos 4 ℤ[ B₁₁ ]·_) order ∙ rUnitℤ· B₁₁ (pos 4))

        cancel : pos 120 ℤ[ B₁₁ ]· v ≡ dyadic B₁₁ 3 v
        cancel = distrℤ· B₁₁ v (pos 8) (pos 112) ∙ cong (pos 8 ℤ[ B₁₁ ]· v A.·_)
          (multiply B₁₁ v 7 16 ∙ cong (pos 7 ℤ[ B₁₁ ]·_) order ∙ rUnitℤ· B₁₁ (pos 7))
          ∙ A.·IdR _ ∙ sym (doubles B₁₁ 3 v)

        along : (r : fst A₇) → fst rise r ≡ pos 2 ℤ[ B₁₁ ]· v →
          (x : fst A₆) → fst E₆ x ≡ pos 2 ℤ[ A₇ ]· r →
          (y : fst A₅) → fst E₅ y ≡ pos 30 ℤ[ A₆ ]· x → fst up y ≡ dyadic B₁₁ 3 v
        along r e x a y b = cong (fst pre) b ∙ homPresℤ· pre x (pos 30)
          ∙ cong (pos 30 ℤ[ B₁₁ ]·_) (cong (fst rise) a ∙ homPresℤ· rise r (pos 2)
            ∙ cong (pos 2 ℤ[ B₁₁ ]·_) e ∙ sym (multiply B₁₁ v 2 2))
          ∙ sym (multiply B₁₁ v 30 4) ∙ cancel

  abstract
    descend : (v : fst B₁₁) → Period 16 B₁₁ v →
      T.∥ Σ[ x ∈ fst A₅ ] (dyadic A₅ 1 x ≡ 1π' 20) × (fst up x ≡ dyadic B₁₁ 3 v) ∥₁
    descend v p = T.rec T.squash₁ (λ { (r , e) → T.rec T.squash₁ (λ { (x , a) →
      T.map (λ { (y , b) → y , two x y b , From.along v p r e x a y b }) (lift x) })
        (FifteenSixLift.rise r (From.bounded v p r e)) }) (From.hit v p)

open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StableStems.Range using (module Stem)
open import DyadicPowers using (dyadic; natural)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import ThreeByThree using (Period)
open import FifteenUpperKernel using (B₁₃)
open import FifteenTwelfthPassage using (B₁₁; B₁₂; E₁₂; module J; H; step; period; injective)
open import FifteenThroughEleven using (module Lower)
open import FifteenSixExact using (A₅)
open FifteenFifthDescent using (up; descend)
open import MuSeventeen using (module Last)
open Last using (X; ρ₂; sixteen) renaming (period to order)
import IndexedSuspensions as I
open IsGroupHom

rise = iterate 19 4 41
private
  e : GroupEquiv B₁₃ X
  e = compGroupEquiv Lower.passage (Stem.stabilize 15 29)
  q = GroupEquiv→GroupHom e
  s = compGroupHom (GroupEquiv→GroupHom step) E₁₂
  t = compGroupHom s q

  abstract
    lift : (v : fst B₁₃) → isInIm s (dyadic B₁₃ 1 v)
    lift v = T.map (λ { (w , z) → invEq (fst step) w , cong (fst E₁₂) (secEq (fst step) w) ∙ z })
      (J.exact _ (cong (fst H) (doubles B₁₃ 1 v) ∙ homPresℤ· H v (pos 2) ∙ period v))

    compare : (x : fst A₅) → fst rise x ≡ fst t (fst up x)
    compare x = I.Classes.unpack 60 45 (fst rise x) (fst t (fst up x))
      (split 19 4 12 29 x ∙ sym (I.through 15 0 29
        (fst FifteenTwelfthPassage.up (fst s (fst up x)))))

    mono : isInjective t
    mono x h = sym (retEq (fst step) x) ∙ cong (invEq (fst step))
      (injective _ (sym (retEq (fst e) (fst s x)) ∙ cong (invEq (fst e))
        (h ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _) ∙ sym (pres1 (snd step)))
      ∙ retEq (fst step) _

    twice : isInIm t (dyadic X 1 ρ₂)
    twice = T.map (λ { (w , z) → w , cong (fst q) z ∙ natural q 1 (invEq (fst e) ρ₂)
      ∙ cong (dyadic X 1) (secEq (fst e) ρ₂) }) (lift (invEq (fst e) ρ₂))

    bounded : (v : fst B₁₁) → fst t v ≡ dyadic X 1 ρ₂ → Period 16 B₁₁ v
    bounded v h = sym (doubles B₁₁ 4 v) ∙ mono _
      (natural t 4 v ∙ cong (dyadic X 4) h ∙ order)

abstract
  exists : T.∥ Σ[ x ∈ fst A₅ ] (dyadic A₅ 1 x ≡ 1π' 20) × (fst rise x ≡ sixteen) ∥₁
  exists = T.rec T.squash₁ (λ { (v , h) → T.map (λ { (x , a , b) → x , a ,
    compare x ∙ cong (fst t) b ∙ natural t 3 v ∙ cong (dyadic X 3) h })
      (descend v (bounded v h)) }) twice
