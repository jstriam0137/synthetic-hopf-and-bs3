{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Assemble where

-- No odd-primary requirement on the chosen projection, no period
-- assumptions for either group and no choice of a concrete model.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.PrimePieces public using (Odd; Two)
open import StemSeven.Lower public using (Upper)
open import StemSeven.Client public using (G; D₇; Projection; SphereFibre; Stem; StableStem; FibreCalculation)
open import StemSeven.Reduction using (module GG)
import StemSeven.Client as C
import StemSeven.Stable as St
import StemSeven.Lower as L
import StemSeven.JamesDescent as J
import StemSeven.PrimePieces as Pieces
import StemSeven.FifteenIndex as Index
import StemSeven.Combine as Combine

module Finite (bd : Upper) (o : Odd) where
  private
    module Y = Pieces.Given o
    thirty = Index.exponent L.L (L.image-bound bd) Y.point Y.period-L Y.by-three-L Y.by-five-L
  abstract
    exponent : L.Exponent
    exponent a = sym (homPresℤ· L.incl (fst J.double a , T.∣ a , refl ∣₁) (pos 30))
      ∙ cong fst (thirty (fst J.double a , T.∣ a , refl ∣₁))

    period : (d : fst D₇) → pos 120 ℤ[ D₇ ]· d ≡ L.D.1g
    period = L.period exponent

module On (h : Projection) (s : SphereFibre h) where
  private
    module Q = C.On h s
    module R = L.On h s
  open Q public using (x)
  Test = ¬ pos 120 ℤ[ G ]· x ≡ GG.1g

  -- The odd witness can always be recovered from a completed calculation.
  abstract
    odd : Stem → Odd
    odd e = Pieces.Recover.odd (Q.to-fibre e)

    two : Stem → Test
    two e = Q.WithStem.two e

  module Bounded (bd : Upper) where
    module Build (o : Odd) (t : Two) where
      private
        module Y = Pieces.Given o
        module W = Y.On h s
        module F = Finite bd o
        at-odd : pos 120 ℤ[ G ]· Y.c ≡ GG.1g
        at-odd = multiply G Y.c 8 15 ∙ cong (pos 8 ℤ[ G ]·_)
          (sym (homPresℤ· L.four Y.a (pos 15)) ∙ cong (fst L.four) (fst (snd o))
            ∙ IsGroupHom.pres1 (snd L.four)) ∙ rUnitℤ· G (pos 8)
        module Finish = Combine.On G (π'-comm 14 {A = S₊∙ 9}) (fst t) Y.c Y.c
          (R.stable-period F.exponent (fst t)) at-odd at-odd (snd t) W.three W.five (R.bound bd)

      open Finish public using (generator; equivalence; at-one)

      stable : StableStem
      stable = St.to-spectrum equivalence
      fibre : FibreCalculation
      fibre = Q.to-fibre equivalence

    abstract
      from-witnesses : Odd → Two → Stem
      from-witnesses = Build.equivalence

      from-test : Odd → Test → StableStem
      from-test o p = Build.stable o (x , p)

      -- Under the upper bound each residual existence question is necessary.
      criterion : T.∥ StableStem ∥₁ ≃ (T.∥ Odd ∥₁ × T.∥ Two ∥₁)
      criterion = propBiimpl→Equiv T.squash₁ (isProp× T.squash₁ T.squash₁)
        (λ e → T.map (λ a → odd (St.from-spectrum a)) e ,
                 T.map (λ a → x , two (St.from-spectrum a)) e)
        (λ p → T.map2 Build.stable (fst p) (snd p))

      projection-criterion : T.∥ StableStem ∥₁ ≃ (T.∥ Odd ∥₁ × Test)
      projection-criterion = propBiimpl→Equiv T.squash₁ (isProp× T.squash₁ (isProp¬ _))
        (λ e → T.map (λ a → odd (St.from-spectrum a)) e ,
               T.rec (isProp¬ _) (λ a → two (St.from-spectrum a)) e)
        (λ p → T.map (λ a → from-test a (snd p)) (fst p))
