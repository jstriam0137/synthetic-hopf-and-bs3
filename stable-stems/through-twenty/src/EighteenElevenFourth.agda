{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenFourth where

-- The two James targets immediately below S¹¹ are killed by
-- two. Thus every fourth multiple on S¹¹ comes from S⁹, even
-- integrally. On the binary part we know this image explicitly.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (both; along; period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import BinaryFlagChart using (Bit; Plane; Triple)
open import DyadicScale using (doubles)
open import EighteenBinaryBounds using (A; c)
open import EighteenNineBound using (E₉)
open import EighteenTenFibre using (E₁₀)
open import OddSphereFiniteness using (module Odd)
import NineLetterFibre as Nine
import TenLetterFibre as Ten
import TenLetterComparison as C
import NineClassification
import EighteenNineBound as N
import EighteenTenBound as D
import EighteenTenFibre as F
import EighteenOctonionicCharts as Old
import EighteenNineImage as Image
import EighteenTenImage as Top
import BinaryReach
open IsGroupHom

double = compGroupHom E₉ E₁₀
private
  module Compare (h : C.James) (p : C.Agreement h) where
    module J = F.On h p
    open J.Current.H using (adj; square; project) renaming (module F to Fibre)
    open F.J.L using (module Target)

    abstract
      exact : (x : fst (A 11)) → isInKer J.H₁₁ x → isInIm E₁₀ x
      exact x t = T.rec T.squash₁ (λ { (v , q) → T.map
        (λ { (u , l) → u , square u ∙ cong (Iso.fun adj) (cong (fst project) l ∙ q)
          ∙ Iso.sec adj x }) (Ten.On.onto h p v) })
        (Fibre.Ker-A→B⊂Im-fib→A 27 (Iso.inv adj x)
          (sym (Iso.ret (fst (Target.adj 27)) _) ∙ cong (fst (Target.down 27)) t
            ∙ pres1 (snd (Target.down 27))))

  abstract
    two : (x : fst Triple) → Period 2 Triple x
    two = both {Bit} {Plane} 2 (period 1 1) (both {Bit} {Bit} 2 (period 1 1) (period 1 1))

abstract
  from-nine : (x : fst (A 10)) → isInIm E₉ (pos 2 ℤ[ A 10 ]· x)
  from-nine x = T.rec2 T.squash₁ (λ { (h , p) e →
    N.On.Exact.exact h p _ (homPresℤ· (Nine.L.H h 26) x (pos 2)
      ∙ along 2 e two _) }) Nine.extension (NineClassification.classified 8)

  from-ten : (x : fst (A 11)) → isInIm E₁₀ (pos 2 ℤ[ A 11 ]· x)
  from-ten x = T.rec T.squash₁ (λ { (h , p) → Compare.exact h p _
    (homPresℤ· (F.On.H₁₁ h p) x (pos 2) ∙ D.two _) }) C.extension

  fourth : (x : fst (A 11)) → isInIm double (pos 4 ℤ[ A 11 ]· x)
  fourth x = T.rec T.squash₁ (λ { (y , p) → T.map (λ { (v , q) → v ,
    cong (fst E₁₀) q ∙ homPresℤ· E₁₀ y (pos 2) ∙ cong (pos 2 ℤ[ A 11 ]·_) p
      ∙ sym (multiply (A 11) x 2 2) }) (from-nine y) }) (from-ten x)

  plane : (x : fst (A 11)) → Period 8 (A 11) x → isInIm Top.after (pos 4 ℤ[ A 11 ]· x)
  plane x t = T.map (λ { (v , p , k , q) →
    (fst E₉ v , T.∣ (v , Old.Nine.exponent (v , T.∣ k , doubles (A 9) k v ∙ q ∣₁)) , refl ∣₁) , p })
    (BinaryReach.lift (c 9) double 1 _ (sym (multiply (A 11) x 2 4) ∙ t)
      (fourth x) (Odd.bounded 3 17))
