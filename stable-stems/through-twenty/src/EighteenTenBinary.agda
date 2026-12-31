{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenBinary where

-- A class x of order eight on S¹¹ gives an order-eight lift y
-- of 2x on S¹⁰. Indeed, 2y lies in the image D of suspension
-- from S⁹, and E(2y) = 4x is nonzero. On the involutions of
-- D = C₄ ⊕ C₂, E sees only the second bit. So does stable η,
-- which kills all doubles. Thus 2y cannot be an involution.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import ThreeByThree using (send; Period)
open import EighteenBinaryBounds using (A; c)
open import EighteenNineImage as Image using (module D)
open import EighteenTenImage using (after)
open import EighteenTenFibre using (E₁₀)
open import EighteenTenAttachment using (suspends)
open import EighteenTenPeriod using (B; Binary; p; double; reduce)
open import EighteenTenBound using (upper)
open import EighteenTenEta as Eta using (q; read; off; w; outside; two-eta)
open import EighteenElevenFourth using (from-ten)
open import BoundedSuspension using (Bounded)
open import DyadicScale using (doubles)
open import BinarySaturation using (Part)
open import LongAxisComplement public using (Model)
import JointInvolutionReading as Joint
import EighteenNineBound as N
import EighteenOrders as Orders
import EighteenElevenEight
import NineLetterFibre
import NineClassification
import BinaryInvolutions
import BinaryReach
open IsGroupHom

Tall = Σ[ x ∈ fst (A 11) ] Period 8 (A 11) x × (¬ Period 4 (A 11) x)
module Direct = LongAxisComplement.Primary {B} (c 10) read off using (Long; Marked; build)
Long = Direct.Long
Marked = Direct.Marked Image.b

abstract
    bounded : Bounded B
    bounded = T.rec2 T.squash₁ (λ { (h , p) e → N.With.Given.finite h p e })
      NineLetterFibre.extension (NineClassification.classified 8)

    exponent : (x : Part B) → Period 8 B (fst x)
    exponent x = T.rec (ST.squash₂ _ _) (λ { (r , t) → reduce r (fst x) (sym (doubles B r (fst x)) ∙ t) }) (snd x)

    elements : T.∥ Fin 32 ≃ fst Binary ∥₁
    elements = T.map (λ { (v , t) → v , finite-equivalence (GroupStr.is-set (snd Binary))
      (upper 3) v t }) (BinaryInvolutions.family {B} (c 10) 32 Orders.ten exponent)

    killed : Period 2 (A 11) (fst after (fst (fst Image.chart) Joint.a))
    killed = sym (homPresℤ· E₁₀ (fst (fst (fst Image.chart) Joint.a)) (pos 2)) ∙ cong (fst E₁₀)
      (cong (fst p) Image.first) ∙ suspends

    large : (y : fst B) → Period 8 B y → ¬ isInKer E₁₀ (fst p y) → ¬ Period 4 B y
    large y t nz h = T.rec Empty.isProp⊥ (λ { (u , l) →
      Joint.separate Image.chart after q u w killed (two-eta (fst (fst (fst Image.chart) Joint.a))) Eta.period outside
        (λ j → nz (cong (fst E₁₀) (sym l) ∙ j))
        (cong (fst read) l ∙ cong (fst read) (sym (doubles B 1 y)) ∙ off y)
        (Σ≡Prop (λ _ → T.squash₁) (cong (fst p) l ∙ sym (multiply B y 2 2) ∙ h)) })
        (double 3 y t)

    pair : Period 2 B Image.b
    pair = subst (Period 2 B) Image.second (cong fst Eta.period)

    build : Fin 32 ≃ fst Binary → Long → Marked
    build = Direct.build (upper 3) Image.b pair Eta.seen

abstract
  long : Tall → T.∥ Long ∥₁
  long (x , t , nz) = T.map (λ { (y , l , k , r) → y , reduce k y r ,
    large y (reduce k y r) (λ z → nz (multiply (A 11) x 2 2 ∙ cong (pos 2 ℤ[ A 11 ]·_) (sym l)
      ∙ sym (homPresℤ· E₁₀ y (pos 2)) ∙ z)) })
    (BinaryReach.lift (c 10) E₁₀ 2 (pos 2 ℤ[ A 11 ]· x) (sym (multiply (A 11) x 4 2) ∙ t) (from-ten x) bounded)

  from-long : T.∥ Long ∥₁ → T.∥ Marked ∥₁
  from-long h = T.rec T.squash₁ (λ e → T.map (build e) h) elements

  marked : T.∥ Marked ∥₁
  marked = from-long (T.rec T.squash₁ long EighteenElevenEight.exists)

  chart : T.∥ GroupEquiv Model Binary ∥₁
  chart = T.map fst marked
