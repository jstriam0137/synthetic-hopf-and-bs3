{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthInvolutions where

-- The two involutions 16P₆ρ₁₃ and ν₆κ₉ν₂₃ are independent:
-- the first desuspends to S⁵ and dies on S⁷, while the
-- second stabilizes to κν². Both lift from S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import KernelLabels using (widen)
open import OddSphereFiniteness using (module Odd)
open import TwentySixthExact using (A₅; A₆; c₅; c₆; E₅; H; module On)
open import TwentySeventhCut using (A₇; E₆)
open import TwentySixthLine using (vanishing)
open import TwentySixthChart using (long; module L)
open import TwentyLowerResults using (binary; module Power; module Six; module Five)
open import TwentySixthDoubles using (live)
import TwentyFourthSquare as W
import ProductInvolutionPlane as P
import BinaryReach
import SixJames
open IsGroupHom

module B = Torsion A₅ c₅ 2
module C = Torsion A₆ c₆ 2

f : GroupHom B.group C.group
f = At.restriction c₅ c₆ E₅ 2

rim = pos 16 ℤ[ A₆ ]· long

private
  module A = P.Along {A₆} c₆
  module S = A.At 15 1 31 3 32 refl refl (λ x → widen A₆ 1 5 (4 , refl) (fst x) (snd x))
  abstract
    order : Period 2 A₆ rim
    order = sym (multiply A₆ long 2 16) ∙ Six.order

    distinct : ¬ (rim ≡ W.six)
    distinct p = live (cong (fst E₆) (sym p) ∙ homPresℤ· E₆ long (pos 16)
      ∙ cong (pos 16 ℤ[ A₇ ]·_) (vanishing L.generator) ∙ rUnitℤ· A₇ (pos 16))

    lift-rim : isInIm E₅ rim
    lift-rim = T.rec T.squash₁ (λ { (h , p) → On.exact h p rim
      (homPresℤ· (H h) long (pos 16) ∙ Power.target 5 _ (send {n = 32} (H h) long Six.order)) })
      SixJames.extension

left right : fst C.group
left = rim , order
right = W.six , W.on-six

module Plane = A.Marked (S.small binary) left right Six.live W.live distinct
open Plane public using (chart; first; second)

abstract
  hit : isInIm f left
  hit = T.map (λ { (v , t , r , p) → (v , Five.period r v p) , kerGroup≡ C.scale t })
    (BinaryReach.lift c₅ E₅ 1 rim order lift-rim (Odd.bounded 1 19))
