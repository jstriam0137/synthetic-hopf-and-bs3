{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaLive where

-- The shifted bracket has nonzero residue modulo three. If it
-- contained zero, duality and the pinch law would force the suspended
-- Moore-pair bracket to have zero residue as well.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import SuspensionComposition using (iterate; raise)
open import BetaProductTest using (Exponent; Live)
open import StemSeven.FromThree using (S)
open import StemSeven.SixKernel using (E)
open import BetaTriple using (Member; post)
open import Cubical.Relation.Nullary using (¬_)
import StemSeven.ThirdWitness as W
import StemSeven.FixedThird as F
import BetaResidue as R
import BetaProductTest as Test
import BetaSeven as Seven
import ThirdEndpoints
import DegreeReversal
import MooreTodaRaise as Moore
import TodaDegreeSum
import TodaDegreeRead

private
  open IsGroupHom

  Killed : (G : Group₀) → fst G → Type₀
  Killed G x = pos 3 ℤ[ G ]· x ≡ GroupStr.1g (snd G)

  abstract
    send : {A B : Group₀} (f : GroupHom A B) (x y : fst A) →
      x ≡ y → Killed A y → Killed B (fst f x)
    send {A} f x y e p = sym (homPresℤ· f x (pos 3))
      ∙ cong (fst f) (cong (pos 3 ℤ[ A ]·_) e ∙ p) ∙ pres1 (snd f)

  module For (a : Moore.Factor) (b : Moore.Right) where
    module M = Moore.At a b
    module Y = ThirdEndpoints.Y
    module Z = ThirdEndpoints.Z
    module L = TodaDegreeSum.From (raise 5 2 4 (fst a)) (raise 7 4 5 (fst b))
    module K = TodaDegreeSum.At M.left M.right
    module Read = TodaDegreeRead.At M.left M.right
    H = π'Gr 13 (S₊∙ 8)
    module V = GroupStr (snd H)

    abstract
      left : Y.Killed ∣ M.left ∣₂
      left = send (iterate 5 2 6) ∣ fst a ∣₂ W.element (snd a) W.period

      right : Z.Killed ∣ M.right ∣₂
      right = send (iterate 7 4 7) ∣ fst b ∣₂ (fst F.α) (snd b) (fst (snd F.α))

      below : Killed H ∣ L.f ∘∙ L.g ∣₂
      below = send (π'∘∙Hom 13 L.f) ∣ L.g ∣₂ ∣ L.g ∣₂ refl
        (send (iterate 7 4 6) ∣ fst b ∣₂ (fst F.α) (snd b) (fst (snd F.α)))

      null : ∣ L.f ∘∙ L.g ∣₂ ≡ 1π' 14
      null = sym (V.·IdR _) ∙ cong (V._·_ ∣ L.f ∘∙ L.g ∣₂)
        (sym (Chart.period 1 H (sixth-stem 0) ∣ L.f ∘∙ L.g ∣₂)) ∙ below

      addition : K.Law
      addition = L.addition null

    module Dual = DegreeReversal.At M.left M.right left right

    abstract
      exclude : Member (1π' 16) → ⊥
      exclude p = T.rec isProp⊥ (λ { (x , m , nz) →
        nz (Read.vanish addition (Dual.left p) (Dual.right p) x m) }) M.detected

abstract
  live : Live
  live p = T.rec isProp⊥ (λ { (a , b) → For.exclude a b (transport (sym R.zero) p) }) Moore.factors

  detects : Exponent → (g : fst S) → ¬ isInKer post (fst E g) → ¬ (Seven.β₁ ≡ 1π' 17)
  detects e = Test.detects e live
