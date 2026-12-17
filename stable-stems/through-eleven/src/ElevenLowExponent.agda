{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenLowExponent where

-- The exact exponent on S⁵ and S⁶ without deciding either extension.
-- Multiplying by 252 on S⁵ suffices to reach the image from S³.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
import Cubical.Algebra.Group.DirProd
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period; send)
open import SuspensionComposition using (iterate)
open import UnstableClient using (quaternionic)
open import EleventhDescent using (A; B; E₅; twice-five)
open import ElevenAtTwo using (Stable; stabilize; onto; kernel-four)
open import BinaryExponent using (times)
import EtaTop
import BinaryJamesFour as J
import FourthBinary as F
import FiveJames
import SevenAlgebra
import ElevenOrderEight
import ElevenComplete as C
open IsGroupHom

private
  module U = GroupStr (snd A)
  module V = GroupStr (snd B)
  G = π'Gr 13 (S₊∙ 3)
  E₃ = iterate 13 2 1
  E² = iterate 13 2 2
  up = iterate 16 5 7

  collision : (a b c : Fin 2) → (a ≡ b) ⊎ ((a ≡ c) ⊎ (b ≡ c))
  collision (0 , _) (0 , _) _ = inl (toℕ-injective refl)
  collision (1 , _) (1 , _) _ = inl (toℕ-injective refl)
  collision (0 , _) (1 , _) (0 , _) = inr (inl (toℕ-injective refl))
  collision (1 , _) (0 , _) (1 , _) = inr (inl (toℕ-injective refl))
  collision (0 , _) (1 , _) (1 , _) = inr (inr (toℕ-injective refl))
  collision (1 , _) (0 , _) (0 , _) = inr (inr (toℕ-injective refl))

  -- In an image with at most two values, 0, x and 2x cannot be distinct.
  abstract
    binary : {X Y : Group₀} (f : GroupHom X Y) → ImageBound 2 (fst f) →
      (x : fst X) → isInKer f (pos 2 ℤ[ X ]· x)
    binary {X} {Y} f bound x = T.rec (P.is-set _ _)
      (λ { (c , r) → Sum.rec (λ p → trivial (sym (r i j p) ∙ pres1 (snd f)))
        (Sum.rec (λ p → sym (r i k p) ∙ pres1 (snd f))
          (λ p → trivial (GroupTheory.·CancelL Y y
            (sym square ∙ sym (r j k p) ∙ sym (P.·IdR y)))))
        (collision (c i) (c j) (c k)) }) (bound 3 points)
      where
      module P = GroupStr (snd Y)
      i j k : Fin 3
      i = 0 , tt
      j = 1 , tt
      k = 2 , tt
      y : fst Y
      y = fst f x
      points : Fin 3 → fst X
      points (0 , _) = GroupStr.1g (snd X)
      points (1 , _) = x
      points (2 , _) = pos 2 ℤ[ X ]· x
      square : fst f (pos 2 ℤ[ X ]· x) ≡ y P.· y
      square = homPresℤ· f x (pos 2) ∙ cong (y P.·_) (P.·IdR y)
      trivial : y ≡ P.1g → isInKer f (pos 2 ℤ[ X ]· x)
      trivial p = square ∙ cong₂ P._·_ p p ∙ P.·IdL _

    lift-four : (y : fst A) → Period 64 A y → isInIm J.E (pos 2 ℤ[ A ]· y)
    lift-four y p = T.rec T.squash₁ (λ { (h , a) →
      J.On.desuspend h a 6 _ (times A 2 64 y p)
        (binary (F.On.H h a) (F.On.bound h a) (y , p)) }) FiveJames.extension

    lift-three : (v : fst (π'Gr 14 (S₊∙ 4))) → isInIm E₃ (pos 2 ℤ[ π'Gr 14 (S₊∙ 4) ]· v)
    lift-three v = T.∣ pos 2 ℤ[ G ]· snd t ,
      sym (GroupStr.·IdL (snd X) _)
      ∙ cong (λ r → GroupStr._·_ (snd X) r image) (sym (pres1 (snd EtaTop.post)))
      ∙ cong (fst (fst q)) (λ i → SevenAlgebra.source (fst t) (~ i) , pos 2 ℤ[ G ]· snd t)
      ∙ homPresℤ· (GroupEquiv→GroupHom q) t (pos 2)
      ∙ cong (pos 2 ℤ[ X ]·_) (secEq (fst q) v) ∣₁
      where
      X : Group₀
      X = π'Gr 14 (S₊∙ 4)
      q : GroupEquiv (Cubical.Algebra.Group.DirProd.DirProd (π'Gr 14 (S₊∙ 7)) G) X
      q = quaternionic 13
      t : fst (π'Gr 14 (S₊∙ 7)) × fst G
      t = invEq (fst q) v
      image : fst X
      image = fst E₃ (pos 2 ℤ[ G ]· snd t)

    power : (x : fst A) → Period 64 A (pos 63 ℤ[ A ]· x)
    power x = sym (multiply A x 64 63) ∙ multiply A x 2 2016
      ∙ cong (pos 2 ℤ[ A ]·_) (multiply A x 4 504 ∙ kernel-four _ (homPresℤ· stabilize x (pos 504)
        ∙ C.period (fst stabilize x))) ∙ rUnitℤ· A (pos 2)

abstract
  -- Doubled classes at the prime two desuspend at least once.
  reaches-four : (x : fst A) → isInIm J.E (pos 2 ℤ[ A ]· (pos 63 ℤ[ A ]· x))
  reaches-four x = lift-four _ (power x)

  reaches-three : (x : fst A) → isInIm E² (pos 252 ℤ[ A ]· x)
  reaches-three x = T.rec T.squash₁ (λ { (v , t) → T.map
    (λ { (u , e) → u , cong (fst J.E) e ∙ homPresℤ· J.E v (pos 2)
      ∙ cong (pos 2 ℤ[ A ]·_) (t ∙ sym (multiply A x 2 63))
      ∙ sym (multiply A x 2 126) }) (lift-three v) }) (reaches-four x)

  five : (x : fst A) → Period 504 A x
  five x = T.rec (U.is-set _ _) (λ { (u , t) →
    let a = pos 2 ℤ[ G ]· u
        p = homPresℤ· E² u (pos 2) ∙ cong (pos 2 ℤ[ A ]·_) t ∙ sym (multiply A x 2 252)
    in sym p ∙ ElevenOrderEight.reflect a (cong (fst stabilize) p
       ∙ homPresℤ· stabilize x (pos 504) ∙ C.period (fst stabilize x)) }) (reaches-three x)

  six : (b : fst B) → Period 504 B b
  six b = T.rec (V.is-set _ _) (λ { (x , q) → T.rec (V.is-set _ _) (λ { (u , t) →
    let p = cong (fst E₅) t ∙ homPresℤ· E₅ x (pos 252)
          ∙ cong (pos 252 ℤ[ B ]·_) q ∙ sym (multiply B b 252 2)
    in sym p ∙ cong (fst E₅) (ElevenOrderEight.reflect u (cong (fst up) p
         ∙ homPresℤ· up b (pos 504) ∙ C.period (fst up b)))
       ∙ pres1 (snd E₅) }) (reaches-three x) }) (twice-five b)

private
  abstract
    stable-minimal : (m : ℕ) → ((y : fst Stable) → Period m Stable y) → m mod 504 ≡ 0
    stable-minimal m p = T.rec (isSetℕ _ _) (λ d → T.rec (isSetℕ _ _) (λ w →
      Chart.detect 503 Stable (C.chart d w) m (p _)) C.roots) C.exists

abstract
  five-minimal : (m : ℕ) → ((x : fst A) → Period m A x) → m mod 504 ≡ 0
  five-minimal m p = stable-minimal m λ y → T.rec (GroupStr.is-set (snd Stable) _ _)
    (λ { (x , t) → cong (pos m ℤ[ Stable ]·_) (sym t) ∙ send {n = m} stabilize x (p x) }) (onto y)

  six-minimal : (m : ℕ) → ((b : fst B) → Period m B b) → m mod 504 ≡ 0
  six-minimal m p = stable-minimal m λ y → T.rec (GroupStr.is-set (snd Stable) _ _)
    (λ { (x , t) → cong (pos m ℤ[ Stable ]·_) (sym t)
      ∙ send {n = m} up (fst E₅ x) (p (fst E₅ x)) }) (onto y)
