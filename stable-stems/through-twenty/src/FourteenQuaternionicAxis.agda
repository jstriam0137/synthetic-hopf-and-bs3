{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenQuaternionicAxis where

-- Any homomorphism killing the S³ image sees at most the single
-- element νd on S⁴, where d is the canonical order-eight Toda class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.BoundTransfers using (image-two-candidates)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import UnstableClient using (quaternionic)
open import FourteenCircleImage using (Stable; odd) renaming (E to from-three)
open import FourteenQuaternionicImage using (G; H; from-four; from-seven; by-ν; coords; top)
import ElevenStability as Eleven
import ElevenComplete
import ElevenCanonicalTwo as D
import ElevenTwoBound as Bound
import ElevenTwoPrimary as Two
open IsGroupHom

νd = fst by-ν D.d

private
  module A = Bound.Small
  module M = Bound.Detected.Complete Two.nonzero D.candidate Two.upper
  module C = Chart 7 A.group M.chart
  incl : GroupHom A.group Eleven.Stable
  incl = fst , makeIsGroupHom (λ _ _ → refl)

abstract
  represent : (x : fst Eleven.Stable) → Σ[ n ∈ ℕ ] pos n ℤ[ Eleven.Stable ]· D.d ≡ pos 63 ℤ[ Eleven.Stable ]· x
  represent x = k , cong (pos k ℤ[ Eleven.Stable ]·_) (sym M.mark)
    ∙ sym (homPresℤ· incl C.generator (pos k)) ∙ cong fst (C.generates y)
    where
    y : fst A.group
    y = pos 63 ℤ[ Eleven.Stable ]· x , sym (multiply Eleven.Stable x 8 63) ∙ ElevenComplete.period x
    k : ℕ
    k = fst (invEq (fst M.chart) y)

module Via {Z : Group₀} (f : GroupHom Stable Z)
  (kills : (x : π' 17 (S₊∙ 3)) → isInKer f (fst from-three x)) where
  private
    module V = GroupStr (snd Z)
    h = compGroupHom by-ν f
    y = fst f νd
    Either : fst Z → Type₀
    Either z = (z ≡ V.1g) ⊎ (z ≡ y)

    abstract
      twice : (x : fst Eleven.Stable) → Period 2 Z (fst h x)
      twice x = T.rec (V.is-set _ _) (λ { (v , t) → sym (homPresℤ· f (fst by-ν x) (pos 2))
        ∙ cong (fst f) (sym t) ∙ kills v }) (top x)

      powers : (n : ℕ) → Either (pos n ℤ[ Z ]· y)
      powers zero = Sum.inl refl
      powers (suc n) = Sum.rec
        (λ p → Sum.inr (cong (y V.·_) p ∙ V.·IdR _))
        (λ p → Sum.inl (cong (y V.·_) (p ∙ sym (V.·IdR _)) ∙ twice D.d)) (powers n)

      choose : (x : fst Eleven.Stable) → Either (fst h x)
      choose x = subst Either (sym (homPresℤ· h D.d (pos n))
        ∙ cong (fst h) (snd (represent x))
        ∙ homPresℤ· h x (pos 63)
        ∙ sym (V.·IdR _) ∙ snd (inverse 2 63 1 31 refl) Z (fst h x) (twice x)) (powers n)
        where n : ℕ
              n = fst (represent x)

  abstract
    cases : (v : fst G) → (fst f (fst from-four v) ≡ V.1g) ⊎ (fst f (fst from-four v) ≡ fst f νd)
    cases v = subst Either (sym (cong (fst f) (cong (fst from-four) (sym (secEq (fst (quaternionic 16)) v))
      ∙ coords x u) ∙ pres· (snd f) (fst by-ν (fst from-seven x)) (fst from-three u)
      ∙ cong (fst h (fst from-seven x) V.·_) (kills u) ∙ V.·IdR _)) (choose (fst from-seven x))
      where
      x : fst H
      x = fst (invEq (fst (quaternionic 16)) v)
      u : π' 17 (S₊∙ 3)
      u = snd (invEq (fst (quaternionic 16)) v)

    bound : ImageBound 2 (fst (compGroupHom from-four f))
    bound = image-two-candidates (fst (compGroupHom from-four f)) V.1g y (λ x → T.∣ cases x ∣₁)

scale = Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 45
module Binary = Via scale odd

module ModTwo {Z : Group₀} (f : GroupHom Stable Z)
  (twice : (z : fst Stable) → Period 2 Z (fst f z)) where
  private
    module V = GroupStr (snd Z)
    abstract
      kills : (x : π' 17 (S₊∙ 3)) → isInKer f (fst from-three x)
      kills x = sym (snd (inverse 2 45 1 22 refl) Z (fst f (fst from-three x)) (twice (fst from-three x)))
        ∙ cong (pos 1 ℤ[ Z ]·_) (send {n = 45} f (fst from-three x) (odd x)) ∙ rUnitℤ· Z (pos 1)
  open Via f kills public using (cases; bound)
