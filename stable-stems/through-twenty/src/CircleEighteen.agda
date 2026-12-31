{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleEighteen where

-- The next integral class on the circle bundle over ΩS³ has order
-- nine. The shift lemmas apply to all further degrees.
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.JamesPowers using (W)
import StemSeven.WordDerivative as D
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.JamesPowers using (mul)
open import StemSeven.WordCoordinates hiding (eighth)
open PlusBis
open import CircleWordOrder using (module Step)
open import EighthDividedPower using (octic; eighth; module Next)

open import CircleSixteen using (D₈; fifteen; sixteen)
open import SeventhDividedPower using (septic)
module Nine = Next 13 8 septic octic (λ _ _ → refl)
module IntegralShift where
  pull : (n : ℕ) → GroupIso (coHomGr n W) (coHomGr n L)
  pull n = coHomIso n (equivToIso encode)

  shift : (n : ℕ) → GroupIso (coHomGr (2 +' n) L) (coHomGr n L)
  shift n = compGroupIso (invGroupIso (pull (2 +' n)))
    (compGroupIso (D.On.shift n) (pull n))

  from-word : (n : ℕ) (f : W → coHomK n) → coHom n L
  from-word n f = coHomFun n (fst encode) ST.∣ f ∣₂

  next : (n : ℕ) (f : W → coHomK (2 +' n)) (d : W → coHomK n) → D.On.Law n f d →
    Integral n (from-word n d) → Integral (2 +' n) (from-word (2 +' n) f)
  next n f d law (e , p) = compGroupIso (shift n) e ,
    (cong (Iso.fun (fst e)) (cong (Iso.fun (fst (pull n)))
      (cong (Iso.fun (fst (D.On.shift n))) (Iso.ret (fst (pull (2 +' n))) ST.∣ f ∣₂)
        ∙ D.On.compute n f d law)) ∙ p)

  raise-zero : (n : ℕ) → ((x : coHom n L) → x ≡ 0ₕ n) →
    (x : coHom (2 +' n) L) → x ≡ 0ₕ (2 +' n)
  raise-zero n low x = sym (Iso.ret (fst (shift n)) x)
    ∙ cong (Iso.inv (fst (shift n))) (low _) ∙ IsGroupHom.pres1 (snd (invGroupIso (shift n)))

open IntegralShift
D₉ : coHom 18 L
D₉ = from-word 18 Nine.word

abstract
  seventeen : (x : coHom 17 L) → x ≡ 0ₕ 17
  seventeen = raise-zero 15 fifteen

  eighteen : Integral 18 D₉
  eighteen = next 16 Nine.word octic (λ _ _ → refl) sixteen

  nine : D₈ ⌣ D₁ ≡ mul 9 D₉
  nine = gradedComm-⌣ 16 2 D₈ D₁
    ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₈))
      (isSetℕ _ _ (+'-comm 2 16) refl)
    ∙ transportRefl _ ∙ Nine.coefficient eighth (fst encode)

module Eighteen = Step 16 7 D₈ D₉ seventeen sixteen eighteen nine
