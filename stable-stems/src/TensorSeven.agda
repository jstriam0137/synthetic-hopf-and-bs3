{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TensorSeven where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (snotz; injSuc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso)
open import Cubical.Algebra.Group.Instances.Unit using (GroupIsoUnitGroup→isContr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sᵐ≅0)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import MixedProjectiveMapTensor using (sum; tensor-additive)
open import TorusSmallRestriction using (BT)
import TorusEulerSquare as Euler
open import TensorLift public
import TensorCube

-- Use the very same complex projective line on all three factors.
c₂ : coHom 2 (S₊ 2)
c₂ = coHomFun 2 line c₃

p₁ p₂ p₃ : Bottom → S₊ 2
p₁ = fst
p₂ = fst ∘ snd
p₃ = snd ∘ snd

c₂₁ c₂₂ c₂₃ : coHom 2 Bottom
c₂₁ = coHomFun 2 p₁ c₂
c₂₂ = coHomFun 2 p₂ c₂
c₂₃ = coHomFun 2 p₃ c₂

triple : coHom 6 Bottom
triple = c₂₁ ⌣ (c₂₂ ⌣ c₂₃)

private
  entry : (Bottom → S₊ 2) → Bottom → typ BT
  entry p = CP.classifier 3 ∘ line ∘ p

  abstract
    natural : {A B : Type₀} (f : A → B) (a : coHom 2 B) →
      coHomFun 6 f (cube a) ≡ cube (coHomFun 2 f a)
    natural f = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    square : (p : Bottom → S₊ 2) (a : coHom 2 (S₊ 2)) →
      coHomFun 2 p a ⌣ coHomFun 2 p a ≡ 0ₕ 4
    square p a = pull a ∙ cong (coHomFun 4 p) (isContr→isProp
      (GroupIsoUnitGroup→isContr (invGroupIso (Hⁿ-Sᵐ≅0 3 1 (λ h → snotz (injSuc h))))) (a ⌣ a) (0ₕ 4))
      ∙ IsGroupHom.pres1 (snd (coHomMorph 4 p))
      where
      pull : (b : coHom 2 (S₊ 2)) → coHomFun 2 p b ⌣ coHomFun 2 p b ≡ coHomFun 4 p (b ⌣ b)
      pull = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    compose : (p : Bottom → S₊ 2) (a : coHom 2 (typ BT)) →
      coHomFun 2 (entry p) a ≡ coHomFun 2 p (coHomFun 2 line (coHomFun 2 (CP.classifier 3) a))
    compose p = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    lift-natural : (k : Lift) (a : coHom 2 (typ BT)) →
      coHomFun 2 (fst k ∘ axes) (coHomFun 2 (CP.classifier 7) a) ≡ coHomFun 2 (tensor ∘ axes) a
    lift-natural k = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (funExt λ b → cong f (snd k (axes b)))

abstract
  line-sum : (k : Lift) → coHomFun 2 (fst k ∘ axes) c₇ ≡ c₂₁ +ₕ (c₂₂ +ₕ c₂₃)
  line-sum k = lift-natural k Euler.c
    ∙ tensor-additive (entry p₁) (λ b → sum (entry p₂ b) (entry p₃ b)) Euler.c
    ∙ cong₂ _+ₕ_ (compose p₁ Euler.c) (tensor-additive (entry p₂) (entry p₃) Euler.c
      ∙ cong₂ _+ₕ_ (compose p₂ Euler.c) (compose p₃ Euler.c))

  cube-restriction : (k : Lift) →
    coHomFun 6 (fst k ∘ axes) cube₇ ≡ pos 6 ℤ[ coHomGr 6 Bottom ]· triple
  cube-restriction k = natural (fst k ∘ axes) c₇ ∙ cong cube (line-sum k)
    ∙ TensorCube.On.expand Bottom c₂₁ c₂₂ c₂₃ (square p₁ c₂) (square p₂ c₂) (square p₃ c₂)
