{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedProductSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (snotz; injSuc)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso; makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Unit using (GroupIsoUnitGroup→isContr)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sᵐ≅0)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣; rightDistr-⌣)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
import MixedProjectiveMapTensor as Tensor
import MixedSlantCoefficient as C
import MixedSignedDegree as Sign
import TorusSmallRestriction as Small

Y = S₊ 2 × S₊ 2

private
  H = coHomGr 2 Y
  G = coHomGr 4 Y
  module Two = Sign.At H
  module Four = Sign.At G

  natural : ∀ {ℓ ℓ'} {X : Type ℓ} {Z : Type ℓ'} (f : X → Z) (a b : coHom 2 Z) →
    coHomFun 4 f (a ⌣ b) ≡ coHomFun 2 f a ⌣ coHomFun 2 f b
  natural f = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl

  vanish : (a : coHom 2 (S₊ 2)) → a ⌣ a ≡ 0ₕ 4
  vanish a = isContr→isProp (GroupIsoUnitGroup→isContr (invGroupIso
    (Hⁿ-Sᵐ≅0 3 1 (λ h → snotz (injSuc h))))) _ _

  axis-square : (p : Y → S₊ 2) (a : coHom 2 (S₊ 2)) → coHomFun 2 p a ⌣ coHomFun 2 p a ≡ 0ₕ 4
  axis-square p a = sym (natural p a a) ∙ cong (coHomFun 4 p) (vanish a)
    ∙ IsGroupHom.pres1 (snd (coHomMorph 4 p))

  commute : (a b : coHom 2 Y) → a ⌣ b ≡ b ⌣ a
  commute a b = gradedComm'-⌣ 2 2 a b ∙ positive _ ∙ transportRefl _
    where
    positive : (z : coHom 4 Y) → (-ₕ'^ 2 · 2) z ≡ z
    positive = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (funExt λ x → -ₖ'-gen-inl-left 2 2 tt (inl tt) (f x)))

  -- Expand only after abstracting both classes. The two squares vanish
  -- separately and the two mixed terms agree by even commutativity.
  expand : (l r : fst H) → l ⌣ l ≡ 0ₕ 4 → r ⌣ r ≡ 0ₕ 4 →
    (l +ₕ r) ⌣ (l +ₕ r) ≡ (l ⌣ r) +ₕ (l ⌣ r)
  expand l r ll rr = leftDistr-⌣ 2 2 (l +ₕ r) l r
    ∙ cong₂ _+ₕ_ (rightDistr-⌣ 2 2 l r l) (rightDistr-⌣ 2 2 l r r)
    ∙ cong₂ _+ₕ_ (cong (_+ₕ (r ⌣ l)) ll ∙ lUnitₕ 4 (r ⌣ l))
                 (cong ((l ⌣ r) +ₕ_) rr ∙ rUnitₕ 4 (l ⌣ r))
    ∙ cong (_+ₕ (l ⌣ r)) (commute r l)

  signs : (l r a b : fst H) → Two.Signed l a → Two.Signed r b → Four.Signed (l ⌣ r) (a ⌣ b)
  signs l r a b p q = Four.chain {a = l ⌣ r} {b = a ⌣ r} {c = a ⌣ b}
    (Four.image left {a = l} {b = a} p) (Four.image right {a = r} {b = b} q)
    where
    left right : GroupHom H G
    left = (_⌣ r) , makeIsGroupHom (λ x y → rightDistr-⌣ 2 2 x y r)
    right = (a ⌣_) , makeIsGroupHom (leftDistr-⌣ 2 2 a)

  double : (u v : fst G) → Four.Signed u v → Four.Signed (u +ₕ u) (v +ₕ v)
  double u v (inl p) = inl (cong₂ _+ₕ_ p p)
  double u v (inr p) = inr (cong₂ _+ₕ_ p p ∙ sym (GroupTheory.invDistr G v v))

-- The signs of the restrictions of the class to the two lines may differ.
module On (f g : S₊ 2 → typ Small.BT) (c₀ : coHom 2 (typ Small.BT))
    (f-sign : Sign.At.Signed (coHomGr 2 (S₊ 2)) (coHomFun 2 f c₀) C.sphere-class)
    (g-sign : Sign.At.Signed (coHomGr 2 (S₊ 2)) (coHomFun 2 g c₀) C.sphere-class) where

  pair : Y → typ Small.BT
  pair z = Tensor.sum (f (fst z)) (g (snd z))

  square : coHom 4 Y
  square = coHomFun 4 pair (c₀ ⌣ c₀)

  private
    u = coHomFun 2 f c₀
    v = coHomFun 2 g c₀
    L R : GroupHom (coHomGr 2 (S₊ 2)) H
    L = coHomMorph 2 fst
    R = coHomMorph 2 snd

    factors : (c : coHom 2 (typ Small.BT)) → coHomFun 2 pair c ≡
      fst L (coHomFun 2 f c) +[ 2 ]ₕ fst R (coHomFun 2 g c)
    factors c = Tensor.tensor-additive (f ∘ fst) (g ∘ snd) c ∙ compose c
      where
      compose : (d : coHom 2 (typ Small.BT)) →
        coHomFun 2 (f ∘ fst) d +[ 2 ]ₕ coHomFun 2 (g ∘ snd) d ≡
        fst L (coHomFun 2 f d) +[ 2 ]ₕ fst R (coHomFun 2 g d)
      compose = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

    mixed = fst L u ⌣ fst R v
    expansion : square ≡ mixed +ₕ mixed
    expansion = natural pair c₀ c₀ ∙ cong (λ z → z ⌣ z) (factors c₀)
      ∙ expand (fst L u) (fst R v) (axis-square fst u) (axis-square snd v)

    -- No relationship is assumed between the orientations of the two axes.
    orientation : Four.Signed mixed C.product-class
    orientation = signs (fst L u) (fst R v) (fst L C.sphere-class) (fst R C.sphere-class)
      (Two.image L {a = u} {b = C.sphere-class} f-sign)
      (Two.image R {a = v} {b = C.sphere-class} g-sign)

  square-is-signed-double-cross : Four.Signed square (C.product-class +ₕ C.product-class)
  square-is-signed-double-cross = Four.chain {a = square} {b = mixed +ₕ mixed}
    {c = C.product-class +ₕ C.product-class} (inl expansion) (double mixed C.product-class orientation)
