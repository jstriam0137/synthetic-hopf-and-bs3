{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesPowers where

-- Integral multiplication by the first class in the divided powers
-- of J(S²), obtained recursively without a finite-stage presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ; module PlusBis)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory; ℤ·isHom)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import JamesThreeLetterProduct using (linear; quadratic; cubic)
import StemSeven.JamesInduction as Ind
open PlusBis

S = S₊ 2
W = J.James (S₊∙ 2)
u : S → coHomK 2
u = ∣_∣ₕ

mul : {A : Type₀} {n : ℕ} → ℕ → coHom n A → coHom n A
mul {A} {n} k = pos k ℤ[ coHomGr n A ]·_

mulK : {n : ℕ} → ℕ → coHomK n → coHomK n
mulK {n} zero x = 0ₖ n
mulK (suc k) x = x +ₖ mulK k x

module _ {A : Type₀} where
  right : (n m k : ℕ) (a : coHom n A) (b : coHom m A) →
    a ⌣ mul k b ≡ mul k (a ⌣ b)
  right n m zero a b = ⌣-0ₕ n m a
  right n m (suc k) a b = leftDistr-⌣ n m a b (mul k b) ∙ cong ((a ⌣ b) +ₕ_) (right n m k a b)

  left : (n m k : ℕ) (a : coHom n A) (b : coHom m A) →
    mul k a ⌣ b ≡ mul k (a ⌣ b)
  left n m zero a b = 0ₕ-⌣ n m b
  left n m (suc k) a b = rightDistr-⌣ n m a (mul k a) b ∙ cong ((a ⌣ b) +ₕ_) (left n m k a b)

  represented : (n k : ℕ) (v : A → coHomK n) →
    mul k ST.∣ v ∣₂ ≡ ST.∣ (λ t → mulK k (v t)) ∣₂
  represented n zero v = refl
  represented n (suc k) v = cong (ST.∣ v ∣₂ +ₕ_) (represented n k v)

private
  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 4
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 2} {m = 2})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 2 2 (u (merid a j)) t)) k i

  vanish : (n k : ℕ) → mulK k (0ₖ n) ≡ 0ₖ n
  vanish n zero = refl
  vanish n (suc k) = lUnitₖ n _ ∙ vanish n k

  module _ {A : Type₀} where
    swap : (x y : coHom 2 A) → x ⌣ y ≡ y ⌣ x
    swap x y = gradedComm'-⌣ 2 2 x y ∙ even _ ∙ transportRefl _
      where
      even : (b : coHom 4 A) → (-ₕ'^ 2 · 2) b ≡ b
      even = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂
        (funExt λ t → -ₖ'-gen-inl-left 2 2 tt (inl tt) (f t)))

    assoc : (l : ℕ) (x y : coHom 2 A) (z : coHom (suc l) A) →
      x ⌣ (y ⌣ z) ≡ (x ⌣ y) ⌣ z
    assoc l x y z = assoc-⌣ 2 2 (suc l) x y z
      ∙ cong (λ p → subst (λ k → coHom k A) p ((x ⌣ y) ⌣ z))
        (isSetℕ _ _ (sym (+'-assoc 2 2 (suc l))) refl) ∙ transportRefl _

    -- The two occurrences of the new letter cannot both contribute.
    expand : (l k : ℕ) (a b : coHom 2 A) (c : coHom (suc l) A)
      (d : coHom (2 +' (suc l)) A) (e : coHom (2 +' (2 +' (suc l))) A) →
      a ⌣ a ≡ 0ₕ 4 → b ⌣ c ≡ mul k d → b ⌣ d ≡ mul (suc k) e →
      (a +ₕ b) ⌣ ((a ⌣ c) +ₕ d) ≡ mul (suc k) ((a ⌣ d) +ₕ e)
    expand l k a b c d e aa bc bd =
      rightDistr-⌣ 2 _ a b _
      ∙ cong₂ _+ₕ_ (leftDistr-⌣ 2 _ a _ _
        ∙ cong (_+ₕ t) (assoc l a a c ∙ cong (_⌣ c) aa ∙ 0ₕ-⌣ 4 _ c) ∙ lUnitₕ _ t)
        (leftDistr-⌣ 2 _ b _ _ ∙ cong₂ _+ₕ_
          (assoc l b a c ∙ cong (_⌣ c) (swap b a) ∙ sym (assoc l a b c)
            ∙ cong (a ⌣_) bc ∙ right 2 _ k a d) bd)
      ∙ assocₕ _ t (mul k t) (mul (suc k) e)
      ∙ sym (ℤ·isHom (pos (suc k)) (coHomGroup _ A) t e)
      where
      t = a ⌣ d

quartic : W → coHomK 8
quartic J.[] = 0ₖ 8
quartic (x J.∷ w) = (u x ⌣ₖ cubic w) +ₖ quartic w
quartic (J.unit w i) = (sym (lUnitₖ 8 (quartic w)) ∙ cong (_+ₖ quartic w)
  (sym (0ₖ-⌣ₖ 2 6 (cubic w)))) i

quintic : W → coHomK 10
quintic J.[] = 0ₖ 10
quintic (x J.∷ w) = (u x ⌣ₖ quartic w) +ₖ quintic w
quintic (J.unit w i) = (sym (lUnitₖ 10 (quintic w)) ∙ cong (_+ₖ quintic w)
  (sym (0ₖ-⌣ₖ 2 8 (quartic w)))) i

Power : (n : ℕ) → ℕ → (W → coHomK n) → (W → coHomK (2 +' n)) → Type₁
Power n k f g = {A : Type₀} (v : A → W) →
  ST.∣ (λ t → linear (v t)) ∣₂ ⌣ ST.∣ (λ t → f (v t)) ∣₂ ≡
  mul k ST.∣ (λ t → g (v t)) ∣₂

private
  module Prove (n k : ℕ) (f : W → coHomK n) (g : W → coHomK (2 +' n)) where
    F : W → coHomK (2 +' n)
    F w = linear w ⌣ₖ f w
    G : W → coHomK (2 +' n)
    G w = mulK k (g w)
    module I = Ind.On (S₊∙ 2) (2 +' n) F G
    Law : {A : Type₀} → (A → W) → Type₀
    Law v = ST.∣ (λ t → linear (v t)) ∣₂ ⌣ ST.∣ (λ t → f (v t)) ∣₂ ≡
      mul k ST.∣ (λ t → g (v t)) ∣₂

    all : g J.[] ≡ 0ₖ (2 +' n) →
      ({A : Type₀} (x : A → S) (v : A → W) → Law v → Law (λ t → x t J.∷ v t)) →
      Power n k f g
    all base step {A} v = cong (ST.map (λ h a → h (v a))) (I.induction nil-law go) ∙ sym (rep v)
      where
      nil-law : F J.[] ≡ G J.[]
      nil-law = 0ₖ-⌣ₖ 2 n (f J.[]) ∙ sym (cong (mulK k) base ∙ vanish _ k)
      rep : {B : Type₀} (w : B → W) →
        mul k ST.∣ (λ t → g (w t)) ∣₂ ≡ ST.∣ (λ t → G (w t)) ∣₂
      rep w = represented _ k (λ t → g (w t))
      go : {B : Type₀} (x : B → S) (w : B → W) → I.Law w → I.Law (λ t → x t J.∷ w t)
      go x w h = step x w (h ∙ sym (rep w)) ∙ rep (λ t → x t J.∷ w t)

  module Square = Prove 2 2 linear quadratic

  cons : {A : Type₀} (x : A → S) (v : A → W) → Square.Law v →
    Square.Law (λ t → x t J.∷ v t)
  cons {A} x v law = rightDistr-⌣ 2 2 a b (a +ₕ b)
    ∙ cong₂ _+ₕ_ (leftDistr-⌣ 2 2 a a b
      ∙ cong (_+ₕ ab) (cong ST.∣_∣₂ (funExt λ t → sq (x t))) ∙ lUnitₕ 4 ab)
      (leftDistr-⌣ 2 2 b a b ∙ cong₂ _+ₕ_ (swap b a) law)
    ∙ assocₕ 4 ab ab (mul 2 c)
    ∙ cong (_+ₕ mul 2 c) (cong (ab +ₕ_) (sym (rUnitₕ 4 ab)))
    ∙ sym (ℤ·isHom (pos 2) (coHomGroup 4 A) ab c)
    where
    a = ST.∣ (λ t → u (x t)) ∣₂
    b = ST.∣ (λ t → linear (v t)) ∣₂
    c = ST.∣ (λ t → quadratic (v t)) ∣₂
    ab = a ⌣ b

abstract
  square : Power 2 2 linear quadratic
  square = Square.all refl cons

  third : Power 4 3 quadratic cubic
  third = Prove.all 4 3 quadratic cubic refl λ x v →
    expand 1 2 ST.∣ (λ t → u (x t)) ∣₂ _ _ _ _
      (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (square v)

  fourth : Power 6 4 cubic quartic
  fourth = Prove.all 6 4 cubic quartic refl λ x v →
    expand 3 3 ST.∣ (λ t → u (x t)) ∣₂ _ _ _ _
      (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (third v)

  fifth : Power 8 5 quartic quintic
  fifth = Prove.all 8 5 quartic quintic refl λ x v →
    expand 5 4 ST.∣ (λ t → u (x t)) ∣₂ _ _ _ _
      (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (fourth v)
