{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighthDividedPower where

-- The leading-letter recurrence upgrades one integral coefficient
-- to the next. The dimension is independent of the coefficient.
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
open import StemSeven.JamesPowers using (S; W; u; mul; mulK; represented; right; Power)
open import SeventhDividedPower using (septic; seventh)
open import NineJamesPowers using (sextic)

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

module Next (l k : ℕ) (f : W → coHomK (suc l))
  (g : W → coHomK (2 +' suc l))
  (law : (x : S) (w : W) → g (x J.∷ w) ≡ (u x ⌣ₖ f w) +ₖ g w) where
  private
    m = 2 +' suc l
    n = 2 +' m

  word : W → coHomK n
  word J.[] = 0ₖ n
  word (x J.∷ w) = (u x ⌣ₖ g w) +ₖ word w
  word (J.unit w i) = (sym (lUnitₖ n (word w)) ∙ cong (_+ₖ word w)
    (sym (0ₖ-⌣ₖ 2 m (g w)))) i

  abstract
    coefficient : Power (suc l) k f g → Power m (suc k) g word
    coefficient prev = Prove.all m (suc k) g word refl λ x v h →
      cong (ST.∣ (λ t → linear (x t J.∷ v t)) ∣₂ ⌣_)
        (cong ST.∣_∣₂ (funExt λ t → law (x t) (v t)))
      ∙ expand l k ST.∣ (λ t → u (x t)) ∣₂ ST.∣ (λ t → linear (v t)) ∣₂
        ST.∣ (λ t → f (v t)) ∣₂ ST.∣ (λ t → g (v t)) ∣₂ ST.∣ (λ t → word (v t)) ∣₂
        (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (prev v) h

module Eight = Next 11 7 sextic septic (λ _ _ → refl)
octic : W → coHomK 16
octic = Eight.word

abstract
  eighth : Power 14 8 septic octic
  eighth = Eight.coefficient seventh
