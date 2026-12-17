{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhDividedPower where

-- The next divided power on ΩS³. The linear multiplication law
-- is the seventh step of StemSeven.JamesPowers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ; module PlusBis)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import JamesThreeLetterProduct using (linear)
open import StemSeven.JamesPowers using (S; W; u; mul; mulK; represented; right; quintic; Power)
import StemSeven.JamesInduction as Ind

open import NineJamesPowers using (sextic; sixth)

septic : W → coHomK 14
septic J.[] = 0ₖ 14
septic (x J.∷ w) = (u x ⌣ₖ sextic w) +ₖ septic w
septic (J.unit w i) = (sym (lUnitₖ 14 (septic w)) ∙ cong (_+ₖ septic w)
  (sym (0ₖ-⌣ₖ 2 12 (sextic w)))) i

private
  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 4
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 2} {m = 2})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 2 2 (u (merid a j)) t)) k i

  vanish : (k : ℕ) → mulK k (0ₖ 14) ≡ 0ₖ 14
  vanish zero = refl
  vanish (suc k) = lUnitₖ 14 _ ∙ vanish k

  module _ {A : Type₀} where
    swap : (x y : coHom 2 A) → x ⌣ y ≡ y ⌣ x
    swap x y = gradedComm'-⌣ 2 2 x y ∙ even _ ∙ transportRefl _
      where
      even : (b : coHom 4 A) → (-ₕ'^ 2 · 2) b ≡ b
      even = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂
        (funExt λ t → -ₖ'-gen-inl-left 2 2 tt (inl tt) (f t)))

    expand : (a b : coHom 2 A) (c : coHom 10 A) (d : coHom 12 A) (e : coHom 14 A) →
      a ⌣ a ≡ 0ₕ 4 → b ⌣ c ≡ mul 6 d → b ⌣ d ≡ mul 7 e →
      (a +ₕ b) ⌣ ((a ⌣ c) +ₕ d) ≡ mul 7 ((a ⌣ d) +ₕ e)
    expand a b c d e aa bc bd =
      rightDistr-⌣ 2 12 a b _
      ∙ cong₂ _+ₕ_ (leftDistr-⌣ 2 12 a _ _
        ∙ cong (_+ₕ t) (assoc a a c ∙ cong (_⌣ c) aa ∙ 0ₕ-⌣ 4 10 c) ∙ lUnitₕ 14 t)
        (leftDistr-⌣ 2 12 b _ _ ∙ cong₂ _+ₕ_
          (assoc b a c ∙ cong (_⌣ c) (swap b a) ∙ sym (assoc a b c)
            ∙ cong (a ⌣_) bc ∙ right 2 12 6 a d) bd)
      ∙ assocₕ 14 t (mul 6 t) (mul 7 e)
      ∙ sym (ℤ·isHom (pos 7) (coHomGroup 14 A) t e)
      where
      t = a ⌣ d
      assoc : (x y : coHom 2 A) (z : coHom 10 A) → x ⌣ (y ⌣ z) ≡ (x ⌣ y) ⌣ z
      assoc x y z = assoc-⌣ 2 2 10 x y z
        ∙ cong (λ p → subst (λ k → coHom k A) p ((x ⌣ y) ⌣ z))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 10)) refl) ∙ transportRefl _

  module I = Ind.On (S₊∙ 2) 14 (λ w → linear w ⌣ₖ sextic w) (λ w → mulK 7 (septic w))

  go : {A : Type₀} (x : A → S) (v : A → W) → I.Law v → I.Law (λ t → x t J.∷ v t)
  go x v h = expand ST.∣ (λ t → u (x t)) ∣₂ ST.∣ (λ t → linear (v t)) ∣₂
    ST.∣ (λ t → quintic (v t)) ∣₂ ST.∣ (λ t → sextic (v t)) ∣₂ ST.∣ (λ t → septic (v t)) ∣₂
    (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (sixth v)
    (h ∙ sym (represented 14 7 (λ t → septic (v t))))
    ∙ represented 14 7 (λ t → septic (x t J.∷ v t))

abstract
  seventh : Power 12 7 sextic septic
  seventh v = cong (ST.map (λ f a → f (v a)))
    (I.induction (0ₖ-⌣ₖ 2 12 (0ₖ 12) ∙ sym (vanish 7)) go)
    ∙ sym (represented 14 7 (λ t → septic (v t)))
