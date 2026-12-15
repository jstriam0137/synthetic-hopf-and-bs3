{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesPowers where

-- The next divided power on ΩS³. The linear multiplication law
-- is the sixth step of StemSeven.JamesPowers.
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
open import StemSeven.JamesPowers using (S; W; u; mul; mulK; represented; right; quartic; quintic; fifth; Power)
import StemSeven.JamesInduction as Ind

sextic : W → coHomK 12
sextic J.[] = 0ₖ 12
sextic (x J.∷ w) = (u x ⌣ₖ quintic w) +ₖ sextic w
sextic (J.unit w i) = (sym (lUnitₖ 12 (sextic w)) ∙ cong (_+ₖ sextic w)
  (sym (0ₖ-⌣ₖ 2 10 (quintic w)))) i

private
  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 4
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 2} {m = 2})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 2 2 (u (merid a j)) t)) k i

  vanish : (k : ℕ) → mulK k (0ₖ 12) ≡ 0ₖ 12
  vanish zero = refl
  vanish (suc k) = lUnitₖ 12 _ ∙ vanish k

  module _ {A : Type₀} where
    swap : (x y : coHom 2 A) → x ⌣ y ≡ y ⌣ x
    swap x y = gradedComm'-⌣ 2 2 x y ∙ even _ ∙ transportRefl _
      where
      even : (b : coHom 4 A) → (-ₕ'^ 2 · 2) b ≡ b
      even = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂
        (funExt λ t → -ₖ'-gen-inl-left 2 2 tt (inl tt) (f t)))

    expand : (a b : coHom 2 A) (c : coHom 8 A) (d : coHom 10 A) (e : coHom 12 A) →
      a ⌣ a ≡ 0ₕ 4 → b ⌣ c ≡ mul 5 d → b ⌣ d ≡ mul 6 e →
      (a +ₕ b) ⌣ ((a ⌣ c) +ₕ d) ≡ mul 6 ((a ⌣ d) +ₕ e)
    expand a b c d e aa bc bd =
      rightDistr-⌣ 2 10 a b _
      ∙ cong₂ _+ₕ_ (leftDistr-⌣ 2 10 a _ _
        ∙ cong (_+ₕ t) (assoc a a c ∙ cong (_⌣ c) aa ∙ 0ₕ-⌣ 4 8 c) ∙ lUnitₕ 12 t)
        (leftDistr-⌣ 2 10 b _ _ ∙ cong₂ _+ₕ_
          (assoc b a c ∙ cong (_⌣ c) (swap b a) ∙ sym (assoc a b c)
            ∙ cong (a ⌣_) bc ∙ right 2 10 5 a d) bd)
      ∙ assocₕ 12 t (mul 5 t) (mul 6 e)
      ∙ sym (ℤ·isHom (pos 6) (coHomGroup 12 A) t e)
      where
      t = a ⌣ d
      assoc : (x y : coHom 2 A) (z : coHom 8 A) → x ⌣ (y ⌣ z) ≡ (x ⌣ y) ⌣ z
      assoc x y z = assoc-⌣ 2 2 8 x y z
        ∙ cong (λ p → subst (λ k → coHom k A) p ((x ⌣ y) ⌣ z))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 8)) refl) ∙ transportRefl _

  module I = Ind.On (S₊∙ 2) 12 (λ w → linear w ⌣ₖ quintic w) (λ w → mulK 6 (sextic w))

  go : {A : Type₀} (x : A → S) (v : A → W) → I.Law v → I.Law (λ t → x t J.∷ v t)
  go x v h = expand ST.∣ (λ t → u (x t)) ∣₂ ST.∣ (λ t → linear (v t)) ∣₂
    ST.∣ (λ t → quartic (v t)) ∣₂ ST.∣ (λ t → quintic (v t)) ∣₂ ST.∣ (λ t → sextic (v t)) ∣₂
    (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (fifth v)
    (h ∙ sym (represented 12 6 (λ t → sextic (v t))))
    ∙ represented 12 6 (λ t → sextic (x t J.∷ v t))

abstract
  sixth : Power 10 6 quintic sextic
  sixth v = cong (ST.map (λ f a → f (v a)))
    (I.induction (0ₖ-⌣ₖ 2 10 (0ₖ 10) ∙ sym (vanish 6)) go)
    ∙ sym (represented 12 6 (λ t → sextic (v t)))
