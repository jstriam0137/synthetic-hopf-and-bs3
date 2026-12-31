{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MeridianFibre where

-- The fibre of the suspension unit, with meridians instead of
-- based loops. This makes its action on maps strictly functorial.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)

Constant : {X Y : Type₀} → (X → Y) → Type₀
Constant {X} {Y} f = Σ[ y ∈ Y ] ((x : X) → f x ≡ y)

module At (D : Pointed₀) where
  Y = typ D
  d = pt D
  M = north {A = Y} ≡ south
  r = merid d
  F : Pointed₀
  F = (Σ[ y ∈ Y ] (merid y ≡ r)) , (d , refl)
  project : F →∙ D
  project = fst , refl

  module Across {A : Type₀} (x : A → Y) (p : (a : A) → x a ≡ d)
    (q : (a : A) → merid (x a) ≡ r) where

    line : A → typ F
    line a = x a , q a

    face : A → r ≡ r
    face a = sym (cong merid (p a)) ∙ q a

    W : Susp A → M
    W north = r
    W south = r
    W (merid a i) = face a i

    private
      back : (a : A) → line a ≡ (d , face a)
      back a = cong (x a ,_) (lUnit (q a)) ∙ ΣPathP (p a , λ i → (λ j → merid (p a (i ∧ ~ j))) ∙ q a)

      end : (a : A) → typ F → typ F
      end a (y , v) = y , v ∙ face a

    abstract
      collapses : (t : Susp A → Y) (e : (v : Susp A) → merid (t v) ≡ W v) →
        pt F ≡ (t north , e north) → Constant line
      collapses t e k = (t south , e south) , λ a → back a
        ∙ cong (d ,_) (lUnit (face a)) ∙ cong (end a) k
        ∙ along a ∙ cong (t south ,_) (sym (rUnit (e south)))
        where
        along : (a : A) → end a (t north , e north) ≡ (t south , e south ∙ refl)
        along a i = t (merid a i) , e (merid a i) ∙ (λ j → face a (i ∨ j))
