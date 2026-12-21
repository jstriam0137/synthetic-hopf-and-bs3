{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CoextensionHomotopy where

-- For a fixed null composite g h, postcompose a coextension of h
-- through the cone of g. Only the image of the difference loop under
-- the bottom restriction of the test map can affect the result.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HigherStems.TodaNullVariation using (module Adjunct; module Post)
import Toda

private
  cancel : {X : Type₀} {x y : X} (p q : x ≡ y) → sym p ∙ q ≡ refl → p ≡ q
  cancel p q e = rUnit p ∙ cong (p ∙_) (sym e) ∙ assoc p (sym p) q
    ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

  conjugate : {X : Type₀} {x y : X} (t : x ≡ y) (r : x ≡ x) → sym t ∙ r ∙ t ≡ refl → r ≡ refl
  conjugate {x = x} = J (λ y t → (r : x ≡ x) → sym t ∙ r ∙ t ≡ refl → r ≡ refl)
    (λ r e → rUnit r ∙ lUnit (r ∙ refl) ∙ e)

module Postcompose {A B D : Pointed₀} (f : B →∙ D) where
  module R = Adjunct A B
  module V = Adjunct A D
  module F = Post A f

  opaque
    forget : {u : A →∙ B} (p q : u ≡ const∙ _ _) →
      ∣ f ∘∙ R.map (sym p ∙ q) ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      T.∥ cong (f ∘∙_) p ≡ cong (f ∘∙_) q ∥₁
    forget p q e = T.map (λ z → cancel _ _ (sym (cong-∙ (f ∘∙_) (sym p) q)
        ∙ conjugate (snd (post∘∙ A f)) (cong (f ∘∙_) (sym p ∙ q)) z))
      (V.null-loop (F.loop (sym p ∙ q)) (cong ∣_∣₂ (sym (F.natural (sym p ∙ q))) ∙ e))

module Compare {m n : ℕ} {B : Pointed₀} (g : S₊∙ (suc n) →∙ B)
  (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  module C = PointedArrow g
  module J = Toda.Triple (idfun∙ B) g h
  X = S₊∙ (suc m)
  module R = Adjunct X B

  module At {D : Pointed₀} (f : C.Cofiber →∙ D) where
    bottom = f ∘∙ C.quotient
    private
      same : (p q : J.Right) → cong (bottom ∘∙_) p ≡ cong (bottom ∘∙_) q →
        f ∘∙ J.coextension p ≡ f ∘∙ J.coextension q
      same p q w = ΣPathP (funExt eq , refl)
        where
        mer : (r : J.Right) (x : typ X) →
          cong (fst (f ∘∙ J.coextension r)) (merid x) ≡
          cong (fst f) (P.push (fst h x)) ∙ cong (λ u → fst u x) (cong (bottom ∘∙_) r)
        mer r x = cong-∙ (fst f) (P.push (fst h x))
          (cong (fst C.quotient) (cong (λ u → fst u x) r))
        eq : (x : S₊ (suc (suc m))) →
          fst (f ∘∙ J.coextension p) x ≡ fst (f ∘∙ J.coextension q) x
        eq north = refl
        eq south = refl
        eq (merid x i) j = (mer p x ∙ cong (λ z → cong (fst f) (P.push (fst h x))
          ∙ cong (λ u → fst u x) z) w ∙ sym (mer q x)) j i

    opaque
      variation : (p q : J.Right) →
        ∣ bottom ∘∙ R.map (sym p ∙ q) ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
        ∣ f ∘∙ J.coextension p ∣₂ ≡ ∣ f ∘∙ J.coextension q ∣₂
      variation p q z = T.rec (ST.squash₂ _ _) (λ w → cong ∣_∣₂ (same p q w))
        (Postcompose.forget bottom p q z)
