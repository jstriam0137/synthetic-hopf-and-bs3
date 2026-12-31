{-# OPTIONS --safe --cubical --guardedness #-}
module MooreLiftRetraction where

-- A mod-p comparison into a Moore space splits as soon as the
-- p-division square lifts in the bottom degree and the next group
-- of the Moore space vanishes. No orientation of the source is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import MultipleLift using (Divides)
import MooreExtensionValue
import ConePostRestriction
open S using (∣_∣₂)

module At (m p : ℕ) (g : S₊∙ (suc m) →∙ S₊∙ (suc m))
  (degree : ∣ g ∣₂ ≡ pos p ℤ[ π'Gr m (S₊∙ (suc m)) ]· ∣ idfun∙ _ ∣₂) where
  module M = MooreExtensionValue.At m p g degree
  open M using (Y; i)
  module B = M.Into Y

  module Along {X : Pointed₀} (q : X →∙ Y) (div : Divides p (π'∘∙Hom m q))
    (kill : (w : fst (π'Gr (suc m) Y)) → w ≡ 1π' _) where
    private
      module L = M.Into X using (extend)
      module R = ConePostRestriction.Along g (idfun∙ Y) (λ w → kill ∣ idfun∙ Y ∘∙ w ∣₂) using (agree)
      u = π'∘∙Hom m q

      abstract
        same : (f : Y →∙ Y) → ∣ f ∘∙ i ∣₂ ≡ ∣ idfun∙ Y ∘∙ i ∣₂ → ∣ f ∣₂ ≡ ∣ idfun∙ Y ∣₂
        same f e = cong ∣_∣₂ (sym (∘∙-idʳ f)) ∙ R.agree f (idfun∙ Y) e
          ∙ cong ∣_∣₂ (∘∙-idʳ (idfun∙ Y))

    abstract
      section : T.∥ Σ[ s ∈ (Y →∙ X) ] ∣ q ∘∙ s ∣₂ ≡ ∣ idfun∙ Y ∣₂ ∥₁
      section = T.rec T.squash₁ (λ { (v , t , r) → T.map
        (λ { (s , a) → s , same (q ∘∙ s)
          (cong ∣_∣₂ (∘∙-assoc q s i) ∙ cong (fst u) a ∙ r) }) (L.extend v t) })
        (div (1π' _) ∣ idfun∙ Y ∘∙ i ∣₂ (B.restrict (idfun∙ Y) ∙ sym (IsGroupHom.pres1 (snd u))))

    abstract
      split : (n : ℕ) (x : fst (π'Gr n Y)) (s : Y →∙ X) → ∣ q ∘∙ s ∣₂ ≡ ∣ idfun∙ Y ∣₂ →
        fst (π'∘∙Hom n q) (fst (π'∘∙Hom n s) x) ≡ x
      split n x s e = go x
        where
        go : (y : fst (π'Gr n Y)) → fst (π'∘∙Hom n q) (fst (π'∘∙Hom n s) y) ≡ y
        go = S.elim (λ _ → S.isSetPathImplicit) λ h →
          cong ∣_∣₂ (sym (∘∙-assoc q s h)) ∙ cong (S.map (_∘∙ h)) e ∙ cong ∣_∣₂ (∘∙-idʳ h)
