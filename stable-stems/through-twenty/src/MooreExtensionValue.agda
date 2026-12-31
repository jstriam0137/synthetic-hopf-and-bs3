{-# OPTIONS --safe --cubical --guardedness #-}
module MooreExtensionValue where

-- For a Moore pair, a p-torsion bottom class always extends.  If k
-- kills the next homotopy group, postcomposition by k on any such
-- extension is determined by the bottom class alone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import ConePostRestriction
open S using (∣_∣₂)

module At (m p : ℕ) (g : S₊∙ (suc m) →∙ S₊∙ (suc m))
  (degree : ∣ g ∣₂ ≡ pos p ℤ[ π'Gr m (S₊∙ (suc m)) ]· ∣ idfun∙ _ ∣₂) where
  module C = PointedArrow g
    using (Cofiber; quotient; quotient-null; specified-extension; specified-extension-codomain)
  Y = C.Cofiber
  i = C.quotient

  module Into (D : Pointed₀) where
    L = π'Gr m D

    Extension : fst L → Type₀
    Extension x = Σ[ f ∈ (Y →∙ D) ] ∣ f ∘∙ i ∣₂ ≡ x

    abstract
      restrict : (f : Y →∙ D) → pos p ℤ[ L ]· ∣ f ∘∙ i ∣₂ ≡ 1π' _
      restrict f = sym (cong (fst (π'∘∙Hom m (f ∘∙ i))) degree
        ∙ homPresℤ· (π'∘∙Hom m (f ∘∙ i)) ∣ idfun∙ _ ∣₂ (pos p)
        ∙ cong (pos p ℤ[ L ]·_) (cong ∣_∣₂ (∘∙-idˡ (f ∘∙ i))))
        ∙ cong ∣_∣₂ (∘∙-assoc f i g ∙ cong (f ∘∙_) C.quotient-null ∙ snd (post∘∙ _ f))

      extend : (x : fst L) → pos p ℤ[ L ]· x ≡ 1π' _ → T.∥ Extension x ∥₁
      extend = S.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
        λ u e → T.map (λ q → C.specified-extension u q ,
          cong ∣_∣₂ (C.specified-extension-codomain u q))
          (Iso.fun S.PathIdTrunc₀Iso (cong (fst (π'∘∙Hom m u)) degree
            ∙ homPresℤ· (π'∘∙Hom m u) ∣ idfun∙ _ ∣₂ (pos p)
            ∙ cong (pos p ℤ[ L ]·_) (cong ∣_∣₂ (∘∙-idˡ u)) ∙ e))

    module Along {E : Pointed₀} (k : D →∙ E)
      (kill : (w : fst (π'Gr (suc m) D)) → fst (π'∘∙Hom (suc m) k) w ≡ 1π' _) where
      private
        module R = ConePostRestriction.Along g k (λ w → kill ∣ w ∣₂) using (agree)
        pick : {x : fst L} → Extension x → S.∥ Y →∙ E ∥₂
        pick (f , _) = ∣ k ∘∙ f ∣₂

        same : {x : fst L} → (u v : Extension x) → pick u ≡ pick v
        same (f , a) (h , b) = R.agree f h (a ∙ sym b)

      module On (x : fst L) (order : pos p ℤ[ L ]· x ≡ 1π' _) where
        select : T.∥ Extension x ∥₁ → S.∥ Y →∙ E ∥₂
        select = T.rec→Set S.squash₂ pick same

        chosen : S.∥ Y →∙ E ∥₂
        chosen = select (extend x order)

        abstract
          computes : (f : Y →∙ D) → ∣ f ∘∙ i ∣₂ ≡ x → chosen ≡ ∣ k ∘∙ f ∣₂
          computes f a = cong select (T.squash₁ (extend x order) T.∣ f , a ∣₁)

        module Evaluate (n : ℕ) (u : fst (π'Gr n Y)) where
          read : S.∥ Y →∙ E ∥₂ → fst (π'Gr n E)
          read = S.rec S.squash₂ (λ h → fst (π'∘∙Hom n h) u)
          value = read chosen

          abstract
            formula : (f : Y →∙ D) → ∣ f ∘∙ i ∣₂ ≡ x →
              value ≡ fst (π'∘∙Hom n k) (fst (π'∘∙Hom n f) u)
            formula f a = cong read (computes f a) ∙ compose u
              where
              compose : (v : fst (π'Gr n Y)) → fst (π'∘∙Hom n (k ∘∙ f)) v ≡
                fst (π'∘∙Hom n k) (fst (π'∘∙Hom n f) v)
              compose = S.elim (λ _ → S.isSetPathImplicit) λ h → cong ∣_∣₂ (∘∙-assoc k f h)
