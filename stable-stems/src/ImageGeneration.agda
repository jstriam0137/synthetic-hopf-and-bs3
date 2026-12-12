{-# OPTIONS --safe --cubical --guardedness #-}
module ImageGeneration where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as T

Image : {A B : Type₀} → (A → B) → B → Type₀
Image {A} f y = T.∥ Σ A (λ x → f x ≡ y) ∥₁

Onto : {A B : Type₀} → (A → B) → Type₀
Onto f = ∀ y → Image f y

-- Lift along q; use a b-column to remove the p-coordinate of that lift.
module _ {G H K : Group ℓ-zero} (p : GroupHom G H) (q : GroupHom G K)
         {A B : Type₀} (a : A → fst G) (b : B → fst G) where
  private
    module G = GroupStr (snd G)
    module H = GroupStr (snd H)
    module K = GroupStr (snd K)
    module P = IsGroupHom (snd p)
    module Q = IsGroupHom (snd q)

  onto-from-other-column :
       isSurjective q
     → ((u : fst G) → isInKer p u → Image a u)
     → ((t : B) → isInKer q (b t))
     → Onto (λ t → fst p (b t))
     → Onto (λ s → fst q (a s))
  onto-from-other-column q-onto ker-p q-kills b-onto y = T.rec T.squash₁
    (λ { (x , qx=y) → T.rec T.squash₁ (λ { (t , pt=px) → adjust x qx=y t pt=px })
                          (b-onto (fst p x)) }) (q-onto y)
    where
    adjust : (x : fst G) → fst q x ≡ y → (t : B) → fst p (b t) ≡ fst p x
         → Image (λ s → fst q (a s)) y
    adjust x qx=y t pt=px = T.map (λ { (s , path) → s , cong (fst q) path ∙ qd ∙ qx=y })
                                (ker-p d pd)
      where
      d = x G.· G.inv (b t)
      pd : isInKer p d
      pd = P.pres· x (G.inv (b t))
        ∙ cong (fst p x H.·_) (P.presinv (b t) ∙ cong H.inv pt=px)
        ∙ H.·InvR (fst p x)
      qd : fst q d ≡ fst q x
      qd = Q.pres· x (G.inv (b t))
        ∙ cong (fst q x K.·_) (Q.presinv (b t) ∙ cong K.inv (q-kills t) ∙ GroupTheory.inv1g K)
        ∙ K.·IdR (fst q x)
