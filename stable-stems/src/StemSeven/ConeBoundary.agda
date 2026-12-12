{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ConeBoundary where

-- An explicit lift along an attaching map from a null connecting class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.CellCollapse
import StemSeven.CubeSuspension as S

module On (n : ℕ) {A B : Type₀} (w : A → B) where
  k = suc n
  open S.On n A using (up)

  up-add : (f g : A → coHomK k) → up (λ x → f x +ₖ g x) ≡ (λ z → up f z +ₖ up g z)
  up-add f g = funExt λ
      { north → refl
      ; south → refl
      ; (merid x i) j → (Kn→ΩKn+1-hom k (f x) (g x)
          ∙ ∙≡+₂ n (Kn→ΩKn+1 k (f x)) (Kn→ΩKn+1 k (g x))) j i }

  δ : GroupHom (coHomGr k A) (coHomGr (suc k) (P.cofib w))
  fst δ = ST.map λ f → up f ∘ collapse
  snd δ = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    λ f g → cong ST.∣_∣₂ (cong (λ h → h ∘ collapse {u = w}) (up-add f g)))

  private
    Fill : coHom k A → Type₀
    Fill a = Σ[ g ∈ (B → coHomK k) ] ST.∣ g ∘ w ∣₂ ≡ a

    extend : (f : A → coHomK k) → (up f ∘ collapse {u = w}) ≡ (λ _ → 0ₖ (suc k)) →
      Fill ST.∣ f ∣₂
    extend f H = (λ y → ΩKn+1→Kn k (p ∙∙ refl ∙∙ sym (q y))) ,
      cong ST.∣_∣₂ (funExt λ x → cong (ΩKn+1→Kn k) (sym (square x))
        ∙ Iso.ret (Iso-Kn-ΩKn+1 k) (f x))
      where
      p : 0ₖ (suc k) ≡ 0ₖ (suc k)
      p i = H i (P.inl tt)
      q : (y : B) → 0ₖ (suc k) ≡ 0ₖ (suc k)
      q y i = H i (P.inr y)
      square : (x : A) → Kn→ΩKn+1 k (f x) ≡ p ∙∙ refl ∙∙ sym (q (w x))
      square x = doubleCompPath-filler refl (Kn→ΩKn+1 k (f x)) refl
        ∙ λ i → (λ j → p (i ∧ j)) ∙∙ (λ j → H i (P.push x j)) ∙∙ (λ j → q (w x) (i ∧ ~ j))

  abstract
    exact : (a : coHom k A) → fst δ a ≡ 0ₕ (suc k) → T.∥ Fill a ∥₁
    exact = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
      λ f p → T.map (extend f) (Iso.fun ST.PathIdTrunc₀Iso p)
