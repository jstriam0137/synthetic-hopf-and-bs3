{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProductInclusion where

-- The first inclusion of a product has the p-lifting property if
-- the second factor has no p-torsion. The second group may be infinite.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP; ≡-×)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import PrimaryVanishing using (Free)
open import MultipleLift using (Divides)
open S using (∣_∣₂)

module At (X Y : Pointed₀) (n : ℕ) where
  ι : X →∙ (X ×∙ Y)
  ι = (λ x → x , pt Y) , refl
  inclusion = π'∘∙Hom n ι
  private
    A = π'Gr n X
    B = π'Gr n Y
    G = π'Gr n (X ×∙ Y)
    left = π'∘∙Hom {A = X ×∙ Y} {B = X} n (fst , refl)
    right = π'∘∙Hom {A = X ×∙ Y} {B = Y} n (snd , refl)
    pair : fst A → fst B → fst G
    pair = S.rec2 S.squash₂ λ x y →
      ∣ (λ z → fst x z , fst y z) , (λ i → snd x i , snd y i) ∣₂

    abstract
      recover : (y : fst G) → pair (fst left y) (fst right y) ≡ y
      recover = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂
        (ΣPathP (refl , λ i j →
          (rUnit (cong fst (snd g)) (~ i) j , rUnit (cong snd (snd g)) (~ i) j)))

      in-left : (x : fst A) → fst inclusion x ≡ pair x (1π' _)
      in-left = S.elim (λ _ → S.isSetPathImplicit) λ f → cong ∣_∣₂
        (ΣPathP (refl , sym (rUnit (λ i → snd f i , pt Y))))

      project-left : (x : fst A) (y : fst B) → fst left (pair x y) ≡ x
      project-left = S.elim2 (λ _ _ → S.isSetPathImplicit) λ f g →
        cong ∣_∣₂ (ΣPathP (refl , sym (rUnit (snd f))))

      project-right : (x : fst A) (y : fst B) → fst right (pair x y) ≡ y
      project-right = S.elim2 (λ _ _ → S.isSetPathImplicit) λ f g →
        cong ∣_∣₂ (ΣPathP (refl , sym (rUnit (snd g))))

      section : (x : fst A) → fst left (fst inclusion x) ≡ x
      section x = cong (fst left) (in-left x) ∙ project-left x _

      zero : (x : fst A) → fst right (fst inclusion x) ≡ 1π' _
      zero x = cong (fst right) (in-left x) ∙ project-right x _

  -- The product coordinates are the two ordinary projections.
  private
    projections : GroupEquiv G (DirProd A B)
    projections = ((_ , isoToIsEquiv (iso (λ z → fst left z , fst right z)
      (λ a → pair (fst a) (snd a)) (λ { (x , y) → ≡-× (project-left x y) (project-right x y) })
      recover)) , makeIsGroupHom λ x y → ≡-× (IsGroupHom.pres· (snd left) x y)
      (IsGroupHom.pres· (snd right) x y))

  pairing : GroupEquiv (DirProd A B) G
  pairing = invGroupEquiv projections

  abstract
    first : (x : fst A) → fst (fst pairing) (x , 1π' _) ≡ fst inclusion x
    first x = sym (in-left x)

    divide : (p : ℕ) → Free p B → Divides p inclusion
    divide p h x y e = T.∣ fst left y ,
      (sym (homPresℤ· left y (pos p)) ∙ cong (fst left) e ∙ section x) ,
      (in-left (fst left y) ∙ cong (pair (fst left y)) (sym (h (fst right y)
        (sym (homPresℤ· right y (pos p)) ∙ cong (fst right) e ∙ zero x))) ∙ recover y) ∣₁
