{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedCoset where

-- A merely inhabited family equal to a single coset defines an
-- actual point of the quotient. No representative is selected.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Relation.Binary.Base using (module BinaryRelation)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as Q
open IsGroupHom

module For {H G : Group₀} (d : GroupHom H G) where
  private
    module A = GroupStr (snd H)
    module B = GroupStr (snd G)
    D = fst d

  Same : fst G → fst G → Type₀
  Same x y = T.∥ Σ[ u ∈ fst H ] D u B.· x ≡ y ∥₁
  Quotient = fst G Q./ Same
  project : fst G → Quotient
  project x = Q.[ x ]

  private
    open BinaryRelation Same
    abstract
      relation : isEquivRel
      relation = equivRel
        (λ x → T.∣ A.1g , cong (B._· x) (pres1 (snd d)) ∙ B.·IdL x ∣₁)
        (λ x y → T.map λ { (u , t) → A.inv u ,
          cong₂ B._·_ (presinv (snd d) u) (sym t)
          ∙ B.·Assoc _ _ _ ∙ cong (B._· x) (B.·InvL _) ∙ B.·IdL _ })
        (λ x y z → T.map2 λ { (u , t) (v , s) → v A.· u ,
          cong (B._· x) (pres· (snd d) v u) ∙ sym (B.·Assoc _ _ _)
          ∙ cong (D v B.·_) t ∙ s })

  module Mark (P : fst G → Type₀) (prop : (x : fst G) → isProp (P x))
    (exists : T.∥ Σ[ x ∈ fst G ] P x ∥₁)
    (orbit : (x : fst G) → P x → (y : fst G) → P y ≡ Same x y) where
    private
      Point = Σ[ v ∈ Quotient ] T.∥ Σ[ x ∈ fst G ] Σ[ _ ∈ P x ] project x ≡ v ∥₁
      abstract
        unique : isProp Point
        unique (v , a) (w , b) = Σ≡Prop (λ _ → T.squash₁)
          (T.rec2 (Q.squash/ _ _) (λ { (x , m , t) (y , n , u) →
            sym t ∙ Q.eq/ x y (transport (orbit x m y) n) ∙ u }) a b)

        marked : Point
        marked = T.rec unique (λ { (x , t) → project x , T.∣ x , t , refl ∣₁ }) exists

    point : Quotient
    point = fst marked

    abstract
      detects : (x : fst G) → P x ≡ (project x ≡ point)
      detects x = hPropExt (prop x) (Q.squash/ _ _)
        (λ m → cong fst (unique (project x , T.∣ x , m , refl ∣₁) marked))
        (λ t → T.rec (prop x) (λ { (y , n , u) → transport (sym (orbit y n x))
          (Q.effective {R = Same} (λ _ _ → T.squash₁) relation y x (u ∙ sym t)) }) (snd marked))
