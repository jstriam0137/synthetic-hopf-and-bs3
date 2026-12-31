{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module GroupFibreTranslation where

-- A point of a homomorphism fibre identifies it with the kernel.
-- If a second homomorphism is fixed as well, the freedom shrinks
-- to the common kernel. No commutativity or finiteness is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open IsGroupHom

module Along {G H : Group₀} (f : GroupHom G H) (x : fst H) where
  module A = GroupStr (snd G)
  module B = GroupStr (snd H)
  Fibre = Σ[ z ∈ fst G ] fst f z ≡ x
  K = kerGroup f

  module At (a : Fibre) where
    private
      h : Iso (fst K) Fibre
      fst (Iso.fun h v) = fst v A.· fst a
      snd (Iso.fun h v) = pres· (snd f) (fst v) (fst a)
        ∙ cong₂ B._·_ (snd v) (snd a) ∙ B.·IdL _
      fst (Iso.inv h u) = fst u A.· A.inv (fst a)
      snd (Iso.inv h u) = pres· (snd f) (fst u) _ ∙ cong₂ B._·_ (snd u)
        (presinv (snd f) (fst a) ∙ cong B.inv (snd a)) ∙ B.·InvR _
      Iso.sec h u = Σ≡Prop (λ _ → B.is-set _ _)
        (sym (A.·Assoc _ _ _) ∙ cong (fst u A.·_) (A.·InvL _) ∙ A.·IdR _)
      Iso.ret h v = kerGroup≡ f
        (sym (A.·Assoc _ _ _) ∙ cong (fst v A.·_) (A.·InvR _) ∙ A.·IdR _)

    translation : fst K ≃ Fibre
    translation = isoToEquiv h

    labelled : {L : Group₀} → GroupEquiv L K → fst L ≃ Fibre
    labelled e = compEquiv (fst e) translation

  module With {X : Group₀} (p : GroupHom G X) where
    module V = GroupStr (snd X)
    pair : GroupHom G (DirProd H X)
    pair = (λ z → fst f z , fst p z) , makeIsGroupHom (λ u v →
      ≡-× (pres· (snd f) u v) (pres· (snd p) u v))

    read : GroupHom K X
    read = (λ z → fst p (fst z)) , makeIsGroupHom (λ u v → pres· (snd p) (fst u) (fst v))

    joint : Iso (fst (kerGroup read)) (fst (kerGroup pair))
    Iso.fun joint ((z , u) , v) = z , ≡-× u v
    Iso.inv joint (z , q) = (z , cong fst q) , cong snd q
    Iso.sec joint _ = kerGroup≡ pair refl
    Iso.ret joint _ = kerGroup≡ read (kerGroup≡ f refl)
