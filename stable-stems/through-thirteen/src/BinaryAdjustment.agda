{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryAdjustment where

-- A binary coordinate detecting an exact kernel singles out a lift
-- with coordinate zero. Its image under another homomorphism stays
-- fixed whenever that homomorphism kills the correcting element.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×2)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono; compGroupHom)
open IsGroupHom

C₂ = ℤGroup/ 2
module At {A B C D : Group₀} (E : GroupHom A B) (H : GroupHom B C) (S : GroupHom B D)
   (exact : (x : fst B) → isInKer H x → isInIm E x)
   (d : GroupHom B C₂) (detects : isInjective (compGroupHom E d))
   (a : fst A) (live : ¬ (a ≡ GroupStr.1g (snd A)))
   (kH : isInKer H (fst E a)) (kS : isInKer S (fst E a)) where
  private
    module X = GroupStr (snd B)
    module Y = GroupStr (snd C)
    module Z = GroupStr (snd D)
    b = fst E a

    read : GroupHom B (DirProd C₂ C)
    read = (λ x → fst d x , fst H x) , makeIsGroupHom
      (λ x y → ≡-× (pres· (snd d) x y) (pres· (snd H) x y))

    opaque
      mono : isInjective read
      mono x q = T.rec (X.is-set _ _) (λ { (v , t) → sym t
        ∙ cong (fst E) (detects v (cong (fst d) t ∙ cong fst q)) ∙ pres1 (snd E) })
        (exact x (cong snd q))

  opaque
    bit : fst d b ≡ (1 , tt)
    bit = cases (fst d b) refl
      where
      cases : (i : Fin 2) → fst d b ≡ i → i ≡ (1 , tt)
      cases (0 , _) p = Empty.rec (live (detects a p))
      cases (1 , _) _ = refl
      cases (2 , ()) _

    distinguish : (x y : fst B) → fst d x ≡ fst d y → fst H x ≡ fst H y → x ≡ y
    distinguish x y p q = isInjective→isMono read mono {x} {y} (≡-× p q)

  module For (u : fst C) (v : fst D) where
    Lifts = Σ[ x ∈ fst B ] (fst S x ≡ v) × (fst H x ≡ u)
    Normal = Σ[ x ∈ fst B ] (fst S x ≡ v) × (fst H x ≡ u) × isInKer d x

    opaque
      unique : isProp Normal
      unique (x , _ , p , q) (y , _ , r , s) = Σ≡Prop
        (λ _ → isProp×2 (Z.is-set _ _) (Y.is-set _ _) (GroupStr.is-set (snd C₂) _ _))
        (distinguish x y (q ∙ sym s) (p ∙ sym r))

      adjust : Lifts → Normal
      adjust (x , p , q) = step (fst d x) refl
        where
        step : (i : Fin 2) → fst d x ≡ i → Normal
        step (0 , _) t = x , p , q , t
        step (1 , _) t = (x X.· b) ,
          (pres· (snd S) x b ∙ cong₂ Z._·_ p kS ∙ Z.·IdR _) ,
          (pres· (snd H) x b ∙ cong₂ Y._·_ q kH ∙ Y.·IdR _) ,
          (pres· (snd d) x b ∙ cong₂ (GroupStr._·_ (snd C₂)) t bit)
        step (2 , ()) _

      choose : T.∥ Lifts ∥₁ → Normal
      choose = T.rec unique adjust
