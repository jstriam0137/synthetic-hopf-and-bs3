{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicPlaneKernel where

-- A boundary that kills the final plane of C₄ ⊕ C₂² has cyclic image.
-- If the image already contains the first involution in another copy
-- of C₄ ⊕ C₂², then the latter plane survives in the quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import PlaneExtension using (C₄)
open import SplitKernel using (Klein)
open import KleinByKlein using (Model; two)
open IsGroupHom

plane : GroupHom Klein Model
plane = (λ v → fzero , v) , makeIsGroupHom (λ _ _ → refl)

line : GroupHom C₄ Model
line = (λ i → i , fzero , fzero) , makeIsGroupHom (λ _ _ → refl)

half : fst Model
half = fst line (2 , tt)

module At {W G : Group₀} (d f : GroupHom Model W) (p : GroupHom Model G)
  (mono : isMono f)
  (lift : (x : fst Model) → isInKer p x → isInIm d (fst f x))
  (off : (v : fst Klein) → isInKer d (fst plane v))
  (doubled : isInKer p half) where
  private
    module A = GroupStr (snd W)
    module B = GroupStr (snd Klein)
    h = compGroupHom line d
    u = fst f half
    b : Fin 4
    b = 2 , tt

    abstract
      hit : (x : fst Model) → isInKer p x → isInIm h (fst f x)
      hit x t = T.map (λ { ((i , v) , q) → i , sym (pres· (snd d) (fst line i) (fst plane v)
        ∙ cong (fst h i A.·_) (off v) ∙ A.·IdR _)
        ∙ cong (fst d) (≡-× (GroupStr.·IdR (snd C₄) i) (B.·IdL v)) ∙ q }) (lift x t)

      nz : ¬ (u ≡ A.1g)
      nz q = snotz (cong (λ x → fst (fst x)) (mono {half} (q ∙ sym (pres1 (snd f)))))

      van : (i : Fin 4) → Period 2 W (fst h i) →
        (fst h i ≡ A.1g) ⊎ (((fst h i ≡ fst h fone) × (fst h b ≡ A.1g)) ⊎ (fst h i ≡ fst h b))
      van (0 , _) t = inl (pres1 (snd h))
      van (1 , _) t = inr (inl (refl , homPresℤ· h fone (pos 2) ∙ t))
      van (2 , _) t = inr (inr refl)
      van (3 , _) t = inr (inl (pres· (snd h) fone b ∙ cong (fst h fone A.·_) r ∙ A.·IdR _ , r))
        where
        r : fst h b ≡ A.1g
        r = homPresℤ· h (3 , tt) (pos 2) ∙ t
      van (4 , ()) t

      single : (i j : Fin 4) → Period 2 W (fst h i) → Period 2 W (fst h j) →
        fst h j ≡ u → (fst h i ≡ A.1g) ⊎ (fst h i ≡ u)
      single i j a b r with van i a | van j b
      ... | inl t | _ = inl t
      ... | _ | inl t = Empty.rec (nz (sym r ∙ t))
      ... | inr (inl (v , t)) | inr (inl (w , _)) = inr (v ∙ sym w ∙ r)
      ... | inr (inl (_ , t)) | inr (inr w) = Empty.rec (nz (sym r ∙ w ∙ t))
      ... | inr (inr v) | inr (inl (_ , t)) = inl (v ∙ t)
      ... | inr (inr v) | inr (inr w) = inr (v ∙ sym w ∙ r)

  abstract
    injective : isInjective (compGroupHom plane p)
    injective x t = T.rec2 (B.is-set _ _) (λ { (i , v) (j , w) →
      Sum.rec
        (λ q → cong snd (mono {fst plane x} (sym v ∙ q ∙ sym (pres1 (snd f)))))
        (λ q → Empty.rec (snotz (cong (λ y → fst (fst y))
          (mono {half} {fst plane x} (sym q ∙ v)))))
        (single i j (subst (Period 2 W) (sym v) (send {n = 2} (compGroupHom plane f) x (two x)))
          (subst (Period 2 W) (sym w) (send {n = 2} f half refl)) w) })
      (hit (fst plane x) t) (hit half doubled)
