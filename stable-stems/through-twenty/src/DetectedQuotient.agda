{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module DetectedQuotient where

-- A finite family in the second quotient determines the kernel
-- if it attains its size bound and the first quotient admits lifts
-- with vanishing second coordinate. The lifts need not be chosen.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import StemThree.FiniteFamilyBound using (Bound)
open import FiniteKernelLift using (Family; module Along)
open IsGroupHom

module At {A B C : Group₀} (p : GroupHom A B) (h : GroupHom A C) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)

  read : GroupHom A (DirProd C B)
  fst read x = fst h x , fst p x
  snd read = makeIsGroupHom λ x y → ≡-× (pres· (snd h) x y) (pres· (snd p) x y)

  restriction : GroupHom (kerGroup p) C
  fst restriction (x , _) = fst h x
  snd restriction = makeIsGroupHom λ x y → pres· (snd h) (fst x) (fst y)

  ZeroLift : fst B → Type₀
  ZeroLift y = T.∥ Σ[ x ∈ fst A ] isInKer h x × (fst p x ≡ y) ∥₁

  module Given (onto : isSurjective h) (lifting : (y : fst B) → ZeroLift y) where
    abstract
      onto-kernel : isSurjective restriction
      onto-kernel y = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (x , z , r) → ((v X.· X.inv x) , pres· (snd p) v _
            ∙ cong (fst p v Y.·_) (presinv (snd p) x ∙ cong Y.inv r) ∙ Y.·InvR _) ,
          pres· (snd h) v _ ∙ cong (fst h v Z.·_) (presinv (snd h) x ∙ cong Z.inv z
            ∙ sym (Z.·IdL _) ∙ Z.·InvR _) ∙ Z.·IdR _ ∙ t })
        (lifting (fst p v)) }) (onto y)

      surjective : isSurjective read
      surjective (u , y) = T.map2 (λ { ((v , r) , t) (x , z , d) →
        (v X.· x) , ≡-× (pres· (snd h) v x ∙ cong₂ Z._·_ t z ∙ Z.·IdR _)
          (pres· (snd p) v x ∙ cong₂ Y._·_ r d ∙ Y.·IdL _) })
        (onto-kernel u) (lifting y)

    module Full (n : ℕ) (a : Family n (fst C)) (small : Bound n (Ker p)) where
      private module K = Along.With restriction onto-kernel a
      abstract
        injective : isInjective read
        injective x t = cong fst (K.exact small (x , cong snd t) (cong fst t))

      equiv : GroupEquiv A (DirProd C B)
      equiv = BijectionIsoToGroupEquiv (bijIso read injective surjective)
