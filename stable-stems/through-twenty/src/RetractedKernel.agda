{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RetractedKernel where

-- For an exact sequence X → Y → Z → U the two coordinates of Y
-- are given by a retraction of X and the projection into Z.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open IsGroupHom

module Split {X Y Z : Group₀} (i : GroupHom X Y) (r : GroupHom Y X)
  (p : GroupHom Y Z)
  (retract : (x : fst X) → fst r (fst i x) ≡ x)
  (zero : (x : fst X) → isInKer p (fst i x))
  (low : (y : fst Y) → isInKer p y → isInIm i y)
  (high : isSurjective p) where
  private
    module A = GroupStr (snd X)
    module B = GroupStr (snd Y)
    module C = GroupStr (snd Z)
    P = DirProd X Z
    f : GroupHom Y P
    fst f y = fst r y , fst p y
    snd f = makeIsGroupHom λ y z → ≡-× (pres· (snd r) y z) (pres· (snd p) y z)

    abstract
      mono : isInjective f
      mono y t = T.rec (B.is-set _ _) (λ { (v , q) → sym q
        ∙ cong (fst i) (sym (retract v) ∙ cong (fst r) q ∙ cong fst t)
        ∙ pres1 (snd i) }) (low y (cong snd t))

      onto : isSurjective f
      onto (x , z) = T.map (λ { (y , q) → let u = x A.· A.inv (fst r y)
        in fst i u B.· y , ≡-×
          (pres· (snd r) _ y ∙ cong (A._· fst r y) (retract u) ∙ sym (A.·Assoc _ _ _)
            ∙ cong (x A.·_) (A.·InvL _) ∙ A.·IdR _)
          (pres· (snd p) _ y ∙ cong₂ C._·_ (zero u) q ∙ C.·IdL _) })
        (high z)

    code : GroupEquiv Y P
    code = BijectionIsoToGroupEquiv (bijIso f mono onto)

  chart : GroupEquiv P Y
  chart = invGroupEquiv code

  abstract
    axis : (x : fst X) → fst (fst chart) (x , GroupStr.1g (snd Z)) ≡ fst i x
    axis x = cong (fst (fst chart)) (sym (≡-× (retract x) (zero x))) ∙ retEq (fst code) (fst i x)

    reads : (v : fst P) → fst f (fst (fst chart) v) ≡ v
    reads = secEq (fst code)

    projects : (v : fst P) → fst p (fst (fst chart) v) ≡ snd v
    projects v = cong snd (reads v)

  section : GroupHom Z Y
  section = compGroupHom ((λ v → A.1g , v) , makeIsGroupHom (λ _ _ → ≡-× (sym (A.·IdR _)) refl))
    (GroupEquiv→GroupHom chart)
  lifts : (v : fst Z) → fst p (fst section v) ≡ v
  lifts v = projects (A.1g , v)

module At {X Y Z U : Group₀} (i : GroupHom X Y) (r : GroupHom Y X)
  (p : GroupHom Y Z) (d : GroupHom Z U)
  (retract : (x : fst X) → fst r (fst i x) ≡ x)
  (zero : (x : fst X) → isInKer p (fst i x))
  (low : (y : fst Y) → isInKer p y → isInIm i y)
  (killed : (y : fst Y) → isInKer d (fst p y))
  (high : (z : fst Z) → isInKer d z → isInIm p z) where
  private
    core : GroupHom Y (kerGroup d)
    fst core y = fst p y , killed y
    snd core = makeIsGroupHom λ x y → kerGroup≡ d (pres· (snd p) x y)
    module R = Split i r core retract (λ x → kerGroup≡ d (zero x))
      (λ y t → low y (cong fst t))
      (λ { (z , h) → T.map (λ { (y , q) → y , kerGroup≡ d q }) (high z h) })

  open R public using (chart; axis; section)
  abstract
    marked : (v : fst (DirProd X (kerGroup d))) → fst p (fst (fst chart) v) ≡ fst (snd v)
    marked v = cong fst (R.projects v)

    lifts : (v : fst (kerGroup d)) → fst p (fst section v) ≡ fst v
    lifts v = cong fst (R.lifts v)
