{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TranslationOrbits where

-- If the translation action covers the kernel, its orbits are the fibres.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInIm; isInKer)
open IsGroupHom

module Orbit {X A C : Group₀} (E : GroupHom X A) (residue : GroupHom A C)
    (sequence : (x : fst A) → isInIm E x ≡ isInKer residue x)
    {R : Type₀} (point : R → fst X)
    (represent : (v : fst X) → T.∥ Σ[ r ∈ R ] point r ≡ v ∥₁) where
  module Y = GroupStr (snd A)
  module Z = GroupStr (snd C)

  module Change {D : Type₀} (x : D → fst A) (move : D → R → D)
    (translate : (p : D) (r : R) → x (move p r) ≡ fst E (point r) Y.· x p) where
    Hits : D → fst A → Type₀
    Hits p y = T.∥ Σ[ r ∈ R ] x (move p r) ≡ y ∥₁

    opaque
      varies : (p : D) (z : fst A) → isInIm E z → Hits p (z Y.· x p)
      varies p z q = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (r , e) → r , translate p r ∙ cong (Y._· x p) (cong (fst E) e ∙ t) })
        (represent v) }) q

      invariant : (p : D) (r : R) → fst residue (x (move p r)) ≡ fst residue (x p)
      invariant p r = cong (fst residue) (translate p r) ∙ pres· (snd residue) _ _
        ∙ cong (Z._· fst residue (x p))
          (transport (sequence _) T.∣ point r , refl ∣₁) ∙ Z.·IdL _

      orbit : (p : D) (y : fst A) → Hits p y ≡ (fst residue y ≡ fst residue (x p))
      orbit p y = hPropExt T.squash₁ (Z.is-set _ _)
        (T.rec (Z.is-set _ _) (λ { (r , t) → cong (fst residue) (sym t) ∙ invariant p r }))
        λ e → T.map (λ { (r , t) → r , t ∙ sym (Y.·Assoc _ _ _)
          ∙ cong (y Y.·_) (Y.·InvL _) ∙ Y.·IdR _ })
          (varies p (y Y.· Y.inv (x p)) (transport (sym (sequence _))
            (pres· (snd residue) _ _ ∙ cong₂ Z._·_ e (presinv (snd residue) (x p)) ∙ Z.·InvR _)))
