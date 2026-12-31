{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeparatedQuotients where

-- The image of any 2-divisible group in a bounded 2-primary
-- group is trivial. Only the image needs to have bounded exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import DyadicPowers using (module Op)
open import TowerEstimate using (Separated)
open IsGroupHom

open import DyadicPowers public using (dyadic; natural)

onto : (A : Group₀) → Op.Halves A → (r : ℕ) → (x : fst A) →
  T.∥ Σ[ y ∈ fst A ] dyadic A r y ≡ x ∥₁
onto A h zero x = T.∣ x , refl ∣₁
onto A h (suc r) x = T.rec T.squash₁ (λ { (v , p) →
  T.map (λ { (y , q) → y , cong (Op.twice A) q ∙ p }) (onto A h r v) }) (h x)

bounded : {A B : Group₀} (r : ℕ) (f : GroupHom A B) →
  ((x : fst A) → dyadic B r (fst f x) ≡ Op.1g B) → Separated f
bounded {A} {B} r f h {W} g c x = T.rec (GroupStr.is-set (snd B) _ _) (λ { (y , p) →
  cong (fst (compGroupHom g f)) (sym p) ∙ natural (compGroupHom g f) r y ∙ h (fst g y) })
    (onto W c r x)
