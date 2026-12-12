{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveDifference where

-- Only the difference restricted to a projective line is specified.
-- The two successive quotient spheres contribute exponents 2 and 2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; rCancel; rUnit)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.ProjectiveExtension using (module CP; L; obs; power)
open import StemSeven.ProjectiveThree using (bottom; power-times)
open import StemSeven.ProjectiveAddition using (add; scale; zero)
open import StemSeven.ProjectiveCollapse using (step)
open import StemSeven.CircleExponents using (five; seven)

private
  G = π'Gr 7 (S₊∙ 3)
  module H = GroupStr (snd G)

abstract
  fourth : EtaOnto → (d : CP.HP 3 → L) → ((x : CP.HP 1) → d (bottom x) ≡ refl) →
    T.∥ ((x : CP.HP 3) → power 4 (d x) ≡ refl) ∥₁
  fourth eta d eq = T.rec T.squash₁ (λ path → T.map (λ upper x →
    sym (power-times 2 2 (d x)) ∙ upper x)
    (step 2 2 (seven eta) (power 2 ∘ d) path))
    (step 1 2 five (d ∘ CP.inclusion 2) eq)

  agree : EtaOnto → (f g : CP.HP 3 → L) → ((x : CP.HP 1) → f (bottom x) ≡ g (bottom x)) →
    pos 4 ℤ[ G ]· obs 3 f ≡ pos 4 ℤ[ G ]· obs 3 g
  agree eta f g on-line =
    cong (pos 4 ℤ[ G ]·_) (cong (obs 3) (funExt split) ∙ add 3 d g)
    ∙ ℤ·isHom (pos 4) (Group→AbGroup G (π'-comm 6)) (obs 3 d) (obs 3 g)
    ∙ cong (H._· (pos 4 ℤ[ G ]· obs 3 g)) killed ∙ H.·IdL _
    where
    d : CP.HP 3 → L
    d x = f x ∙ sym (g x)
    split : (x : CP.HP 3) → f x ≡ d x ∙ g x
    split x = rUnit (f x) ∙ cong (f x ∙_) (sym (lCancel (g x))) ∙ assoc (f x) (sym (g x)) (g x)
    null : (x : CP.HP 1) → d (bottom x) ≡ refl
    null x = cong (_∙ sym (g (bottom x))) (on-line x) ∙ rCancel (g (bottom x))
    killed : pos 4 ℤ[ G ]· obs 3 d ≡ H.1g
    killed = sym (scale 3 4 d) ∙ T.rec (H.is-set _ _)
      (λ path → cong (obs 3) (funExt path) ∙ zero 3) (fourth eta d null)
