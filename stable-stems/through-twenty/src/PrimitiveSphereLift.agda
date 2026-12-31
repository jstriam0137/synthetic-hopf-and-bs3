{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimitiveSphereLift where

-- A primitive class on the bottom sphere lifts through a comparison
-- X → F. A map X → S⁵ which divides by 3 on homotopy detects the
-- degree of this lift. A reduced ternary class then survives in F
-- whenever the comparison also divides by 3 in the input degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import MultipleLift using (Divides; module By)
open import PrimitiveDegree using (Primitive)
open import PrimeTransfer using (Reduced)
open import ThreeByThree using (Period)
import PrimitiveDegree as Degree
import TorsionLifts

module At {X F Y : Pointed₀} (q : X →∙ S₊∙ 5) (k : X →∙ F) (p : F →∙ Y)
  (d : Divides 3 (π'∘∙Hom 4 q)) (g : S₊∙ 5 →∙ Y)
  (prim : Primitive (π'Gr 4 Y) ∣ g ∣₂) (u : S₊∙ 5 →∙ X)
  (e : ∣ p ∘∙ (k ∘∙ u) ∣₂ ≡ ∣ g ∣₂) where
  private
    h = compGroupHom (π'∘∙Hom 4 k) (π'∘∙Hom 4 p)
    abstract
      unit : Primitive (π'Gr 4 (S₊∙ 5)) ∣ q ∘∙ u ∣₂
      unit = Degree.Along.project h (π'∘∙Hom 4 q) d ∣ u ∣₂
        (subst (Primitive (π'Gr 4 Y)) (sym e) prim)

  module In (n : ℕ) where
    D = π'Gr (3 + n) (S₊∙ 5)
    b = π'∘∙Hom (3 + n) u
    Q = π'∘∙Hom (3 + n) q
    K = π'∘∙Hom (3 + n) k
    P = π'∘∙Hom (3 + n) p
    post = π'∘∙Hom (3 + n) g
    leg = compGroupHom b Q
    lift₀ = compGroupHom b K
    abstract
      divide : Divides 3 leg
      divide = By.identify 3 (π'∘∙Hom (3 + n) (q ∘∙ u)) leg
        (S.elim (λ _ → S.isSetPathImplicit) λ v → cong ∣_∣₂ (∘∙-assoc q u v))
        (Degree.Sphere.divide 0 (q ∘∙ u) n unit)

      agrees : (x : fst D) → fst P (fst lift₀ x) ≡ fst post x
      agrees = S.elim (λ _ → S.isSetPathImplicit) λ v →
        cong ∣_∣₂ (sym (∘∙-assoc p (k ∘∙ u) v ∙ cong (p ∘∙_) (∘∙-assoc k u v)))
          ∙ cong (S.map (_∘∙ v)) e

      reflects : Divides 3 K → Reduced 3 D → (x : fst D) → Period 3 D x →
        isInKer lift₀ x → x ≡ 1π' (4 + n)
      reflects dK low x t z = T.rec (S.squash₂ _ _) (λ { (v , r) → T.rec (S.squash₂ _ _)
        (λ { (y , l , _) → sym l ∙ low y (cong (pos 3 ℤ[ D ]·_) l ∙ t) })
        (divide x (fst Q v) (sym (homPresℤ· Q v (pos 3)) ∙ cong (fst Q) r)) })
        (TorsionLifts.kernel K 3 dK (fst b x) z)
