{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicProductMap where

-- For a primitive α in π₆(S³), write the map α∘E on π₄₊ₙ(S⁵)
-- as a composition through the two models of the cubic fibre.
-- The resulting multiplication square is independent of the choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import MultipleLift using (Divides; module By)
open import RelativeMultiple using (Killed)
open import ThirdCubicInvariant using (James)
open import ThirdCubicBridge using (Bridge; Extended; Higher)
open import ThirdCubicLifting using (module A)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Data.Nat using (ℕ; _+_)
open import PrimitiveDegree using (Primitive)
import PrimitiveDegree
import ReflectedSquare

R = π'Gr 4 (Ω (S₊∙ 3))

module Degree (n : ℕ) where
  U = π'Gr (3 + n) (S₊∙ 5)
  G = π'Gr (4 + n) (S₊∙ 3)
  projection : (h : James) → GroupHom (π'Gr (3 + n) (π'LES.fib h)) G
  projection h = compGroupHom (π'LES.fib→A h (3 + n)) (A.up (3 + n))

  read : fst R → GroupHom U G
  read = S.rec isSetGroupHom λ a → compGroupHom (π'∘∙Hom (3 + n) a) (A.up (3 + n))

  module At (h : James) (e : Higher h) (project : Divides 3 (projection h))
      (small : Killed 6 (π'Gr (4 + n) (S₊∙ 5)))
      (dK : Divides 3 (π'∘∙Hom (3 + n) (Bridge.k (Extended.basic (Higher.extended e))))) where
    open Higher e using (extended)
    open Extended extended using (basic; reflect-q)
    open Bridge basic
    private
      module V = By 3
      g = compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4)
      Q = π'∘∙Hom (3 + n) q
      K = π'∘∙Hom (3 + n) k
      f = compGroupHom K (projection h)
      module AtBottom (u : S₊∙ 5 →∙ X) (p : Primitive R (fst g S.∣ u ∣₂)) where
        y = fst g S.∣ u ∣₂
        l = π'∘∙Hom (3 + n) u
        d = π'∘∙Hom (3 + n) (q ∘∙ u)

        abstract
          unit : Primitive (π'Gr 4 (S₊∙ 5)) S.∣ q ∘∙ u ∣₂
          unit = PrimitiveDegree.Along.project g (π'∘∙Hom 4 q) (to-sphere 1) S.∣ u ∣₂ p

          leg : Divides 3 l
          leg = ReflectedSquare.At.cancel 3 (π'-comm (2 + n) {A = X}) l Q (reflect-q n small)
            (V.identify d (compGroupHom l Q) (S.elim (λ _ → S.isSetPathImplicit) λ v →
              cong S.∣_∣₂ (∘∙-assoc q u v)) (PrimitiveDegree.Sphere.divide 0 (q ∘∙ u) n unit))

          agrees : (x : fst U) → fst (read y) x ≡ fst f (fst l x)
          agrees = S.elim (λ _ → S.isSetPathImplicit) λ v → cong (fst (A.up (3 + n))) (cong S.∣_∣₂
            (∘∙-assoc (fst , refl) (k ∘∙ u) v ∙ cong ((fst , refl) ∘∙_) (∘∙-assoc k u v)))

          square : Divides 3 (read y)
          square = V.identify (compGroupHom l f) (read y) (λ x → sym (agrees x))
            (V.compose l f leg (V.compose K (projection h) dK project))

    abstract
      square : (α : fst R) → Primitive R α → Divides 3 (read α)
      square α p x y t = T.rec T.squash₁ (λ { (v , q) → at v q x y t }) (onto α)
        where
        at : (v : π' 5 X) → fst g v ≡ α → Divides 3 (read α)
        at = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ →
               isPropΠ λ _ → isPropΠ λ _ → T.squash₁)) λ u r →
          subst (λ b → Divides 3 (read b)) r (AtBottom.square u (subst (Primitive R) (sym r) p))

open Degree 14 public using (U; read)
module At (h : James) (e : Higher h) (project : Divides 3 (Degree.projection 14 h))
    (small : Killed 6 (π'Gr 18 (S₊∙ 5))) =
  Degree.At 14 h e project small (Higher.to-fibre₁₈ e)
