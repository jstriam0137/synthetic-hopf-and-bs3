{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.NormalGeneration where

-- Descent of a homomorphism through a merely surjective homomorphism.
-- The factor is constructed from the unique common value on each fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties

module SurjectiveFactor {ℓG ℓH ℓK : Level}
  {G : Group ℓG} {H : Group ℓH} {K : Group ℓK}
  (q : GroupHom G H) (onto : (h : H .fst) → PT.∥ fiber (q .fst) h ∥₁)
  (f : GroupHom G K)
  (kernel : (g : G .fst) → q .fst g ≡ GroupStr.1g (H .snd)
    → f .fst g ≡ GroupStr.1g (K .snd)) where
  private
    module G = GroupStr (G .snd)
    module H = GroupStr (H .snd)
    module K = GroupStr (K .snd)
    module KT = GroupTheory K
    module Q = IsGroupHom (q .snd)
    module F = IsGroupHom (f .snd)

  same-fiber : (a b : G .fst) → q .fst a ≡ q .fst b → f .fst a ≡ f .fst b
  same-fiber a b p = KT.·CancelR (K.inv (f .fst b))
    (sym (F.pres· a (G.inv b) ∙ cong (f .fst a K.·_) (F.presinv b))
    ∙ kernel (a G.· G.inv b)
      (Q.pres· a (G.inv b) ∙ cong₂ H._·_ p (Q.presinv b) ∙ H.·InvR (q .fst b))
    ∙ sym (K.·InvR (f .fst b)))

  private
    Value : H .fst → Type (ℓ-max ℓG (ℓ-max ℓH ℓK))
    Value h = Σ[ z ∈ K .fst ] ((g : G .fst) → q .fst g ≡ h → f .fst g ≡ z)

    value-prop : (h : H .fst) → isProp (Value h)
    value-prop h (x , a) (y , b) = Σ≡Prop
      (λ z → isPropΠ2 (λ g p → K.is-set _ _))
      (PT.rec (K.is-set x y) (λ { (g , p) → sym (a g p) ∙ b g p }) (onto h))

    chosen : (h : H .fst) → Value h
    chosen h = PT.rec (value-prop h)
      (λ { (g , p) → f .fst g , (λ a t → same-fiber a g (t ∙ sym p)) }) (onto h)

  factor : H .fst → K .fst
  factor h = chosen h .fst

  factor-readback : (h : H .fst) (g : G .fst) → q .fst g ≡ h → f .fst g ≡ factor h
  factor-readback h = chosen h .snd

  factor-hom : GroupHom H K
  factor-hom .fst = factor
  factor-hom .snd = makeIsGroupHom λ a b → PT.rec (K.is-set _ _)
    (λ { (x , p) → PT.rec (K.is-set _ _)
      (λ { (y , t) → sym (factor-readback (a H.· b) (x G.· y)
        (Q.pres· x y ∙ cong₂ H._·_ p t))
        ∙ F.pres· x y ∙ cong₂ K._·_ (factor-readback a x p) (factor-readback b y t) })
      (onto b) }) (onto a)

  killing-lifts : (a : H .fst)
    → ((v : GroupHom H K) → v .fst a ≡ K.1g → (b : H .fst) → v .fst b ≡ K.1g)
    → ((x : G .fst) → q .fst x ≡ a → f .fst x ≡ K.1g)
    → (x : G .fst) → f .fst x ≡ K.1g
  killing-lifts a generates kill x = factor-readback (q .fst x) x refl
    ∙ generates factor-hom
      (PT.rec (K.is-set _ _) (λ { (t , p) → sym (factor-readback a t p) ∙ kill t p })
        (onto a)) (q .fst x)
