{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedAxes where

-- A loop-valued family trivial on the bottom S³ is trivial on
-- both quaternionic axes after squaring. No basepoint choices
-- varying in the parameter are required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; rCancel)
open import Cubical.HITs.Sn using (S₊; ptSn; invSphere; σ-invSphere)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import CrossPower using (power)
open import QuaternionicAxes using (Y; B; b; d; other; unit)
import FreeScalar
import QuaternionicDegree
import RimLines

module On (X : Type₀) (Z : Pointed₀) (h : X → typ Y → typ (Ω Z))
  (low : (x : X) (v : S₊ 3) → h x (fst b (fst unit v)) ≡ refl) where
  private
    zero : power 2 (refl {x = pt Z}) ≡ refl
    zero = cong (refl ∙_) (sym (rUnit refl)) ∙ sym (rUnit refl)

    g : X → S₊ 6 → typ (Ω Z)
    g x y = h x (fst b (fst other y))

    base : (x : X) → g x (ptSn 6) ≡ refl
    base x = cong (λ z → h x (fst b z)) (snd other ∙ sym (snd unit)) ∙ low x (ptSn 3)

    module Join (right : (x : X) (y : S₊ 6) → power 2 (g x y) ≡ refl) where
      left : (x : X) (v : S₊ 3) → power 2 (h x (fst d (P.inl v))) ≡ refl
      left x v = cong (power 2)
        (cong (λ z → h x (fst b z)) (cong (_∙ fst unit v) (snd other) ∙ sym (lUnit _))
           ∙ low x v) ∙ zero

      end : (x : X) (v : S₊ 6) → power 2 (h x (fst d (P.inr v))) ≡ refl
      end x v = cong (λ z → power 2 (h x (fst b z)))
        (cong (fst other v ∙_) (snd unit) ∙ sym (rUnit _)) ∙ right x v

      glue : (x : X) (v : typ B) → power 2 (h x (fst d v)) ≡ refl
      glue x (P.inl v) = left x v
      glue x (P.inr v) = end x v ∙ sym (end x (ptSn 6)) ∙ left x (ptSn 3)
      glue x (P.push _ i) = (lUnit (left x (ptSn 3))
        ∙ cong (_∙ left x (ptSn 3)) (sym (rCancel (end x (ptSn 6))))
        ∙ sym (Cubical.Foundations.GroupoidLaws.assoc _ _ _)) i

  abstract
    both : T.∥ ((x : X) (v : typ B) → power 2 (h x (fst d v)) ≡ refl) ∥₁
    both = RimLines.Using.apply T.squash₁ (λ ρ w l m a t →
      T.map (λ eq → Join.glue (λ x v → sym (FreeScalar.compose 5 2 Z (g x , base x) v)
        ∙ cong (g x) (funExt⁻ eq v)
        ∙ cong (h x) (a v ∙ cong (fst b) (sym (σ-invSphere 2 (l v))))
        ∙ low x (invSphere (l v)))) (FreeScalar.equal 5 _ ρ (FreeScalar.value 5 2 ∙ sym w)))
      QuaternionicDegree.degree-two
