{-# OPTIONS --safe --cubical --guardedness #-}
module TwoCosetCoordinates where

-- A detector separating two cosets turns mere coverage into an
-- equivalence. Characters killing the coset representative are read
-- directly on the recovered subgroup component.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; secEq)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

module Along {V G D : Group₀} (i : GroupHom V G) (mono : isMono i) (a : fst G)
  (d : GroupHom G D) (kernel : (v : fst V) → isInKer d (fst i v)) (live : ¬ isInKer d a) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd D)

  read : Fin 2 × fst V → fst G
  read ((0 , _) , x) = fst i x
  read ((1 , _) , x) = a A.· fst i x
  read ((2 , ()) , x)

  private
    abstract
      apart : (x y : fst V) → ¬ (fst i x ≡ a A.· fst i y)
      apart x y p = live (sym (B.·IdR _) ∙ cong (fst d a B.·_) (sym (kernel y))
        ∙ sym (pres· (snd d) a (fst i y)) ∙ cong (fst d) (sym p) ∙ kernel x)

      inject : (x y : Fin 2 × fst V) → read x ≡ read y → x ≡ y
      inject ((0 , _) , x) ((0 , _) , y) p = ≡-× refl (mono {x} {y} p)
      inject ((0 , _) , x) ((1 , _) , y) p = Empty.rec (apart x y p)
      inject ((1 , _) , x) ((0 , _) , y) p = Empty.rec (apart y x (sym p))
      inject ((1 , _) , x) ((1 , _) , y) p = ≡-× refl (mono {x} {y} (GroupTheory.·CancelL G a p))
      inject ((2 , ()) , _) _ _
      inject _ ((2 , ()) , _) _

      unique : (z : fst G) → isProp (fiber read z)
      unique z (x , p) (y , q) = Σ≡Prop (λ _ → A.is-set _ _) (inject x y (p ∙ sym q))

  module Via (cover : (z : fst G) → T.∥ fiber read z ∥₁) where
    chart : (Fin 2 × fst V) ≃ fst G
    chart = read , record { equiv-proof = λ z → T.rec (unique z) (λ t → t) (cover z) ,
      λ p → unique z _ p }

    component : fst G → fst V
    component z = snd (invEq chart z)

    abstract
      factor : {H : Group₀} (h : GroupHom G H) → isInKer h a → (z : fst G) →
        fst h (fst i (component z)) ≡ fst h z
      factor {H} h zero z = evaluate (invEq chart z) ∙ cong (fst h) (secEq chart z)
        where
        module C = GroupStr (snd H)
        evaluate : (v : Fin 2 × fst V) → fst h (fst i (snd v)) ≡ fst h (read v)
        evaluate ((0 , _) , v) = refl
        evaluate ((1 , _) , v) = sym (pres· (snd h) a (fst i v)
          ∙ cong (C._· fst h (fst i v)) zero ∙ C.·IdL _)
        evaluate ((2 , ()) , _)
