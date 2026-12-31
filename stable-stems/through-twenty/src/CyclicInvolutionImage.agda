{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicInvolutionImage where

-- For a map from a cyclic group to a group of exponent two
-- on its image, a nonzero value is unique. The source chart
-- may remain under propositional truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)

module Along (k : ℕ) {A B : Group₀} (c : T.∥ GroupEquiv (ℤGroup/ suc k) A ∥₁)
  (f : GroupHom A B) (p : (x : fst A) →
    GroupStr._·_ (snd B) (fst f x) (fst f x) ≡ GroupStr.1g (snd B)) where
  private
    module V = GroupStr (snd B)
    module At (e : GroupEquiv (ℤGroup/ suc k) A) where
      module C = Chart k A e
      y = fst f C.generator
      abstract
        powers : (n : ℕ) → (pos n ℤ[ B ]· y ≡ V.1g) ⊎ (pos n ℤ[ B ]· y ≡ y)
        powers zero = inl refl
        powers (suc n) with powers n
        ... | inl a = inr (cong (y V.·_) a ∙ V.·IdR y)
        ... | inr b = inl (cong (y V.·_) b ∙ p C.generator)

        identifies : (x : fst A) → ¬ isInKer f x → fst f x ≡ y
        identifies x nz with powers (fst (invEq (fst e) x))
        ... | inl a = Empty.rec (nz (sym (cong (fst f) (C.generates x))
          ∙ homPresℤ· f C.generator (pos (fst (invEq (fst e) x))) ∙ a))
        ... | inr b = sym (cong (fst f) (C.generates x))
          ∙ homPresℤ· f C.generator (pos (fst (invEq (fst e) x))) ∙ b

  abstract
    unique : (x y : fst A) → ¬ isInKer f x → ¬ isInKer f y → fst f x ≡ fst f y
    unique x y a b = T.rec (V.is-set _ _) (λ e →
      At.identifies e x a ∙ sym (At.identifies e y b)) c

    generator : (e : GroupEquiv (ℤGroup/ suc k) A) (x : fst A) → ¬ isInKer f x →
      fst f x ≡ fst f (Chart.generator k A e)
    generator = At.identifies
