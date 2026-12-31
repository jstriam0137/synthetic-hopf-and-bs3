{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DyadicPowers where

-- Iterated doubling, natural even for nonabelian intermediate groups.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
import Cubical.HITs.PropositionalTruncation as T
open IsGroupHom

module Op (G : Group₀) where
  open GroupStr (snd G) public using (1g; _·_; is-set)
  twice : fst G → fst G
  twice x = x · x
  Halves : Type
  Halves = (x : fst G) → T.∥ Σ[ y ∈ fst G ] twice y ≡ x ∥₁
  Odd : Type
  Odd = (x : fst G) → twice x ≡ 1g → x ≡ 1g

size : ℕ → ℕ
size zero = 1
size (suc r) = size r + size r

dyadic : (A : Group₀) → ℕ → fst A → fst A
dyadic A zero x = x
dyadic A (suc r) x = GroupStr._·_ (snd A) (dyadic A r x) (dyadic A r x)

natural : {A B : Group₀} (f : GroupHom A B) (r : ℕ) (x : fst A) →
  fst f (dyadic A r x) ≡ dyadic B r (fst f x)
natural f zero x = refl
natural {A} {B} f (suc r) x = pres· (snd f) (dyadic A r x) (dyadic A r x)
  ∙ cong (λ z → GroupStr._·_ (snd B) z z) (natural f r x)

module At (V : AbGroup ℓ-zero) where
  private module A = AbGroupStr (snd V)

  D : ℕ → fst V → fst V
  D = dyadic (AbGroup→Group V)

  mul : (r : ℕ) → AbGroupHom V V
  fst (mul r) = D r
  snd (mul zero) = makeIsGroupHom (λ _ _ → refl)
  snd (mul (suc r)) = makeIsGroupHom λ x y →
    cong (λ z → z A.+ z) (pres· (snd (mul r)) x y)
      ∙ AbGroupTheory.comm-4 V _ _ _ _

  step : (r : ℕ) (x : fst V) → D r (D 1 x) ≡ D (suc r) x
  step r x = pres· (snd (mul r)) x x
