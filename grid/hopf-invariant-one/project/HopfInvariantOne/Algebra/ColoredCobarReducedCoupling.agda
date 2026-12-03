{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarReducedCoupling where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex as Blocks
import HopfInvariantOne.Algebra.ColoredCobarConeColumns as Columns

-- The component increasing positive count by one. It removes an
-- interior singleton block and combines its two neighboring positive
-- slots using the reduced coproduct structure constants.
module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR; +Assoc; +Comm)
  module B = Blocks.At V twice
  module Col = Columns.At A V twice
  sum : (A → V .fst) → List A → V .fst
  sum f [] = 0g
  sum f (a ∷ as) = f a + sum f as

  N : ℕ → Type₀
  N r = Vec.Vec A r → V .fst
  W : ℕ → ℕ → Type₀
  W m r = Vec.Vec A r → B.C m (suc r)

  n-step : ∀ {r} → N r → N (suc r)
  n-step v (a Vec.∷ Vec.[]) = 0g
  n-step v (a Vec.∷ b Vec.∷ as) = sum (λ z → v (z Vec.∷ as)) (combine a b)
    + n-step (λ ts → v (a Vec.∷ ts)) (b Vec.∷ as)

  c-step : ∀ {m r} → W m r → W m (suc r)
  c-step f as (skip x) = c-step (λ ts t → f ts (skip t)) as x
  c-step f as (more x) = c-step (λ ts t → f ts (more t)) as x
  c-step f (a Vec.∷ Vec.[]) (end x) = 0g
  c-step f (a Vec.∷ b Vec.∷ as) (end x) =
    sum (λ z → B.erase (λ t → f (z Vec.∷ as) (end t)) x) (combine a b)
    + c-step (λ ts t → f (a Vec.∷ ts) (end t)) (b Vec.∷ as) x

  private
    shuffle : ∀ w x y z → (w + x) + (y + z) ≡ (w + y) + (x + z)
    shuffle w x y z = sym (+Assoc _ _ _) ∙ cong (w +_) (+Assoc _ _ _ ∙ cong (_+ z) (+Comm x y) ∙ sym (+Assoc _ _ _)) ∙ +Assoc _ _ _
    sum-add : ∀ f g xs → sum (λ t → f t + g t) xs ≡ sum f xs + sum g xs
    sum-add f g [] = sym (+IdL 0g)
    sum-add f g (a ∷ xs) = cong ((f a + g a) +_) (sum-add f g xs) ∙ shuffle _ _ _ _
    erase-add : ∀ {m k} (f g : B.C m k) x → B.erase (λ t → f t + g t) x ≡ B.erase f x + B.erase g x
    erase-add f g (skip x) = erase-add (λ t → f (skip t)) (λ t → g (skip t)) x
    erase-add f g (end x) = refl
    erase-add f g (more x) = sym (+IdL 0g)
    n-add : ∀ {r} (f g : N r) as → n-step (λ t → f t + g t) as ≡ n-step f as + n-step g as
    n-add f g (a Vec.∷ Vec.[]) = sym (+IdL 0g)
    n-add f g (a Vec.∷ b Vec.∷ as) = cong₂ _+_
      (sum-add (λ z → f (z Vec.∷ as)) (λ z → g (z Vec.∷ as)) (combine a b))
      (n-add (λ ts → f (a Vec.∷ ts)) (λ ts → g (a Vec.∷ ts)) (b Vec.∷ as)) ∙ shuffle _ _ _ _
    c-add : ∀ {m r} (f g : W m r) as x → c-step (λ ts t → f ts t + g ts t) as x ≡ c-step f as x + c-step g as x
    c-add f g as (skip x) = c-add (λ ts t → f ts (skip t)) (λ ts t → g ts (skip t)) as x
    c-add f g as (more x) = c-add (λ ts t → f ts (more t)) (λ ts t → g ts (more t)) as x
    c-add f g (a Vec.∷ Vec.[]) (end x) = sym (+IdL 0g)
    c-add f g (a Vec.∷ b Vec.∷ as) (end x) = cong₂ _+_
      (cong (λ h → sum h (combine a b)) (funExt (λ z → erase-add (λ t → f (z Vec.∷ as) (end t)) (λ t → g (z Vec.∷ as) (end t)) x))
       ∙ sum-add (λ z → B.erase (λ t → f (z Vec.∷ as) (end t)) x) (λ z → B.erase (λ t → g (z Vec.∷ as) (end t)) x) (combine a b))
      (c-add (λ ts t → f (a Vec.∷ ts) (end t)) (λ ts t → g (a Vec.∷ ts) (end t)) (b Vec.∷ as) x)
      ∙ shuffle _ _ _ _

  coupling : ∀ m r → AbGroupHom (Col.Column m r) (Col.Column m (suc r))
  coupling m r .fst z as = c-step (λ ts → z ts .fst) as , n-step (λ ts → z ts .snd) as
  coupling m r .snd = makeIsGroupHom (λ f g → funExt (λ as → ΣPathP
    (funExt (c-add (λ ts → f ts .fst) (λ ts → g ts .fst) as) , n-add (λ ts → f ts .snd) (λ ts → g ts .snd) as)))
