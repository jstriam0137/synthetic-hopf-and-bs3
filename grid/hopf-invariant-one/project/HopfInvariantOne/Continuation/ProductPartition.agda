{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductPartition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; isSetℕ; injSuc; znots; snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
import HopfInvariantOne.Algebra.BarCutDegreePartitions as Part

private
  raise : {n : ℕ} → Part.Split n → Part.Split (suc n)
  raise (a , g , eq) = suc a , g , cong suc eq

module Sum (A B : AbGroup ℓ-zero) (π : AbGroupHom A B) where
  open AbGroupStr (B .snd) using (0g; +IdL; +IdR) renaming (_+_ to add)

  map-sum : (n : ℕ) (f : Part.Split n → A .fst) (g : Part.Split n → B .fst)
    → ((s : Part.Split n) → π .fst (f s) ≡ g s)
    → π .fst (Part.sum A n f) ≡ Part.sum B n g
  map-sum zero f g eq = eq _
  map-sum (suc n) f g eq = IsGroupHom.pres· (π .snd) _ _
    ∙ cong₂ add (eq _) (map-sum n (λ s → f (raise s))
                             (λ s → g (raise s)) (λ s → eq (raise s)))

  sum-zero : (n : ℕ) (f : Part.Split n → A .fst)
    → ((s : Part.Split n) → π .fst (f s) ≡ 0g)
    → π .fst (Part.sum A n f) ≡ 0g
  sum-zero zero f eq = eq _
  sum-zero (suc n) f eq = IsGroupHom.pres· (π .snd) _ _
    ∙ cong₂ add (eq _) (sum-zero n (λ s → f (raise s)) (λ s → eq (raise s)))
    ∙ +IdL 0g

  keep-first : (n : ℕ) (f : Part.Split n → A .fst)
    → ((k h : ℕ) (eq : suc k + h ≡ n) → π .fst (f (suc k , h , eq)) ≡ 0g)
    → π .fst (Part.sum A n f) ≡ π .fst (f (0 , n , refl))
  keep-first zero f killed = refl
  keep-first (suc n) f killed = IsGroupHom.pres· (π .snd) _ _
    ∙ cong (add _) (sum-zero n (λ s → f (raise s))
                               (λ { (k , h , eq) → killed k h (cong suc eq) }))
    ∙ +IdR _

-- A cut's left degree fixes its remaining degree. Evaluating the
-- unique possible partition requires neither a choice nor proof search.
module Select (H : AbGroup ℓ-zero) where
  open AbGroupStr (H .snd) using (0g; +IdL; +IdR) renaming (_+_ to add)

  component : (n k : ℕ) (f : Part.Split n → H .fst) → H .fst
  component zero zero f = f (0 , 0 , refl)
  component zero (suc k) f = 0g
  component (suc n) zero f = f (0 , suc n , refl)
  component (suc n) (suc k) f = component n k (λ s → f (raise s))

  component-cong : (n k : ℕ) (f g : Part.Split n → H .fst)
    → ((s : Part.Split n) → f s ≡ g s) → component n k f ≡ component n k g
  component-cong n k f g point = cong (component n k) (funExt point)

  component-zero : (n k : ℕ) (f : Part.Split n → H .fst)
    → ((s : Part.Split n) → f s ≡ 0g) → component n k f ≡ 0g
  component-zero zero zero f eq = eq _
  component-zero zero (suc k) f eq = refl
  component-zero (suc n) zero f eq = eq _
  component-zero (suc n) (suc k) f eq =
    component-zero n k (λ s → f (raise s)) (λ s → eq (raise s))

  component-last : (n : ℕ) (f : Part.Split n → H .fst)
    → component n n f ≡ f (n , 0 , +-zero n)
  component-last zero f = cong (λ eq → f (0 , 0 , eq)) (isSetℕ _ _ _ _)
  component-last (suc n) f = component-last n (λ s → f (raise s))
    ∙ cong (λ eq → f (suc n , 0 , eq)) (isSetℕ _ _ _ _)

  component-at : (n : ℕ) (s : Part.Split n) (f : Part.Split n → H .fst)
    → component n (s .fst) f ≡ f s
  component-at zero (zero , h , eq) f =
    cong f (λ k → 0 , eq (~ k) , λ j → eq (~ k ∨ j))
  component-at zero (suc c , h , eq) f = Cubical.Data.Empty.rec (snotz eq)
  component-at (suc n) (zero , h , eq) f =
    cong f (λ k → 0 , eq (~ k) , λ j → eq (~ k ∨ j))
  component-at (suc n) (suc c , h , eq) f = component-at n (c , h , injSuc eq) (λ s → f (raise s))
    ∙ cong (λ p → f (suc c , h , p)) (isSetℕ _ _ _ eq)

  unique : (n k : ℕ) (f : Part.Split n → H .fst)
    → ((s : Part.Split n) → ¬ (k ≡ s .fst) → f s ≡ 0g)
    → Part.sum H n f ≡ component n k f
  unique zero zero f misses = refl
  unique zero (suc k) f misses = misses _ snotz
  unique (suc n) zero f misses = cong (add _)
    (Sum.sum-zero H H idGroupHom n (λ s → f (raise s)) (λ s → misses (raise s) znots)) ∙ +IdR _
  unique (suc n) (suc k) f misses = cong₂ add (misses _ snotz)
    (unique n k (λ s → f (raise s)) (λ s ne → misses (raise s) (λ eq → ne (injSuc eq)))) ∙ +IdL _

-- A degree change preserves the kernel of a degreewise homomorphism.
regrade-zero : (A B : ℕ → AbGroup ℓ-zero) (π : (t : ℕ) → AbGroupHom (A t) (B t))
  {i : ℕ} {j : ℕ} (p : i ≡ j) (x : A i .fst)
  → π i .fst x ≡ AbGroupStr.0g (B i .snd)
  → π j .fst (subst (λ t → A t .fst) p x) ≡ AbGroupStr.0g (B j .snd)
regrade-zero A B π {i} p x eq = J
  (λ j q → π j .fst (subst (λ t → A t .fst) q x) ≡ AbGroupStr.0g (B j .snd))
  (cong (π i .fst) (substRefl x) ∙ eq) p
