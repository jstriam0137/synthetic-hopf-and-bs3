{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerThirdScalar where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; snotz)
open import Cubical.Data.Nat.Mod using (_mod_; mod<; mod·mod≡mod)
open import Cubical.Data.Nat.Order using (_<_; ¬-<-zero; pred-≤-pred)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)

four : {X : Type₀} → (X → X) → X → X
four g x = g (g (g (g x)))

scalar : (G : Group₀) → ℕ → fst G → fst G
scalar G k = four (pos k ℤ[ G ]·_)

private
  product : (a b : ℕ) → a < 3 → b < 3 → ¬ (a ≡ 0) → ¬ (b ≡ 0) → ¬ ((a · b) mod 3 ≡ 0)
  product 0 b _ _ h _ _ = h refl
  product (suc a) 0 _ _ _ h _ = h refl
  product 1 1 _ _ _ _ = snotz
  product 1 2 _ _ _ _ = snotz
  product 2 1 _ _ _ _ = snotz
  product 2 2 _ _ _ _ = snotz
  product (suc (suc (suc a))) (suc b) p _ _ _ _ =
    ¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred p)))
  product (suc a) (suc (suc (suc b))) _ p _ _ _ =
    ¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred p)))

abstract
  commutes : {X Y : Type₀} (f : X → Y) (g : X → X) (h : Y → Y)
    → ((x : X) → f (g x) ≡ h (f x)) → (x : X) → f (four g x) ≡ four h (f x)
  commutes f g h p x = p (g (g (g x))) ∙ cong h (p (g (g x)) ∙ cong h (p (g x) ∙ cong h (p x)))

  natural : {G H : Group₀} (f : GroupHom G H) (k : ℕ) (x : fst G) →
    fst f (scalar G k x) ≡ scalar H k (fst f x)
  natural {G} {H} f k = commutes (fst f) (pos k ℤ[ G ]·_) (pos k ℤ[ H ]·_)
    (λ x → homPresℤ· f x (pos k))

  times : (k : ℕ) → ¬ (k mod 3 ≡ 0) → (m : ℤ) → ¬ (abs m mod 3 ≡ 0) →
    ¬ (abs (pos k ℤ[ ℤGroup ]· m) mod 3 ≡ 0)
  times k u m v p = product (k mod 3) (abs m mod 3) (mod< 2 k) (mod< 2 (abs m)) u v
    (sym (mod·mod≡mod 3 k (abs m)) ∙ cong (_mod 3)
      (sym (abs· (pos k) m) ∙ cong abs (ℤ·≡· (pos k) m)) ∙ p)

  survives : (k : ℕ) → ¬ (k mod 3 ≡ 0) → ¬ (abs (scalar ℤGroup k (pos 1)) mod 3 ≡ 0)
  survives k u = times k u _ (times k u _ (times k u _ (times k u (pos 1) snotz)))
