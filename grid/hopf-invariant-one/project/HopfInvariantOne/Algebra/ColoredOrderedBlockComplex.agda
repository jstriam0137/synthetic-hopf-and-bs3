{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredOrderedBlockComplex where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base

-- Scan colors from the smallest to the largest. A used color either
-- ends its block or precedes at least one more vertex in the same
-- block. Thus Cell m k is precisely k ordered nonempty blocks in m
-- colors, including their unused colors.
data Cell : ℕ → ℕ → Type₀ where
  no-colors : Cell zero zero
  skip : ∀ {m k} → Cell m k → Cell (suc m) k
  end : ∀ {m k} → Cell m k → Cell (suc m) (suc k)
  more : ∀ {m k} → Cell m (suc k) → Cell (suc m) (suc k)

module At (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +Comm; +Assoc; +IdL; +IdR)
  G = V .fst
  C : ℕ → ℕ → Type₀
  C m k = Cell m k → G

  -- A prospective deletion that would remove the entire first block.
  -- It is included only when a vertex of this block is retained in
  -- an earlier color by the calling clause for 'more'.
  erase : ∀ {m k} → C m k → C m (suc k)
  erase g (skip x) = erase (λ t → g (skip t)) x
  erase g (end x) = g (skip x)
  erase g (more x) = 0g

  -- Ordinary cochain differential: sum over deleting each used color
  -- provided that its block stays nonempty.
  δ : ∀ {m k} → C m k → C m k
  δ f no-colors = 0g
  δ f (skip x) = δ (λ t → f (skip t)) x
  δ f (end x) = δ (λ t → f (end t)) x
  δ f (more x) = f (skip x) + (δ (λ t → f (more t)) x + erase (λ t → f (end t)) x)

  sample : ∀ {m k} → C (suc m) (suc k) → C m k
  sample f x = f (end x)
  extend : ∀ {m k} → C m k → C (suc m) (suc k)
  extend g (skip x) = erase g x
  extend g (end x) = g x
  extend g (more x) = 0g
  firstH : ∀ {m k} → C (suc m) (suc k) → C (suc m) (suc k)
  firstH f (skip x) = f (more x)
  firstH f (end x) = 0g
  firstH f (more x) = 0g

  normal H : ∀ {m k} → C m k → C m k
  normal {k = zero} f x = f x
  normal {zero} {suc k} f ()
  normal {suc m} {suc k} f x = extend (normal (sample f)) x
  H {k = zero} f x = 0g
  H {zero} {suc k} f ()
  H {suc m} {suc k} f x = firstH f x + extend (H (sample f)) x

  private
    shuffle : (w x y z : G) → (w + x) + (y + z) ≡ (w + y) + (x + z)
    shuffle w x y z = sym (+Assoc w x (y + z)) ∙ cong (w +_) (+Assoc x y z
      ∙ cong (_+ z) (+Comm x y) ∙ sym (+Assoc y x z)) ∙ +Assoc w y (x + z)
    middle : (w x z : G) → (w + x) + (x + z) ≡ w + z
    middle w x z = sym (+Assoc w x (x + z))
      ∙ cong (w +_) (+Assoc x x z ∙ cong (_+ z) (twice x) ∙ +IdL z)
    cancel : (x y : G) → x + (y + x) ≡ y
    cancel x y = cong (x +_) (+Comm y x) ∙ +Assoc x x y ∙ cong (_+ y) (twice x) ∙ +IdL y
    erase-zero : ∀ {m k} (x : Cell m (suc k)) → erase (λ _ → 0g) x ≡ 0g
    erase-zero (skip x) = erase-zero x
    erase-zero (end x) = refl
    erase-zero (more x) = refl
    erase-add : ∀ {m k} (f g : C m k) x → erase (λ t → f t + g t) x ≡ erase f x + erase g x
    erase-add f g (skip x) = erase-add (λ t → f (skip t)) (λ t → g (skip t)) x
    erase-add f g (end x) = refl
    erase-add f g (more x) = sym (+IdL 0g)
    δ-zero : ∀ {m k} (x : Cell m k) → δ (λ _ → 0g) x ≡ 0g
    δ-zero no-colors = refl
    δ-zero (skip x) = δ-zero x
    δ-zero (end x) = δ-zero x
    δ-zero (more x) = +IdL _ ∙ cong₂ _+_ (δ-zero x) (erase-zero x) ∙ +IdL 0g
    δ-no-block : ∀ {m} (f : C m zero) x → δ f x ≡ 0g
    δ-no-block f no-colors = refl
    δ-no-block f (skip x) = δ-no-block (λ t → f (skip t)) x

  δ-add : ∀ {m k} (f g : C m k) x → δ (λ t → f t + g t) x ≡ δ f x + δ g x
  δ-add f g no-colors = sym (+IdL 0g)
  δ-add f g (skip x) = δ-add (λ t → f (skip t)) (λ t → g (skip t)) x
  δ-add f g (end x) = δ-add (λ t → f (end t)) (λ t → g (end t)) x
  δ-add f g (more x) = cong ((f (skip x) + g (skip x)) +_)
    (cong₂ _+_ (δ-add (λ t → f (more t)) (λ t → g (more t)) x)
      (erase-add (λ t → f (end t)) (λ t → g (end t)) x) ∙ shuffle _ _ _ _)
    ∙ shuffle _ _ _ _

  private
    erase-δ : ∀ {m k} (f : C m k) x → δ (erase f) x ≡ erase (δ f) x
    erase-δ f (skip x) = erase-δ (λ t → f (skip t)) x
    erase-δ f (end x) = refl
    erase-δ f (more x) = cong (erase (λ t → f (skip t)) x +_) (cong (_+ erase (λ t → f (skip t)) x) (δ-zero x)
      ∙ +IdL _) ∙ twice _
    extend-δ : ∀ {m k} (f : C m k) x → δ (extend f) x ≡ extend (δ f) x
    extend-δ f (skip x) = erase-δ f x
    extend-δ f (end x) = refl
    extend-δ f (more x) = cong (erase f x +_) (cong (_+ erase f x) (δ-zero x) ∙ +IdL _) ∙ twice _
    extend-add : ∀ {m k} (f g : C m k) x → extend (λ t → f t + g t) x ≡ extend f x + extend g x
    extend-add f g (skip x) = erase-add f g x
    extend-add f g (end x) = refl
    extend-add f g (more x) = sym (+IdL 0g)
    focus : ∀ {m k} (f : C (suc m) (suc k)) x → δ (firstH f) x + firstH (δ f) x ≡ f x + extend (sample f) x
    focus f (skip x) = cong (a +_) (+Assoc (f (skip x)) a b ∙ cong (_+ b) (+Comm (f (skip x)) a) ∙ sym (+Assoc a (f (skip x)) b))
      ∙ +Assoc a a (f (skip x) + b) ∙ cong (_+ (f (skip x) + b)) (twice a) ∙ +IdL _
      where
      a = δ (λ t → f (more t)) x
      b = erase (sample f) x
    focus f (end x) = +IdR _ ∙ δ-zero x ∙ sym (twice (f (end x)))
    focus f (more x) = +IdR _ ∙ cong (f (more x) +_) (cong₂ _+_ (δ-zero x) (erase-zero x) ∙ +IdL 0g)

  -- A single finite homotopy collapsing the whole row to its
  -- first k colors, all singleton. No ordering side conditions.
  contract : ∀ {m k} (f : C m k) x → δ (H f) x + H (δ f) x ≡ f x + normal f x
  contract {k = zero} f x = +IdR _ ∙ δ-no-block (λ _ → 0g) x ∙ sym (twice (f x))
  contract {zero} {suc k} f ()
  contract {suc m} {suc k} f x = cong (_+ H (δ f) x) (δ-add (firstH f) (extend (H g)) x)
    ∙ shuffle (δ (firstH f) x) (δ (extend (H g)) x) (firstH (δ f) x) (extend (H (δ g)) x)
    ∙ cong₂ _+_ (focus f x) tail
    ∙ middle (f x) (extend g x) (normal f x)
    where
    g = sample f
    tail : δ (extend (H g)) x + extend (H (δ g)) x ≡ extend g x + normal f x
    tail = cong (_+ extend (H (δ g)) x) (extend-δ (H g) x)
      ∙ sym (extend-add (δ (H g)) (H (δ g)) x)
      ∙ cong (λ u → extend u x) (funExt (contract g))
      ∙ extend-add g (normal g) x

  δ-square : ∀ {m k} (f : C m k) x → δ (δ f) x ≡ 0g
  δ-square f no-colors = refl
  δ-square f (skip x) = δ-square (λ t → f (skip t)) x
  δ-square f (end x) = δ-square (λ t → f (end t)) x
  δ-square f (more x) = cong (a +_) (cong (_+ b) distribute
    ∙ sym (+Assoc a b b) ∙ cong (a +_) (twice b) ∙ +IdR a) ∙ twice a
    where
    l = λ t → f (skip t)
    r = λ t → f (more t)
    e = λ t → f (end t)
    a = δ l x
    b = erase (δ e) x
    distribute : δ (λ t → l t + (δ r t + erase e t)) x ≡ a + b
    distribute = δ-add l (λ t → δ r t + erase e t) x
      ∙ cong (a +_) (δ-add (δ r) (erase e) x ∙ cong₂ _+_ (δ-square r x) (erase-δ e x) ∙ +IdL b)

  zero-H : ∀ {m k} (x : Cell m k) → H (λ _ → 0g) x ≡ 0g
  zero-H {k = zero} x = refl
  zero-H {zero} {suc k} ()
  zero-H {suc m} {suc k} x = cong₂ _+_ (first-zero x)
    (cong (λ u → extend u x) (funExt zero-H) ∙ extend-zero x) ∙ +IdL 0g
    where
    first-zero : (t : Cell (suc m) (suc k)) → firstH (λ _ → 0g) t ≡ 0g
    first-zero (skip t) = refl
    first-zero (end t) = refl
    first-zero (more t) = refl
    extend-zero : (t : Cell (suc m) (suc k)) → extend (λ _ → 0g) t ≡ 0g
    extend-zero (skip t) = erase-zero t
    extend-zero (end t) = refl
    extend-zero (more t) = refl
