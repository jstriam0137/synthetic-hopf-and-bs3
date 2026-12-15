{-# OPTIONS --safe --cubical --guardedness #-}
module Taylor where

-- The algebraic part of Taylor's theorem.  The only obstruction needed
-- concerns binary operations.  We avoid multidegrees on arbitrary products.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; _and_; _⊕_; if_then_else_; ⊕-identityʳ)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin.Recursive.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Data.Maybe.Base as M
open import Cubical.Data.Bool using (true≢false; false≢true)
open import Cubical.Relation.Nullary.Base using (Discrete; yes; no)
import Cubical.Data.Empty as Empty

-- On spheres, p is the parity of the ordinary unpointed degree.
record Parity (X : Type₀) (b : X) (p : (X → X) → Bool) : Type₀ where
  field
    connected : (x : X) → PT.∥ x ≡ b ∥₁
    identity : p (λ x → x) ≡ true
    constant : p (λ _ → b) ≡ false
    composition : (f g : X → X) → p (λ x → f (g x)) ≡ (p f and p g)
    diagonal : (h : X → X → X)
      → p (λ x → h x x) ≡ (p (λ x → h x b) ⊕ p (h b))
    exclusive : (h : X → X → X)
      → p (λ x → h x b) ≡ true → p (h b) ≡ false

-- A selector denotes either the constant basepoint or one input.
Selector : ℕ → Type₀
Selector k = Maybe (Fin k)

select : {A : Type₀} {k : ℕ} → A → Selector k → (Fin k → A) → A
select b nothing  x = b
select b (just i) x = x i

cons : {A : Type₀} {k : ℕ} → A → (Fin k → A) → Fin (suc k) → A
cons x xs fzero    = x
cons x xs (fsuc i) = xs i

module Reduction {X : Type₀} {b : X} {p : (X → X) → Bool} (P : Parity X b p) where
  open Parity P

  -- Paths are only needed under propositional truncation.
  to-base : (q : X → Bool) (x : X) → q x ≡ q b
  to-base q x = PT.rec (isSetBool _ _) (cong q) (connected x)

  finite : {k : ℕ} (a : Fin k → X) → PT.∥ a ≡ (λ _ → b) ∥₁
  finite {zero} a = PT.∣ funExt (λ ()) ∣₁
  finite {suc k} a = PT.map2
    (λ q r → funExt λ { fzero → q ; (fsuc i) → funExt⁻ r i })
    (connected (a fzero)) (finite {k} (λ i → a (fsuc i)))

  -- If the head coordinate is odd, the entire tail contributes zero.
  split : (h : X → X → X) (u : X → X)
    → p (λ x → h (u x) x) ≡ (if p (λ x → h x b) then p u else p (h b))
  split h u =
    diagonal (λ x → h (u x))
    ∙ cong₂ _⊕_ (composition (λ x → h x b) u) (to-base (λ x → p (h x)) (u b))
    ∙ choose _ refl
    where
    choose : (a : Bool) → p (λ x → h x b) ≡ a
      → ((a and p u) ⊕ p (h b)) ≡ (if a then p u else p (h b))
    choose false _ = refl
    choose true e = cong (p u ⊕_) (exclusive h e) ∙ ⊕-identityʳ (p u)

  pick : (k : ℕ) → ((Fin k → X) → X) → Selector k
  pick zero f = nothing
  pick (suc k) f =
    if p (λ x → f (cons x (λ _ → b))) then just fzero
    else map-Maybe fsuc (pick k (λ xs → f (cons b xs)))

  substitution : (k : ℕ) (f : (Fin k → X) → X) (g : Fin k → X → X)
    → p (λ t → f (λ i → g i t)) ≡ select false (pick k f) (λ i → p (g i))
  substitution zero f g =
    cong p (funExt λ t → cong f (funExt λ ()))
    ∙ to-base (λ x → p (λ _ → x)) (f (λ ())) ∙ constant
  substitution (suc k) f g =
    cong p (funExt λ t → cong f (funExt λ { fzero → refl ; (fsuc i) → refl }))
    ∙ split h (g fzero)
    ∙ cong (λ a → if a then p (g fzero) else p (h b)) at-base
    ∙ finish head
    where
    tail : Fin k → X → X
    tail i = g (fsuc i)
    rest : (Fin k → X) → X
    rest xs = f (cons b xs)
    h : X → X → X
    h x t = f (cons x (λ i → tail i t))
    head = p (λ x → f (cons x (λ _ → b)))
    at-base : p (λ x → h x b) ≡ head
    at-base = PT.rec (isSetBool _ _) (cong (λ xs → p (λ x → f (cons x xs))))
                      (finite {k} (λ i → tail i b))
    shift : (s : Selector k) → select false s (λ i → p (tail i))
          ≡ select false (map-Maybe fsuc s) (λ i → p (g i))
    shift nothing  = refl
    shift (just i) = refl
    finish : (a : Bool) → (if a then p (g fzero) else p (h b))
      ≡ select false (if a then just fzero else map-Maybe fsuc (pick k rest)) (λ i → p (g i))
    finish true = refl
    finish false = substitution k rest tail ∙ shift (pick k rest)

-- A signature has any set of symbols, each of finite arity (possibly zero).
-- Every law can have its own variable context. No enumeration of laws or
-- symbols, finiteness of the theory or decidable equality on them is needed.
module Theory {Symbol : Type₀} (arity : Symbol → ℕ) where
  data Term (V : Type₀) : Type₀ where
    var : V → Term V
    app : (s : Symbol) → (Fin (arity s) → Term V) → Term V

  Algebra : Type₀ → Type₀
  Algebra A = (s : Symbol) → (Fin (arity s) → A) → A

  eval : {A V : Type₀} → Algebra A → Term V → (V → A) → A
  eval F (var v) a = a v
  eval F (app s ts) a = F s (λ i → eval F (ts i) a)

  Valid : {A V : Type₀} → Algebra A → Term V → Term V → Type₀
  Valid {A} {V} F l r = (a : V → A) → eval F l a ≡ eval F r a

  Choices = (s : Symbol) → Selector (arity s)

  pointed : {A : Type₀} → A → Choices → Algebra A
  pointed b c s = select b (c s)

  model : Choices → Algebra Bool
  model = pointed false

  -- Evaluate a term once in the free pointed set on its variables.
  -- The answer is either nothing (the basepoint) or just a variable.
  module Readback (c : Choices) {V : Type₀} where
    result : Term V → Maybe V
    result t = eval (pointed nothing c) t just

    read : {A : Type₀} (b : A) (a : V → A) (t : Term V)
      → M.rec b a (result t) ≡ eval (pointed b c) t a
    read b a (var v) = refl
    read b a (app s ts) with c s
    ... | nothing = refl
    ... | just i = read b a (ts i)

    -- Boolean assignments distinguish different variable names whenever
    -- the variable context is discrete, as for Fin k or natural numbers.
    distinguish : Discrete V → (u v : Maybe V)
      → ((a : V → Bool) → M.rec false a u ≡ M.rec false a v) → u ≡ v
    distinguish d nothing nothing e = refl
    distinguish d nothing (just y) e = Empty.rec (false≢true (e (λ _ → true)))
    distinguish d (just x) nothing e = Empty.rec (true≢false (e (λ _ → true)))
    distinguish d (just x) (just y) e = cong just (recover y (e test))
      where
      test : V → Bool
      test z with d x z
      ... | yes _ = true
      ... | no _ = false
      at-x : test x ≡ true
      at-x with d x x
      ... | yes _ = refl
      ... | no neq = Empty.rec (neq refl)
      recover : (z : V) → test x ≡ test z → x ≡ z
      recover z h with d x z
      ... | yes eq = eq
      ... | no _ = Empty.rec (true≢false (sym at-x ∙ h))

    lift-law : Discrete V → (l r : Term V) → Valid (model c) l r
      → {A : Type₀} (b : A) → Valid (pointed b c) l r
    lift-law d l r law b a = sym (read b a l) ∙ cong (M.rec b a) eq ∙ read b a r
      where
      eq = distinguish d (result l) (result r)
        (λ v → read false v l ∙ law v ∙ sym (read false v r))

  module Transfer {X : Type₀} {b : X} {p : (X → X) → Bool}
                  (P : Parity X b p) (F : Algebra X) where
    open Reduction P
    choices : Choices
    choices s = pick (arity s) (F s)

    -- Test each variable on a single copy of X. False names the constant
    -- at b, and true names the identity.
    test : Bool → X → X
    test false _ = b
    test true  x = x

    reads : (v : Bool) → p (test v) ≡ v
    reads false = Parity.constant P
    reads true = Parity.identity P

    value : {V : Type₀} (t : Term V) (a : V → Bool)
      → p (λ x → eval F t (λ v → test (a v) x)) ≡ eval (model choices) t a
    value (var v) a = reads (a v)
    value (app s ts) a =
      substitution (arity s) (F s) (λ i x → eval F (ts i) (λ v → test (a v) x))
      ∙ cong (model choices s) (funExt λ i → value (ts i) a)

    preserves : {V : Type₀} (l r : Term V)
      → Valid F l r → Valid (model choices) l r
    preserves l r h a = sym (value l a)
      ∙ cong p (funExt λ x → h (λ v → test (a v) x)) ∙ value r a

    preserves-merely : {V : Type₀} (l r : Term V)
      → PT.∥ Valid F l r ∥₁ → Valid (model choices) l r
    preserves-merely l r h a = PT.rec (isSetBool _ _) (λ e → preserves l r e a) h

  module Laws {I : Type₀} (V : I → Type₀) (l r : (i : I) → Term (V i)) where
    Satisfies : {A : Type₀} → Algebra A → Type₀
    Satisfies F = (i : I) → Valid F (l i) (r i)

    -- An explicit model on two elements, all constants equal to false.
    Undemanding = Σ[ c ∈ Choices ] Satisfies (model c)

    universal : ((i : I) → Discrete (V i)) → Undemanding
      → {A : Type₀} (b : A) → Σ[ G ∈ Algebra A ] Satisfies G
    universal d (c , sat) b =
      pointed b c , λ i → Readback.lift-law c (d i) (l i) (r i) (sat i) b

    undemanding : {X : Type₀} {b : X} {p : (X → X) → Bool}
      → Parity X b p → (F : Algebra X) → Satisfies F → Undemanding
    undemanding P F sat = T.choices , λ i → T.preserves (l i) (r i) (sat i)
      where module T = Transfer P F
