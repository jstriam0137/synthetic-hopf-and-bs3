{-# OPTIONS --safe --lossy-unification --syntactic-equality=1 --cubical --guardedness #-}
module WordCoherence where

-- A choice of the path witnessing functoriality of concatenation
-- with its composition law. This is needed one dimension higher
-- than the usual naturality of the suspension pinch.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathr-cancel)

private
  variable
    X Y Z : Type₀

  module At {X Y : Type₀} (f : X → Y) {x : X} where
    u : refl {x = x} ∙ refl ≡ refl
    u = sym (rUnit refl)

    base : cong f (refl {x = x} ∙ refl) ≡ refl ∙ refl
    base = cong (cong f) u ∙ rUnit refl

    Goal : (y : X) (p : x ≡ y) (z : X) (q : y ≡ z) → Type₀
    Goal y p z q = cong f (p ∙ q) ≡ cong f p ∙ cong f q

    act : {y z : X} (p : x ≡ y) (q : y ≡ z) → Goal y p z q
    act p q = J2 {P = λ _ _ → X} {d = λ y _ → y} Goal base p q

    start : act refl refl ≡ base
    start = J2Refl {P = λ _ _ → X} {d = λ y _ → y} Goal base

  open At using (act)

  abstract
    combine : {w x y z : X} (a : w ≡ x) (b : x ≡ y) (c : x ≡ z) →
      (a ∙ b) ∙ sym b ∙ c ≡ a ∙ c
    combine a b c = assoc _ _ _ ∙ cong (_∙ c) (compPathr-cancel (sym b) a)

  module Join {X Y Z : Type₀} (f : X → Y) (g : Y → Z) {x : X} where
    G : f x ≡ f x → g (f x) ≡ g (f x)
    G = cong g

    abstract
      base : At.base (g ∘ f) {x} ≡ cong G (At.base f) ∙ At.base g
      base = sym (cong (_∙ At.base g) (cong-∙ G (cong (cong f) (At.u f {x})) (rUnit refl))
        ∙ combine (cong G (cong (cong f) (At.u f {x}))) (cong G (rUnit refl)) (rUnit refl))

    Goal : (y : X) (p : x ≡ y) (z : X) (q : y ≡ z) → Type₀
    Goal y p z q = act (g ∘ f) p q ≡ cong (cong g) (act f p q) ∙ act g (cong f p) (cong f q)

    abstract
      composition : {y z : X} (p : x ≡ y) (q : y ≡ z) → Goal y p z q
      composition p q = J2 {P = λ _ _ → X} {d = λ y _ → y} Goal
        (At.start (g ∘ f) ∙ base ∙ cong₂ _∙_ (cong (cong G) (sym (At.start f))) (sym (At.start g))) p q

  -- The action can be extended along any pair of known path images.
  join : (f : X → Y) {x y z : X} (p : x ≡ y) (q : y ≡ z)
    {r : f x ≡ f y} {s : f y ≡ f z} → cong f p ≡ r → cong f q ≡ s → cong f (p ∙ q) ≡ r ∙ s
  join f p q a b = act f p q ∙ cong₂ _∙_ a b

  module Chain {X Y Z : Type₀} (f : X → Y) (g : Y → Z)
    {x y z : X} (p : x ≡ y) (q : y ≡ z) where

    Goal : (r : f x ≡ f y) (a : cong f p ≡ r) (s : f y ≡ f z) (b : cong f q ≡ s) → Type₀
    Goal r a s b =
      {t : g (f x) ≡ g (f y)} (c : cong g r ≡ t)
      {u : g (f y) ≡ g (f z)} (d : cong g s ≡ u) →
      join (g ∘ f) p q (cong (cong g) a ∙ c) (cong (cong g) b ∙ d)
        ≡ cong (cong g) (join f p q a b) ∙ join g r s c d

    Leaf : (t : g (f x) ≡ g (f y)) (c : cong (g ∘ f) p ≡ t)
           (u : g (f y) ≡ g (f z)) (d : cong (g ∘ f) q ≡ u) → Type₀
    Leaf t c u d = join (g ∘ f) p q (refl ∙ c) (refl ∙ d)
        ≡ cong (cong g) (join f p q refl refl) ∙ join g (cong f p) (cong f q) c d

    abstract
      leaf : Leaf _ refl _ refl
      leaf = cong₂ (join (g ∘ f) p q) (sym (rUnit refl)) (sym (rUnit refl))
        ∙ sym (rUnit (act (g ∘ f) p q))
        ∙ Join.composition f g p q
        ∙ cong₂ _∙_ (cong (cong (cong g)) (rUnit (act f p q)))
            (rUnit (act g (cong f p) (cong f q)))

      chain : {r : f x ≡ f y} (a : cong f p ≡ r) {s : f y ≡ f z} (b : cong f q ≡ s) → Goal r a s b
      chain a b = J2 {P = λ _ _ → f y ≡ f z} {d = λ _ _ → cong f q} Goal
        (J2 {P = λ _ _ → g (f y) ≡ g (f z)} {d = λ _ _ → cong (g ∘ f) q} Leaf leaf)
        a b

W : {x y : X} → (p q : x ≡ y) → x ≡ x
W p q = (p ∙ sym q) ∙ (p ∙ sym q) ∙ (p ∙ sym q)

actW : (f : X → Y) {x y : X} (p q : x ≡ y) → (λ i → f (W p q i)) ≡ W (λ i → f (p i)) (λ i → f (q i))
actW f p q = join f r (r ∙ r) a (join f r r a a)
  where
  r = p ∙ sym q
  a = act f p (sym q)

module For {X Y Z : Type₀} (f : X → Y) (g : Y → Z) {x y : X} (p q : x ≡ y) where
  private
    r = p ∙ sym q
    a = act f p (sym q)
    b = act g (cong f p) (sym (cong f q))
    c = Join.composition f g p (sym q)

  chainW :
    actW (g ∘ f) p q ≡ (λ i j → g (actW f p q i j)) ∙ actW g (cong f p) (cong f q)
  chainW =
    cong₂ (join (g ∘ f) r (r ∙ r)) c
      (cong₂ (join (g ∘ f) r r) c c ∙ Chain.chain f g r r a a b b)
    ∙ Chain.chain f g r (r ∙ r) a (join f r r a a) b (join g (cong f p ∙ sym (cong f q)) (cong f p ∙ sym (cong f q)) b b)

open For public
