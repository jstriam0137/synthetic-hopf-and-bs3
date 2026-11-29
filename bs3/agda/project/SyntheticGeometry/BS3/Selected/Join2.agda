{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.Join2 where

-- Complete two-variable join data.  The interchange is a native square,
-- retaining all of the original polygon witness without truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
import Cubical.HITs.Join as J

private
  variable
    ℓA ℓB ℓC ℓD ℓP ℓQ ℓU ℓV : Level
    A : Type ℓA
    B : Type ℓB
    C : Type ℓC
    D : Type ℓD
    P : Type ℓP

record Data (A : Type ℓA) (B : Type ℓB) (C : Type ℓC) (D : Type ℓD)
  (P : Type ℓP) : Type (ℓ-max ℓA (ℓ-max ℓB (ℓ-max ℓC (ℓ-max ℓD ℓP)))) where
  field
    ll : A → C → P
    lr : A → D → P
    rl : B → C → P
    rr : B → D → P
    left-edge : (a : A) (c : C) (d : D) → ll a c ≡ lr a d
    right-edge : (b : B) (c : C) (d : D) → rl b c ≡ rr b d
    lower-edge : (c : C) (a : A) (b : B) → ll a c ≡ rl b c
    upper-edge : (d : D) (a : A) (b : B) → lr a d ≡ rr b d
    interchange : (a : A) (b : B) (c : C) (d : D)
      → Square (left-edge a c d) (right-edge b c d)
        (lower-edge c a b) (upper-edge d a b)
open Data

evaluate : Data A B C D P → J.join A B → J.join C D → P
evaluate r (J.inl a) (J.inl c) = ll r a c
evaluate r (J.inl a) (J.inr d) = lr r a d
evaluate r (J.inr b) (J.inl c) = rl r b c
evaluate r (J.inr b) (J.inr d) = rr r b d
evaluate r (J.inl a) (J.push c d j) = left-edge r a c d j
evaluate r (J.inr b) (J.push c d j) = right-edge r b c d j
evaluate r (J.push a b i) (J.inl c) = lower-edge r c a b i
evaluate r (J.push a b i) (J.inr d) = upper-edge r d a b i
evaluate r (J.push a b i) (J.push c d j) = interchange r a b c d i j

diagram : (J.join A B → J.join C D → P) → Data A B C D P
diagram f .ll a c = f (J.inl a) (J.inl c)
diagram f .lr a d = f (J.inl a) (J.inr d)
diagram f .rl b c = f (J.inr b) (J.inl c)
diagram f .rr b d = f (J.inr b) (J.inr d)
diagram f .left-edge a c d j = f (J.inl a) (J.push c d j)
diagram f .right-edge b c d j = f (J.inr b) (J.push c d j)
diagram f .lower-edge c a b i = f (J.push a b i) (J.inl c)
diagram f .upper-edge d a b i = f (J.push a b i) (J.inr d)
diagram f .interchange a b c d i j = f (J.push a b i) (J.push c d j)

evaluates : (f : J.join A B → J.join C D → P) (x : J.join A B) (y : J.join C D)
  → evaluate (diagram f) x y ≡ f x y
evaluates f (J.inl a) (J.inl c) = refl
evaluates f (J.inl a) (J.inr d) = refl
evaluates f (J.inr b) (J.inl c) = refl
evaluates f (J.inr b) (J.inr d) = refl
evaluates f (J.inl a) (J.push c d j) = refl
evaluates f (J.inr b) (J.push c d j) = refl
evaluates f (J.push a b i) (J.inl c) = refl
evaluates f (J.push a b i) (J.inr d) = refl
evaluates f (J.push a b i) (J.push c d j) = refl

mapping-out-iso : Iso (Data A B C D P) (J.join A B → J.join C D → P)
mapping-out-iso .Iso.fun = evaluate
mapping-out-iso .Iso.inv = diagram
mapping-out-iso .Iso.sec f = funExt (λ x → funExt (evaluates f x))
mapping-out-iso .Iso.ret r = refl

mapping-out : Data A B C D P ≃ (J.join A B → J.join C D → P)
mapping-out = isoToEquiv mapping-out-iso

reindex-left : {U : Type ℓU} {V : Type ℓV}
  → Data A B C D P → (U → A) → (V → B) → Data U V C D P
reindex-left r f g .ll = λ u → ll r (f u)
reindex-left r f g .lr = λ u → lr r (f u)
reindex-left r f g .rl = λ v → rl r (g v)
reindex-left r f g .rr = λ v → rr r (g v)
reindex-left r f g .left-edge = λ u → left-edge r (f u)
reindex-left r f g .right-edge = λ v → right-edge r (g v)
reindex-left r f g .lower-edge = λ c u v → lower-edge r c (f u) (g v)
reindex-left r f g .upper-edge = λ d u v → upper-edge r d (f u) (g v)
reindex-left r f g .interchange = λ u v → interchange r (f u) (g v)

reindex-right : {U : Type ℓU} {V : Type ℓV}
  → Data A B C D P → (U → C) → (V → D) → Data A B U V P
reindex-right r f g .ll a u = ll r a (f u)
reindex-right r f g .lr a v = lr r a (g v)
reindex-right r f g .rl b u = rl r b (f u)
reindex-right r f g .rr b v = rr r b (g v)
reindex-right r f g .left-edge a u v = left-edge r a (f u) (g v)
reindex-right r f g .right-edge b u v = right-edge r b (f u) (g v)
reindex-right r f g .lower-edge u = lower-edge r (f u)
reindex-right r f g .upper-edge v = upper-edge r (g v)
reindex-right r f g .interchange a b u v = interchange r a b (f u) (g v)

postcompose : {Q : Type ℓQ} → Data A B C D P → (P → Q) → Data A B C D Q
postcompose r f .ll a c = f (ll r a c)
postcompose r f .lr a d = f (lr r a d)
postcompose r f .rl b c = f (rl r b c)
postcompose r f .rr b d = f (rr r b d)
postcompose r f .left-edge a c d = cong f (left-edge r a c d)
postcompose r f .right-edge b c d = cong f (right-edge r b c d)
postcompose r f .lower-edge c a b = cong f (lower-edge r c a b)
postcompose r f .upper-edge d a b = cong f (upper-edge r d a b)
postcompose r f .interchange a b c d i j = f (interchange r a b c d i j)

post-evaluation : {Q : Type ℓQ} (r : Data A B C D P) (f : P → Q)
  (x : J.join A B) (y : J.join C D)
  → evaluate (postcompose r f) x y ≡ f (evaluate r x y)
post-evaluation r f (J.inl a) (J.inl c) = refl
post-evaluation r f (J.inl a) (J.inr d) = refl
post-evaluation r f (J.inr b) (J.inl c) = refl
post-evaluation r f (J.inr b) (J.inr d) = refl
post-evaluation r f (J.inl a) (J.push c d j) = refl
post-evaluation r f (J.inr b) (J.push c d j) = refl
post-evaluation r f (J.push a b i) (J.inl c) = refl
post-evaluation r f (J.push a b i) (J.inr d) = refl
post-evaluation r f (J.push a b i) (J.push c d j) = refl

left-evaluation : {U : Type ℓU} {V : Type ℓV}
  (r : Data A B C D P) (f : U → A) (g : V → B) (x : J.join U V) (y : J.join C D)
  → evaluate (reindex-left r f g) x y ≡ evaluate r (J.join→ f g x) y
left-evaluation r f g (J.inl a) (J.inl c) = refl
left-evaluation r f g (J.inl a) (J.inr d) = refl
left-evaluation r f g (J.inr b) (J.inl c) = refl
left-evaluation r f g (J.inr b) (J.inr d) = refl
left-evaluation r f g (J.inl a) (J.push c d j) = refl
left-evaluation r f g (J.inr b) (J.push c d j) = refl
left-evaluation r f g (J.push a b i) (J.inl c) = refl
left-evaluation r f g (J.push a b i) (J.inr d) = refl
left-evaluation r f g (J.push a b i) (J.push c d j) = refl

right-evaluation : {U : Type ℓU} {V : Type ℓV}
  (r : Data A B C D P) (f : U → C) (g : V → D) (x : J.join A B) (y : J.join U V)
  → evaluate (reindex-right r f g) x y ≡ evaluate r x (J.join→ f g y)
right-evaluation r f g (J.inl a) (J.inl c) = refl
right-evaluation r f g (J.inl a) (J.inr d) = refl
right-evaluation r f g (J.inr b) (J.inl c) = refl
right-evaluation r f g (J.inr b) (J.inr d) = refl
right-evaluation r f g (J.inl a) (J.push c d j) = refl
right-evaluation r f g (J.inr b) (J.push c d j) = refl
right-evaluation r f g (J.push a b i) (J.inl c) = refl
right-evaluation r f g (J.push a b i) (J.inr d) = refl
right-evaluation r f g (J.push a b i) (J.push c d j) = refl
