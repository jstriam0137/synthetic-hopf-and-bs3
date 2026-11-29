{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PackedReaderWords where

open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Selected.ReaderTraceChain as Trace

module _ {ℓ} {X : Type ℓ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : X} where
  opaque
    pack9 :
      (a : x0 ≡ x1)
      (b : x1 ≡ x2)
      (c : x2 ≡ x3)
      (d : x3 ≡ x4)
      (e : x4 ≡ x5)
      (f : x5 ≡ x6)
      (g : x6 ≡ x7)
      (h : x7 ≡ x8)
      (j : x8 ≡ x9)
      → x0 ≡ x9
    pack9 a b c d e f g h j = a ∙ b ∙ c ∙ d ∙ e ∙ f ∙ g ∙ h ∙ j

    expand9 :
      (a : x0 ≡ x1)
      (b : x1 ≡ x2)
      (c : x2 ≡ x3)
      (d : x3 ≡ x4)
      (e : x4 ≡ x5)
      (f : x5 ≡ x6)
      (g : x6 ≡ x7)
      (h : x7 ≡ x8)
      (j : x8 ≡ x9)
      → pack9 a b c d e f g h j ≡ a ∙ b ∙ c ∙ d ∙ e ∙ f ∙ g ∙ h ∙ j
    expand9 a b c d e f g h j = refl



  congruent9 :
    {a a′ : x0 ≡ x1}
    {b b′ : x1 ≡ x2}
    {c c′ : x2 ≡ x3}
    {d d′ : x3 ≡ x4}
    {e e′ : x4 ≡ x5}
    {f f′ : x5 ≡ x6}
    {g g′ : x6 ≡ x7}
    {h h′ : x7 ≡ x8}
    {j j′ : x8 ≡ x9}
    → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → e ≡ e′ → f ≡ f′ → g ≡ g′ → h ≡ h′ → j ≡ j′
    → pack9 a b c d e f g h j ≡ pack9 a′ b′ c′ d′ e′ f′ g′ h′ j′
  congruent9 a b c d e f g h j i = pack9 (a i) (b i) (c i) (d i) (e i) (f i) (g i) (h i) (j i)

module _ {ℓ} {X : Type ℓ} {x y z t : X} where
  opaque
    pack3 : x ≡ y → y ≡ z → z ≡ t → x ≡ t
    pack3 p q r = p ∙ q ∙ r

    expand3 : (p : x ≡ y) (q : y ≡ z) (r : z ≡ t) → pack3 p q r ≡ p ∙ q ∙ r
    expand3 p q r = refl

module Chain {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} (observe : X → Y) where
  module O = Trace.Observation observe
  open O.Link using (after)
  module _ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : X} where
    pack-nine :
      (a : O.Link x0 x1)
      (b : O.Link x1 x2)
      (c : O.Link x2 x3)
      (d : O.Link x3 x4)
      (e : O.Link x4 x5)
      (f : O.Link x5 x6)
      (g : O.Link x6 x7)
      (h : O.Link x7 x8)
      (j : O.Link x8 x9)
      → O.image (O.next a (O.next b (O.next c (O.next d (O.next e (O.next f (O.next g (O.next h (O.last j)))))))))
        ≡ pack9 (after a) (after b) (after c) (after d) (after e) (after f) (after g) (after h) (after j)
    pack-nine a b c d e f g h j = sym (expand9 (after a) (after b) (after c) (after d) (after e) (after f) (after g) (after h) (after j))

  pack-three : ∀ {x y z t} (p : O.Link x y) (q : O.Link y z) (r : O.Link z t) →
    O.image (O.next p (O.next q (O.last r))) ≡ pack3 (after p) (after q) (after r)
  pack-three p q r = sym (expand3 (after p) (after q) (after r))
