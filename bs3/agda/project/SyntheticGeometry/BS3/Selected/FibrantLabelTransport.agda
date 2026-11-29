{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.FibrantLabelTransport where

-- Ordinary inductive identity is a fibrant type in Cubical Agda.  Its
-- proved equivalence with Path retains every chosen label path; no strict
-- equality, K, reflection or proof irrelevance is used here.  The explicit
-- comparisons below include the two cap paths of the native Path transport.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import Cubical.Data.Equality.Base as E
import Cubical.Data.Equality.Conversion as EC
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R

private variable ℓA ℓX ℓY ℓB : Level

private
  unit-cap : {X : Type ℓX} {x y : X} (p : x ≡ y)
    → cong (transport refl) p ∙ (refl ∙ transportRefl y) ≡ transportRefl x ∙ p
  unit-cap p = cong (cong (transport refl) p ∙_) (sym (lUnit (transportRefl _)))
    ∙ Square→compPath (λ i j → transportRefl (p i) j)

module Labels {A : Type ℓA} {X : Type ℓX} {n s : X} (edge : A → n ≡ s) where
  SquareAt = R.Labels.SquareAt edge

  change : {a b c d a′ b′ c′ d′ : A}
    → a E.≡ a′ → b E.≡ b′ → c E.≡ c′ → d E.≡ d′
    → SquareAt a b c d → SquareAt a′ b′ c′ d′
  change E.refl E.refl E.refl E.refl z = z

  mark-vertical : {a b a′ b′ : A} {z : SquareAt a b a b}
    → z ≡ R.vertical (edge a) (edge b)
    → (p : a E.≡ a′) (q r : b E.≡ b′) → q E.≡ r
    → change p q p r z ≡ R.vertical (edge a′) (edge b′)
  mark-vertical cap E.refl E.refl .E.refl E.refl = cap

  mark-horizontal : {a b a′ b′ : A} {z : SquareAt a b b a}
    → z ≡ R.horizontal (edge a) (edge b)
    → (p : a E.≡ a′) (q r : b E.≡ b′) (s : a E.≡ a′) → q E.≡ r → s E.≡ p
    → change p q r s z ≡ R.horizontal (edge a′) (edge b′)
  mark-horizontal cap E.refl E.refl .E.refl .E.refl E.refl E.refl = cap

  change-path : {a b c d a′ b′ c′ d′ : A}
    (p : a E.≡ a′) (q : b E.≡ b′) (r : c E.≡ c′) (s : d E.≡ d′)
    (z : SquareAt a b c d)
    → change p q r s z ≡ R.Labels.change edge (EC.eqToPath p) (EC.eqToPath q)
      (EC.eqToPath r) (EC.eqToPath s) z
  change-path E.refl E.refl E.refl E.refl z = sym (transportRefl z)

  vertical-path : {a b a′ b′ : A} {z : SquareAt a b a b}
    (cap : z ≡ R.vertical (edge a) (edge b))
    (p : a E.≡ a′) (q r : b E.≡ b′) (h : q E.≡ r)
    → change-path p q p r z
        ∙ R.Labels.mark-vertical edge cap (EC.eqToPath p) (EC.eqToPath q) (EC.eqToPath r)
          (cong EC.eqToPath (EC.eqToPath h))
      ≡ mark-vertical cap p q r h
  vertical-path {z = z} cap E.refl E.refl .E.refl E.refl =
    cong (sym (transportRefl z) ∙_) (unit-cap cap)
      ∙ compPathl-cancel (sym (transportRefl z)) cap

  horizontal-path : {a b a′ b′ : A} {z : SquareAt a b b a}
    (cap : z ≡ R.horizontal (edge a) (edge b))
    (p : a E.≡ a′) (q r : b E.≡ b′) (s : a E.≡ a′) (h : q E.≡ r) (k : s E.≡ p)
    → change-path p q r s z
        ∙ R.Labels.mark-horizontal edge cap (EC.eqToPath p) (EC.eqToPath q) (EC.eqToPath r)
          (EC.eqToPath s) (cong EC.eqToPath (EC.eqToPath h)) (cong EC.eqToPath (EC.eqToPath k))
      ≡ mark-horizontal cap p q r s h k
  horizontal-path {z = z} cap E.refl E.refl .E.refl .E.refl E.refl E.refl =
    cong (sym (transportRefl z) ∙_) (unit-cap cap)
      ∙ compPathl-cancel (sym (transportRefl z)) cap

module Map {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY} {n s : X}
  (f : X → Y) (edge : A → n ≡ s) where
  module L = Labels edge
  module T = Labels (λ a → cong f (edge a))

  push : {a b c d a′ b′ c′ d′ : A}
    (p : a E.≡ a′) (q : b E.≡ b′) (r : c E.≡ c′) (s : d E.≡ d′)
    (z : L.SquareAt a b c d)
    → R.map-square f (L.change p q r s z) ≡ T.change p q r s (R.map-square f z)
  push E.refl E.refl E.refl E.refl z = refl

  push-vertical : {a b a′ b′ : A} {z : L.SquareAt a b a b}
    (cap : z ≡ R.vertical (edge a) (edge b))
    (p : a E.≡ a′) (q r : b E.≡ b′) (h : q E.≡ r)
    → push p q p r z
        ∙ T.mark-vertical (cong (R.map-square f) cap ∙ R.Mapping.vertical-cap f (edge a) (edge b)) p q r h
      ≡ cong (R.map-square f) (L.mark-vertical cap p q r h)
        ∙ R.Mapping.vertical-cap f (edge a′) (edge b′)
  push-vertical {a} {b} cap E.refl E.refl .E.refl E.refl =
    sym (lUnit (cong (R.map-square f) cap ∙ R.Mapping.vertical-cap f (edge a) (edge b)))

  push-horizontal : {a b a′ b′ : A} {z : L.SquareAt a b b a}
    (cap : z ≡ R.horizontal (edge a) (edge b))
    (p : a E.≡ a′) (q r : b E.≡ b′) (s : a E.≡ a′) (h : q E.≡ r) (k : s E.≡ p)
    → push p q r s z
        ∙ T.mark-horizontal (cong (R.map-square f) cap ∙ R.Mapping.horizontal-cap f (edge a) (edge b)) p q r s h k
      ≡ cong (R.map-square f) (L.mark-horizontal cap p q r s h k)
        ∙ R.Mapping.horizontal-cap f (edge a′) (edge b′)
  push-horizontal {a} {b} cap E.refl E.refl .E.refl .E.refl E.refl E.refl =
    sym (lUnit (cong (R.map-square f) cap ∙ R.Mapping.horizontal-cap f (edge a) (edge b)))

module Reindex {A : Type ℓA} {B : Type ℓB} {X : Type ℓX} {n s : X}
  (c : A → B) (edge : B → n ≡ s) where
  module L = Labels (edge ∘ c)
  module T = Labels edge

  change : {a b d e a′ b′ d′ e′ : A}
    (p : a E.≡ a′) (q : b E.≡ b′) (r : d E.≡ d′) (s : e E.≡ e′)
    (z : L.SquareAt a b d e)
    → L.change p q r s z ≡ T.change (E.ap c p) (E.ap c q) (E.ap c r) (E.ap c s) z
  change E.refl E.refl E.refl E.refl z = refl

module SuspensionMap {A : Type ℓA} {B : Type ℓB} (c : A → B) where
  import Cubical.HITs.Susp as S
  module L = Labels (S.merid {A = A})
  module T = Labels (S.merid {A = B})
  f = S.suspFun c

  push : {a b d e a′ b′ d′ e′ : A} {out : B}
    (p : a E.≡ a′) (q : b E.≡ b′) (r : d E.≡ d′) (s : e E.≡ e′)
    (t : c e′ E.≡ out) (z : L.SquareAt a b d e)
    → T.change E.refl E.refl E.refl t (R.map-square f (L.change p q r s z))
      ≡ T.change (E.ap c p) (E.ap c q) (E.ap c r) (E.ap c s E.∙ t) (R.map-square f z)
  push E.refl E.refl E.refl E.refl E.refl z = refl

  push-vertical : {a b a′ b′ : A} {z : L.SquareAt a b a b}
    (cap : z ≡ R.vertical (S.merid a) (S.merid b))
    (p : a E.≡ a′) (q r : b E.≡ b′) (h : q E.≡ r)
    → push p q p r E.refl z
        ∙ T.mark-vertical
          (cong (R.map-square f) cap ∙ R.Mapping.vertical-cap f (S.merid a) (S.merid b))
          (E.ap c p) (E.ap c q) (E.ap c r E.∙ E.refl)
          (E.ap (E.ap c) h E.∙ E.sym (E.unitR (E.ap c r)))
      ≡ cong (R.map-square f) (L.mark-vertical cap p q r h)
        ∙ R.Mapping.vertical-cap f (S.merid a′) (S.merid b′)
  push-vertical {a} {b} cap E.refl E.refl .E.refl E.refl =
    sym (lUnit (cong (R.map-square f) cap ∙ R.Mapping.vertical-cap f (S.merid a) (S.merid b)))

  push-horizontal : {a b a′ b′ : A} {z : L.SquareAt a b b a}
    (cap : z ≡ R.horizontal (S.merid a) (S.merid b))
    (p : a E.≡ a′) (q r : b E.≡ b′) (s : a E.≡ a′) (h : q E.≡ r) (k : s E.≡ p)
    → push p q r s E.refl z
        ∙ T.mark-horizontal
          (cong (R.map-square f) cap ∙ R.Mapping.horizontal-cap f (S.merid a) (S.merid b))
          (E.ap c p) (E.ap c q) (E.ap c r) (E.ap c s E.∙ E.refl)
          (E.ap (E.ap c) h) (E.unitR (E.ap c s) E.∙ E.ap (E.ap c) k)
      ≡ cong (R.map-square f) (L.mark-horizontal cap p q r s h k)
        ∙ R.Mapping.horizontal-cap f (S.merid a′) (S.merid b′)
  push-horizontal {a} {b} cap E.refl E.refl .E.refl .E.refl E.refl E.refl =
    sym (lUnit (cong (R.map-square f) cap ∙ R.Mapping.horizontal-cap f (S.merid a) (S.merid b)))
