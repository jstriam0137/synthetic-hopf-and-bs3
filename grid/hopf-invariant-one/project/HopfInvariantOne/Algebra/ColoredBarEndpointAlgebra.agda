{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredBarEndpointAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap as Raw
import HopfInvariantOne.Algebra.AssociativeWordBarSquare as Bar

data Letter (A Color : Type₀) : Type₀ where
  start finish : Color → Letter A Color
  edge : Color → Slot A → Color → Letter A Color

module At (A Color : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR)
  module D = Raw.At A Color combine V twice
  L = Letter A Color
  eps : Slot A → L → List L
  eps unit l = l ∷ []
  eps (pos a) l = []
  edges : Color → Slot A → Slot A → Color → List L
  edges c unit v d = edge c v d ∷ []
  edges c (pos a) unit d = edge c (pos a) d ∷ []
  edges c (pos a) (pos b) d = map (λ z → edge c (pos z) d) (combine a b)

  terms : L → L → List L
  terms (finish c) l = []
  terms (start c) (start d) = []
  terms (start c) (finish d) = []
  terms (start c) (edge d u e) = eps u (start e)
  terms (edge c u d) (start e) = []
  terms (edge c u d) (finish e) = eps u (finish c)
  terms (edge c u d) (edge e v g) = edges c u v g

  op : L → L → (L → V .fst) → V .fst
  op (finish c) l h = 0g
  op (start c) (start d) h = 0g
  op (start c) (finish d) h = 0g
  op (start c) (edge d u e) h = D.endpoint u (h (start e))
  op (edge c u d) (start e) h = 0g
  op (edge c u d) (finish e) h = D.endpoint u (h (finish c))
  op (edge c u d) (edge e v g) h = D.product u v (λ w → h (edge c w g))
  module W = Bar.At L terms V twice

  private
    eps-sum : ∀ u l f → W.sum f (eps u l) ≡ D.endpoint u (f l)
    eps-sum unit l f = +IdR (f l)
    eps-sum (pos a) l f = refl
    map-sum : ∀ (g : A → L) f ys → W.sum f (map g ys) ≡ D.total (λ a → f (g a)) ys
    map-sum g f [] = refl
    map-sum g f (y ∷ ys) = cong (f (g y) +_) (map-sum g f ys)
    edges-sum : ∀ c u v d f → W.sum f (edges c u v d) ≡ D.product u v (λ z → f (edge c z d))
    edges-sum c unit v d f = +IdR _
    edges-sum c (pos a) unit d f = +IdR _
    edges-sum c (pos a) (pos b) d f = map-sum (λ z → edge c (pos z) d) f (combine a b)
  multiplication : ∀ p q f → W.mul p q f ≡ op p q f
  multiplication (finish c) q f = refl
  multiplication (start c) (start d) f = refl
  multiplication (start c) (finish d) f = refl
  multiplication (start c) (edge d u e) f = eps-sum u (start e) f
  multiplication (edge c u d) (start e) f = refl
  multiplication (edge c u d) (finish e) f = eps-sum u (finish c) f
  multiplication (edge c u d) (edge e v g) f = edges-sum c u v g f

  PositiveAssociative = (a b c : A) (f : A → V .fst)
    → D.total (λ z → D.total f (combine z c)) (combine a b)
    ≡ D.total (λ z → D.total f (combine a z)) (combine b c)

  private
    eps-zero : ∀ u → D.endpoint u 0g ≡ 0g
    eps-zero unit = refl
    eps-zero (pos a) = refl
    sum-zero : ∀ xs → D.total (λ _ → 0g) xs ≡ 0g
    sum-zero [] = refl
    sum-zero (x ∷ xs) = +IdL _ ∙ sum-zero xs
    prod-zero : ∀ u v → D.product u v (λ _ → 0g) ≡ 0g
    prod-zero unit v = refl
    prod-zero (pos a) unit = refl
    prod-zero (pos a) (pos b) = sum-zero (combine a b)
    op-zero : ∀ p q → op p q (λ _ → 0g) ≡ 0g
    op-zero (finish c) q = refl
    op-zero (start c) (start d) = refl
    op-zero (start c) (finish d) = refl
    op-zero (start c) (edge d u e) = eps-zero u
    op-zero (edge c u d) (start e) = refl
    op-zero (edge c u d) (finish e) = eps-zero u
    op-zero (edge c u d) (edge e v g) = prod-zero u v

    eps-left : ∀ u v g → D.endpoint u (D.endpoint v g) ≡ D.product u v (λ w → D.endpoint w g)
    eps-left unit v g = refl
    eps-left (pos a) unit g = refl
    eps-left (pos a) (pos b) g = sym (sum-zero (combine a b))
    eps-right : ∀ u v g → D.product u v (λ w → D.endpoint w g) ≡ D.endpoint v (D.endpoint u g)
    eps-right unit unit g = refl
    eps-right unit (pos b) g = refl
    eps-right (pos a) unit g = refl
    eps-right (pos a) (pos b) g = sum-zero (combine a b)

  module Law (assoc : PositiveAssociative) where
    private
      slot-assoc : ∀ u v w h → D.product u v (λ a → D.product a w h) ≡ D.product v w (λ a → D.product u a h)
      slot-assoc unit v w h = refl
      slot-assoc (pos a) unit w h = refl
      slot-assoc (pos a) (pos b) unit h = refl
      slot-assoc (pos a) (pos b) (pos c) h = assoc a b c (λ z → h (pos z))

      op-assoc : ∀ p q r h → op p q (λ z → op z r h) ≡ op q r (λ z → op p z h)
      op-assoc (finish c) q r h = sym (op-zero q r)
      op-assoc (start c) (finish d) r h = refl
      op-assoc (start c) (start d) (start e) h = refl
      op-assoc (start c) (start d) (finish e) h = refl
      op-assoc (start c) (start d) (edge e u g) h = sym (eps-zero u)
      op-assoc (start c) (edge d u e) (start g) h = eps-zero u
      op-assoc (start c) (edge d u e) (finish g) h = refl
      op-assoc (start c) (edge d u e) (edge f v g) h = eps-left u v (h (start g))
      op-assoc (edge c u d) (finish e) r h = eps-zero u
      op-assoc (edge c u d) (start e) (start g) h = refl
      op-assoc (edge c u d) (start e) (finish g) h = refl
      op-assoc (edge c u d) (start e) (edge f v g) h = sym (eps-zero v)
      op-assoc (edge c u d) (edge e v g) (start h) f = prod-zero u v
      op-assoc (edge c u d) (edge e v g) (finish h) f = eps-right u v (f (finish c))
      op-assoc (edge c u d) (edge e v g) (edge h w j) f = slot-assoc u v w (λ z → f (edge c z j))

    associative : W.Associative
    associative p q r h = multiplication p q (λ z → W.mul z r h)
      ∙ cong (op p q) (funExt (λ z → multiplication z r h)) ∙ op-assoc p q r h
      ∙ sym (cong (op q r) (funExt (λ z → multiplication p z h)))
      ∙ sym (multiplication q r (λ z → W.mul p z h))
