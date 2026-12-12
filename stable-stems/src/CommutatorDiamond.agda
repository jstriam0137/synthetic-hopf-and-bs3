{-# OPTIONS --safe --cubical --guardedness #-}
module CommutatorDiamond where

-- Normalize the Cayley–Dickson diamond in coordinates x = ac, y = cb,
-- c and t = (ac)⁻¹db⁻¹. Its two maps become w ↦ x(−w) and
-- w ↦ [c,w](wy). Keep the paths back to the original four vertices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.HITs.Susp.Base using (Susp; north; south)
import SyntheticGeometry.BS3.CayleyDickson as CD
import SyntheticGeometry.BS3.JoinDiamond as D

module On (A : Type₀) (H : CD.Imaginaroid A)
  (assoc : (x y z : Susp A) → CD.Imaginaroid.multiply H (CD.Imaginaroid.multiply H x y) z
    ≡ CD.Imaginaroid.multiply H x (CD.Imaginaroid.multiply H y z)) where

  module C = CD.Double A H assoc
  open C using (X; _*_; inverse-right; module Mixed)
  open CD.Imaginaroid H using (negative; unit-left; unit-right; conjugate-inverse; conjugate-product)
    renaming (conjugate to inv)
  open D.Shape X X using (Diamond)

  commutator : X → X → X
  commutator c w = ((c * w) * inv c) * inv w

  private
    abstract
      cancel-left : (a b : X) → inv a * (a * b) ≡ b
      cancel-left a b = sym (assoc (inv a) a b)
        ∙ cong (_* b) (conjugate-inverse a) ∙ unit-left b

      cancel-right : (a b : X) → (a * b) * inv b ≡ a
      cancel-right a b = assoc a b (inv b) ∙ cong (a *_) (inverse-right b) ∙ unit-right a

      cancel-left' : (a b : X) → a * (inv a * b) ≡ b
      cancel-left' a b = sym (assoc a (inv a) b)
        ∙ cong (_* b) (inverse-right a) ∙ unit-left b

      cancel-right' : (a b : X) → (a * inv b) * b ≡ a
      cancel-right' a b = assoc a (inv b) b ∙ cong (a *_) (conjugate-inverse b) ∙ unit-right a

  record Four : Type₀ where
    constructor tuple
    field α β γ δ : X
  open Four

  change : Four → Four
  change (tuple a b c d) = tuple (a * c) (c * b) c (Mixed.s a b c d)

  undo : Four → Four
  undo (tuple x y c t) = tuple (x * inv c) (inv c * y) c ((x * t) * (inv c * y))

  abstract
    section : (r : Four) → change (undo r) ≡ r
    section (tuple x y c t) =
      let a = x * inv c
          b = inv c * y
          d = (x * t) * b
          ac = cancel-right' x c
          cb = cancel-left' c y
          top = cong (λ z → (z * d) * inv b) (sym (conjugate-product a c) ∙ cong inv ac)
            ∙ assoc (inv x) d (inv b) ∙ cong (inv x *_) (cancel-right (x * t) b)
            ∙ cancel-left x t
      in λ i → tuple (ac i) (cb i) c (top i)

    retract : (r : Four) → undo (change r) ≡ r
    retract (tuple a b c d) =
      let t = Mixed.s a b c d
          r = cancel-right a c
          l = cancel-left c b
          h = cong₂ _*_ (assoc a c t ∙ Mixed.cancellation a b c d) l ∙ cancel-right' d b
      in λ i → tuple (r i) (l i) c (h i)

  coordinates : Iso Four Four
  coordinates = iso change undo section retract

  module At (a b c d : X) where
    module M = Mixed a b c d
    x = a * c
    y = c * b
    t = M.s

    first-map second-map : X → X
    first-map w = x * negative w
    second-map w = commutator c w * (w * y)

    private
      abstract
        second-value : (w : X) → second-map w ≡ c * (w * b)
        second-value w =
          let v = (c * w) * inv c
          in assoc v (inv w) (w * y) ∙ cong (v *_) (cancel-left w y)
            ∙ assoc (c * w) (inv c) y ∙ cong ((c * w) *_) (cancel-left c b) ∙ assoc c w b

      f : first-map ≡ M.f
      f i w = assoc a c (negative w) i
      g : second-map ≡ M.g
      g = funExt second-value

    normalized : Diamond (first-map south) (first-map t) (second-map north) (second-map t)
    normalized = D.Image.diamond first-map second-map south t north t (D.Suspension.diamond A t)

    -- Both transports are retained. The second uses exactly the original
    -- four corner identifications, including the specified associator.
    private
      shape : I → Type₀
      shape i = Diamond (f i south) (f i t) (g i north) (g i t)
      corners : I → Type₀
      corners i = Diamond (M.first i) (M.second i) (M.third i) (M.fourth i)

    result : Diamond x (negative d * inv b) y (inv a * d)
    result = transport (λ i → corners i) (transport (λ i → shape i) normalized)

    abstract
      agrees : result ≡ M.diamond
      agrees = cong (transport (λ i → corners i)) (fromPathP {A = shape}
        (λ i → D.Image.diamond (f i) (g i) south t north t (D.Suspension.diamond A t)))

      square-agrees : D.Shape.square X X _ _ _ _ result ≡ M.square
      square-agrees = cong (D.Shape.square X X _ _ _ _) agrees
