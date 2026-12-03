{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryColoredCobar where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable as Exterior
import HopfInvariantOne.Algebra.ColoredCobarNormalization as Normal

-- Specialize the finite colored normalization to the actual partial
-- product of nonempty squarefree monomials. The normalized differential
-- uses the same coefficient function as ExteriorNormalizedFaces.
module At (n : ℕ) (ks : Vec.Vec ℕ n) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  module T = Exterior.At n
  module C = Normal.At T.A (λ a → Exterior.weight ks (a .fst)) T.table (T.homogeneous ks) V twice
  module D = C.Bar.D
  open AbGroupStr (V .snd) using (0g; +IdR)

  eval : (T.A → V .fst) → Maybe T.A → V .fst
  eval f nothing = 0g
  eval f (just a) = f a

  private
    total : ∀ f p → D.total f (Exterior.entries p) ≡ eval f p
    total f nothing = refl
    total f (just a) = +IdR _
    left : ∀ f p c → D.total (λ z → D.total f (T.table z c)) (Exterior.entries p)
      ≡ eval f (T.product p (just c))
    left f nothing c = refl
    left f (just a) c = +IdR _ ∙ total f (T.F.combine a c)
    right : ∀ f a p → D.total (λ z → D.total f (T.table a z)) (Exterior.entries p)
      ≡ eval f (T.product (just a) p)
    right f a nothing = refl
    right f a (just b) = +IdR _ ∙ total f (T.F.combine a b)

  coassociative : C.Bar.E.PositiveAssociative
  coassociative a b c f = left f (T.F.combine a b) c
    ∙ cong (eval f) (T.associative (just a) (just b) (just c))
    ∙ sym (right f a (T.F.combine b c))

  module Colors (m : ℕ) = C.Coalgebra coassociative m
