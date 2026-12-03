{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarCofaceSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
import Cubical.Data.Maybe.Base as Maybe
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredBarEndpointAlgebra using (Letter; start; finish; edge)
import HopfInvariantOne.Algebra.ColoredBarEndpointAlgebra as Endpoints

-- Realize the two endpoints and every interior colored coface as
-- adjacent merges in one associative word bar. This proves square-zero
-- for arbitrary color dependent cochains and any associative table.
module At (A Color : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR)
  module E = Endpoints.At A Color combine V twice
  module W = E.W
  module D = E.D

  edges : Color → D.Row → List E.L
  edges c [] = finish c ∷ []
  edges c ((u , d) ∷ xs) = edge c u d ∷ edges d xs
  encode : Color → D.Row → List E.L
  encode c xs = start c ∷ edges c xs
  pull : W.C → D.C
  pull h c xs = h (encode c xs)
  private
    rest-match : ∀ (f : D.C) (h : W.C) c u d xs → (∀ zs → f c zs ≡ h (edges c zs))
      → W.inner h (edge c u d) (edges d xs) ≡ D.rest f c u d xs
    rest-match f h c u d [] eq = +IdR _ ∙ E.multiplication (edge c u d) (finish d) (λ l → h (l ∷ []))
      ∙ cong (D.endpoint u) (sym (eq []))
    rest-match f h c u d ((v , e) ∷ xs) eq = cong₂ _+_
      (E.multiplication (edge c u d) (edge d v e) (λ l → h (l ∷ edges e xs))
        ∙ cong (D.product u v) (funExt (λ w → sym (eq ((w , e) ∷ xs)))))
      (rest-match (λ j ys → f c ((u , j) ∷ ys)) (W.prefix (edge c u d) h) d v e xs (λ ys → eq ((u , d) ∷ ys)))

  cofaces : ∀ h c xs → pull (W.d h) c xs ≡ D.δ (pull h) c xs
  cofaces h c [] = +IdL 0g
  cofaces h c ((u , d) ∷ xs) = cong₂ _+_
    (E.multiplication (start c) (edge c u d) (λ z → h (z ∷ edges d xs)))
    (rest-match (pull h) (W.prefix (start c) h) c u d xs (λ _ → refl))

  scan : List E.L → Maybe D.Row
  scan [] = nothing
  scan (start c ∷ ys) = nothing
  scan (finish c ∷ ys) = just []
  scan (edge c u d ∷ ys) = map-Maybe ((u , d) ∷_) (scan ys)
  scan-edges : ∀ c xs → scan (edges c xs) ≡ just xs
  scan-edges c [] = refl
  scan-edges c ((u , d) ∷ xs) = cong (map-Maybe ((u , d) ∷_)) (scan-edges d xs)
  extend : D.C → W.C
  extend f [] = 0g
  extend f (start c ∷ ys) = Maybe.rec 0g (f c) (scan ys)
  extend f (finish c ∷ ys) = 0g
  extend f (edge c u d ∷ ys) = 0g
  section-E : ∀ f → pull (extend f) ≡ f
  section-E f = funExt (λ c → funExt (λ xs → cong (Maybe.rec 0g (f c)) (scan-edges c xs)))

  module Law (assoc : E.PositiveAssociative) where
    module L = E.Law assoc
    module BarLaw = W.Law L.associative
    square : ∀ f c xs → D.δ (D.δ f) c xs ≡ 0g
    square f c xs = sym (cong (λ g → D.δ (D.δ g) c xs) (section-E f))
      ∙ cong (λ g → D.δ g c xs) (sym (funExt (λ b → funExt (cofaces (extend f) b))))
      ∙ sym (cofaces (W.d (extend f)) c xs) ∙ BarLaw.square (extend f) (encode c xs)
