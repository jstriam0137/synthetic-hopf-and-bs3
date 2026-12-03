{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarBigradedComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; _+_; _≡ᵇ_)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
import HopfInvariantOne.Algebra.ColoredCobarFromCofaceSquare as Raw
import HopfInvariantOne.Algebra.ColoredCobarDegreeProjection as Degree
import HopfInvariantOne.Algebra.ColoredCobarWeightComponents as Weights
import HopfInvariantOne.Algebra.ColoredCobarFiniteComparison as Cmp

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b))
  (V : AbGroup ℓ-zero) (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd))
  (m : ℕ) where
  module F = Cmp.At A combine V twice m
  module R = Raw.At A combine V twice m
  module D = Degree.At A combine V twice m
  module W = Weights.At A weight combine preserves V twice m
  open F using (Colored; Normal; cz; nz; addC)
  open R using (δ; ∂; i; ColoredSquare)
  open W using (cutN; cutC)
  open D using (selectN; selectC; down)
  module FromSquare (square : ColoredSquare) where
    module P = R.FromSquare square

    -- Set s = degree p and w = (_≡ᵇ t) to obtain the named N→C
    -- comparison at each bidegree (p,t). Both primitives retain weight t.
    surjective : ∀ s w c → selectC s zero m c ≡ c → cutC w zero m c ≡ c → δ c ≡ cz zero m
      → Σ[ v ∈ Normal zero m ] (selectN s zero m v ≡ v) × (cutN w zero m v ≡ v) × (∂ v ≡ nz zero m) ×
        (Σ[ h ∈ Colored zero m ] (selectC (down s) zero m h ≡ h) × (cutC w zero m h ≡ h)
          × (addC zero m (δ h) (i v) ≡ c))
    surjective s w c degree weight-c closed =
      cutN w zero m v , (W.commuteN s w zero m v ∙ cong (cutN w zero m) (z .snd .fst)) , W.idemN w zero m v , cycle ,
      cutC w zero m h , (W.commuteC (down s) w zero m h ∙ cong (cutC w zero m) (hs .snd .fst)) , W.idemC w zero m h , represents
      where
      z = P.surjective s c degree closed
      v = z .fst
      hs = z .snd .snd .snd
      h = hs .fst
      cycle : ∂ (cutN w zero m v) ≡ nz zero m
      cycle = sym (W.∂-cut w v) ∙ cong (cutN w zero m) (z .snd .snd .fst) ∙ W.nz-cut w zero m
      represents : addC zero m (δ (cutC w zero m h)) (i (cutN w zero m v)) ≡ c
      represents = sym (cong₂ (addC zero m) (W.δ-cut w h) (W.include-cut w zero m v))
        ∙ sym (W.add-cut w zero m (δ h) (i v)) ∙ cong (cutC w zero m) (hs .snd .snd) ∙ weight-c

    reflects : ∀ s w v → selectN s zero m v ≡ v → cutN w zero m v ≡ v → ∂ v ≡ nz zero m
      → ∀ h → δ h ≡ i v → Σ[ a ∈ Normal zero m ] (selectN (down s) zero m a ≡ a) ×
        (cutN w zero m a ≡ a) × (∂ a ≡ v)
    reflects s w v degree weight-v closed h eq = cutN w zero m a ,
      (W.commuteN (down s) w zero m a ∙ cong (cutN w zero m) (z .snd .fst)) , W.idemN w zero m a ,
      (sym (W.∂-cut w a) ∙ cong (cutN w zero m) (z .snd .snd) ∙ weight-v)
      where
      z = P.reflects s v degree closed h eq
      a = z .fst
