{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarDegreewiseComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarVertexDegree using (vertices)
import HopfInvariantOne.Algebra.ColoredCobarFiniteComparison as Comparison
import HopfInvariantOne.Algebra.ColoredCobarDegreeProjection as Degrees

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  module F = Comparison.At A combine V twice m
  open F using (module K; Colored; Normal; addC; include; cz; nz)
  open Degrees.At A combine V twice m
  -- Number of selected vertices is the bar degree plus one.
  degree : ℕ → Select
  degree q v = v ≡ᵇ suc q

  private
    gate-idem : ∀ b x → gate b (gate b x) ≡ gate b x
    gate-idem false x = refl
    gate-idem true x = refl
    cid : ∀ s j n c → selectC s j n (selectC s j n c) ≡ selectC s j n c
    cid s j zero tt = refl
    cid s j (suc n) (f , fs) = ΣPathP (funExt (λ t → funExt (λ x → gate-idem (s (vertices x)) (f t x))) , cid s (suc j) n fs)
    nid : ∀ s j n v → selectN s j n (selectN s j n v) ≡ selectN s j n v
    nid s j zero tt = refl
    nid s j (suc n) (v , vs) = ΣPathP (funExt (λ t → gate-idem (s (suc j)) (v t)) , nid s (suc j) n vs)

  module UsingPrimitive
    (solve-cone : (z : K.F.Row zero m) → K.F.total zero m (K.F.Gp.0g zero) z ≡ K.F.zeros zero m
      → Σ[ y ∈ K.F.Row zero m ] K.F.total zero m (K.F.Gp.0g zero) y ≡ z) where
    module Chain = F.UsingPrimitive solve-cone
    open Chain using (δ; ∂; i)

    -- For s = degree q this locates the normalized representative in
    -- degree q and the colored primitive in degree q-1. It also works
    -- for an arbitrary combination of chosen degrees, including zero.
    surjective : ∀ s c → selectC s zero m c ≡ c → δ c ≡ cz zero m
      → Σ[ v ∈ Normal zero m ] (selectN s zero m v ≡ v) × (∂ v ≡ nz zero m) ×
        (Σ[ h ∈ Colored zero m ] (selectC (down s) zero m h ≡ h) × (addC zero m (δ h) (i v) ≡ c))
    surjective s c supported closed = selectN s zero m v , nid s zero m v , cycle ,
      selectC (down s) zero m h , cid (down s) zero m h , represents
      where
      pair = Chain.surjective-cycle c closed
      v = pair .fst
      h = pair .snd .snd .fst
      cycle : ∂ (selectN s zero m v) ≡ nz zero m
      cycle = sym (∂-select (up s) v) ∙ cong (selectN (up s) zero m) (pair .snd .fst) ∙ zeroN (up s) zero m
      represents : addC zero m (δ (selectC (down s) zero m h)) (i (selectN s zero m v)) ≡ c
      represents = sym (cong₂ (addC zero m) (δ-select s h) (inclusion s zero m v))
        ∙ sym (addition s zero m (δ h) (i v)) ∙ cong (selectC s zero m) (pair .snd .snd .snd) ∙ supported

    reflects : ∀ s v → selectN s zero m v ≡ v → ∂ v ≡ nz zero m
      → ∀ h → δ h ≡ i v → Σ[ a ∈ Normal zero m ] (selectN (down s) zero m a ≡ a) × (∂ a ≡ v)
    reflects s v supported closed h eq = selectN (down s) zero m a , nid (down s) zero m a ,
      sym (∂-select s a) ∙ cong (selectN s zero m) (pair .snd) ∙ supported
      where
      pair = Chain.reflects-boundary v closed h eq
      a = pair .fst


  module FromSquare (square : K.Slices.SlicesSquareZero) where
    module Exact = K.FromSquare square
    open UsingPrimitive Exact.acyclic public
  module FromFiniteSquare (square : F.Finite.FiniteSquare) where
    open UsingPrimitive (F.Finite.acyclic square) public
