{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteFilteredCochainElimination where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)

-- Split positive-count filtration. Within each column d preserves
-- positive count; b increases it by one. Coordinates are finite
-- products, and the last outgoing b is discarded at the cutoff.
module At (G : ℕ → AbGroup ℓ-zero)
  (d : ∀ j → AbGroupHom (G j) (G j))
  (b : ∀ j → AbGroupHom (G j) (G (suc j))) where
  module Gp (j : ℕ) = AbGroupStr (G j .snd)
  E : ℕ → Type₀
  E j = G j .fst
  D : ∀ j → E j → E j
  D j = d j .fst
  B : ∀ j → E j → E (suc j)
  B j = b j .fst

  Row : ℕ → ℕ → Type₀
  Row j zero = Unit
  Row j (suc n) = E j × Row (suc j) n
  zeros : ∀ j n → Row j n
  zeros j zero = tt
  zeros j (suc n) = Gp.0g j , zeros (suc j) n
  total : ∀ j n → E j → Row j n → Row j n
  total j zero u tt = tt
  total j (suc n) u (x , xs) = Gp._+_ j u (D j x) , total (suc j) n (B j x) xs

  ColumnFill : ℕ → Type₀
  ColumnFill j = (x : E j) → D j x ≡ Gp.0g j → Σ[ y ∈ E j ] D j y ≡ x
  Active : ℕ → ℕ → Type₀
  Active j zero = Unit
  Active j (suc n) = ColumnFill j × Active (suc j) n

  module Solve
    (twice : ∀ j x → Gp._+_ j x x ≡ Gp.0g j)
    (commute : ∀ j x → D (suc j) (B j x) ≡ B j (D j x))
    (coupling-square : ∀ j x → B (suc j) (B j x) ≡ Gp.0g (suc (suc j))) where

    private
      solve : ∀ j n → Active j n → (u v : E j) → D j u ≡ v → B j u ≡ Gp.0g (suc j)
        → (z : Row j n) → total j n v z ≡ zeros j n
        → Σ[ ys ∈ Row j n ] total j n u ys ≡ z
      solve j zero active u v dv bv tt eq = tt , refl
      solve j (suc n) (column-fill , active) u v dv bv (x , xs) eq = (y , tail .fst) , ΣPathP (head , tail .snd)
        where
        closed : D j (Gp._+_ j x u) ≡ Gp.0g j
        closed = IsGroupHom.pres· (d j .snd) x u ∙ cong (Gp._+_ j (D j x)) dv
          ∙ Gp.+Comm j (D j x) v ∙ cong fst eq
        first = column-fill (Gp._+_ j x u) closed
        y = first .fst
        head : Gp._+_ j u (D j y) ≡ x
        head = cong (Gp._+_ j u) (first .snd) ∙ cong (Gp._+_ j u) (Gp.+Comm j x u)
          ∙ Gp.+Assoc j u u x ∙ cong (λ a → Gp._+_ j a x) (twice j u) ∙ Gp.+IdL j x
        compatible : D (suc j) (B j y) ≡ B j x
        compatible = commute j y ∙ cong (B j) (first .snd) ∙ IsGroupHom.pres· (b j .snd) x u
          ∙ cong (Gp._+_ (suc j) (B j x)) bv ∙ Gp.+IdR (suc j) (B j x)
        tail = solve (suc j) n active (B j y) (B j x) compatible (coupling-square j y) xs (cong snd eq)

    -- The cone is acyclic if each of its associated graded cones has
    -- the specified filler. This works for any finite width, including
    -- zero, and constructs the primitive component by component.
    fill-cycles : ∀ j n → Active j n → (z : Row j n) → total j n (Gp.0g j) z ≡ zeros j n
      → Σ[ ys ∈ Row j n ] total j n (Gp.0g j) ys ≡ z
    fill-cycles j n active = solve j n active (Gp.0g j) (Gp.0g j) (IsGroupHom.pres1 (d j .snd)) (IsGroupHom.pres1 (b j .snd))
