{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.SparseLabelRecognition where

-- A true private-row bit determines its one source label. The two
-- remaining labels are explicitly distinguished.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import HopfInvariantOne.Algebra.SparseFiniteCutProbes as F
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T

hit : (q : F.Probe) → F.match q (F.which q) ≡ true
hit F.qO = refl
hit F.qL₁ = refl
hit F.qL₂ = refl
hit F.qL₃ = refl
hit F.qL₄ = refl
hit F.qL₅ = refl
hit F.qL₆ = refl
hit F.qM₁ = refl
hit F.qM₂ = refl
hit F.qT₁ = refl
hit F.qT₂ = refl
private
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
  import Cubical.Data.Nat.Properties as N
  open import Cubical.Data.Bool.Base using (Bool→Type)
  open import Cubical.Data.Unit.Base using (tt)
  open import HopfInvariantOne.Algebra.BooleanReflection
    using (Index; first; next; number; allIndex; allIndex-sound; boolEq; boolEq-sound)

  -- All label positions below lie in the represented range.
  position : ∀ {n} → ℕ → Index (suc n)
  position zero = first
  position {zero} (suc k) = first
  position {suc n} (suc k) = next (position {n} k)

  encode : T.Label → Index 13
  encode T.square = position 0
  encode T.neighbours = position 1
  encode T.odds = position 2
  encode T.l₁ = position 3
  encode T.l₂ = position 4
  encode T.l₃ = position 5
  encode T.l₄ = position 6
  encode T.l₅ = position 7
  encode T.l₆ = position 8
  encode T.m₁ = position 9
  encode T.m₂ = position 10
  encode T.t₁ = position 11
  encode T.t₂ = position 12

  decode : ℕ → T.Label
  decode 0 = T.square
  decode 1 = T.neighbours
  decode 2 = T.odds
  decode 3 = T.l₁
  decode 4 = T.l₂
  decode 5 = T.l₃
  decode 6 = T.l₄
  decode 7 = T.l₅
  decode 8 = T.l₆
  decode 9 = T.m₁
  decode 10 = T.m₂
  decode 11 = T.t₁
  decode 12 = T.t₂
  decode _ = T.square

  back : (l : T.Label) → decode (number (encode l)) ≡ l
  back T.square = refl
  back T.neighbours = refl
  back T.odds = refl
  back T.l₁ = refl
  back T.l₂ = refl
  back T.l₃ = refl
  back T.l₄ = refl
  back T.l₅ = refl
  back T.l₆ = refl
  back T.m₁ = refl
  back T.m₂ = refl
  back T.t₁ = refl
  back T.t₂ = refl

  comparison : F.Probe → T.Label → Bool
  comparison q l = boolEq (F.match q l) (number (encode l) ≡ᵇ number (encode (F.which q)))

  -- Eleven row certificates verify the complete 11-by-13 match matrix.
  checked : (q : F.Probe)
    → allIndex 13 (λ i → comparison q (decode (number i))) ≡ true
  checked F.qO = refl
  checked F.qL₁ = refl
  checked F.qL₂ = refl
  checked F.qL₃ = refl
  checked F.qL₄ = refl
  checked F.qL₅ = refl
  checked F.qL₆ = refl
  checked F.qM₁ = refl
  checked F.qM₂ = refl
  checked F.qT₁ = refl
  checked F.qT₂ = refl

  sound : (q : F.Probe) (l : T.Label)
    → F.match q l ≡ (number (encode l) ≡ᵇ number (encode (F.which q)))
  sound q l = boolEq-sound _ _
    (sym (cong (comparison q) (back l)) ∙
      allIndex-sound 13 (λ i → comparison q (decode (number i))) (checked q) (encode l))

recognizes : (q : F.Probe) (l : T.Label) → F.match q l ≡ true → l ≡ F.which q
recognizes q l h =
  sym (back l) ∙ cong decode (N.≡ᵇ→≡
    (subst Bool→Type (sym h ∙ sound q l) tt)) ∙ back (F.which q)
square? : T.Label → Bool
square? T.square = true
square? _ = false
is-square : (l : T.Label) → square? l ≡ true → l ≡ T.square
is-square T.square h = refl
is-square T.neighbours h = Empty.rec (false≢true h)
is-square T.odds h = Empty.rec (false≢true h)
is-square T.l₁ h = Empty.rec (false≢true h)
is-square T.l₂ h = Empty.rec (false≢true h)
is-square T.l₃ h = Empty.rec (false≢true h)
is-square T.l₄ h = Empty.rec (false≢true h)
is-square T.l₅ h = Empty.rec (false≢true h)
is-square T.l₆ h = Empty.rec (false≢true h)
is-square T.m₁ h = Empty.rec (false≢true h)
is-square T.m₂ h = Empty.rec (false≢true h)
is-square T.t₁ h = Empty.rec (false≢true h)
is-square T.t₂ h = Empty.rec (false≢true h)
alternative : (l : T.Label) → square? l ≡ false → (l ≡ T.neighbours) ⊎ (Σ[ q ∈ F.Probe ] l ≡ F.which q)
alternative T.square h = Empty.rec (false≢true (sym h))
alternative T.neighbours _ = inl refl
alternative T.odds _ = inr (F.qO , refl)
alternative T.l₁ _ = inr (F.qL₁ , refl)
alternative T.l₂ _ = inr (F.qL₂ , refl)
alternative T.l₃ _ = inr (F.qL₃ , refl)
alternative T.l₄ _ = inr (F.qL₄ , refl)
alternative T.l₅ _ = inr (F.qL₅ , refl)
alternative T.l₆ _ = inr (F.qL₆ , refl)
alternative T.m₁ _ = inr (F.qM₁ , refl)
alternative T.m₂ _ = inr (F.qM₂ , refl)
alternative T.t₁ _ = inr (F.qT₁ , refl)
alternative T.t₂ _ = inr (F.qT₂ , refl)
