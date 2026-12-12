{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesMixedBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereElim)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import StemSeven.JamesReading as J₂
import StemSeven.JamesBoundary as T
import StemSeven.JamesFiniteNull as Fin
import StemSeven.JamesFinite as J₃
import StemSeven.JamesCover as Third
import StemSeven.JamesProduct as Words
import StemSeven.JamesMixedCup as M
import StemSeven.JamesBottomCollapse as R

α = fst T.third-attaching
Cone = P.cofib α

frame : Cone → typ J₃.three
frame (P.inl tt) = pt J₃.three
frame (P.inr x) = fst Fin.include x
frame (P.push s i) = snd (fst Third.pointed-cover s) (~ i)

collapse : Cone → S₊ 12
collapse (P.inl tt) = south
collapse (P.inr x) = north
collapse (P.push s i) = merid s (~ i)

deloop : (S₊ 11 → typ M.K) → S₊ 12 → coHomK 12
deloop u north = 0ₖ 12
deloop u south = 0ₖ 12
deloop u (merid s i) = u s i

linear : Cone → coHomK 4
linear = Words.linear ∘ Words.as-words ∘ frame

-- Transporting the degree-four factor while the other factor shrinks
-- to its basepoint has no effect on the normalized boundary loop.
private
  slide : {A B K : Type₀} (cup : A → B → K) {base : B} {zero : K}
    (erase : (x : A) → cup x base ≡ zero)
    {x y : A} (p : x ≡ y) {b : B} (q : b ≡ base) (h : cup x b ≡ zero)
    → (sym h ∙∙ (λ i → cup (p i) (q i)) ∙∙ erase y)
      ≡ (sym h ∙∙ cong (cup x) q ∙∙ erase x)
  slide cup erase {x = x} p q h = J (λ y p →
      (sym h ∙∙ (λ i → cup (p i) (q i)) ∙∙ erase y)
      ≡ (sym h ∙∙ cong (cup x) q ∙∙ erase x)) refl p

-- All degree-eight extensions with a fixed restriction to J₂ agree on
-- the 12-cell. The square at the north pole determines all its equator.
agree₈ : (f g : Cone → coHomK 8)
  → ((x : typ J₂.stage) → f (P.inr x) ≡ g (P.inr x)) → f ≡ g
agree₈ f g hom = funExt out
  where
  s₀ = ptSn 11
  p = cong f (P.push s₀)
  q = cong g (P.push s₀)
  tip = p ∙∙ hom (α s₀) ∙∙ sym q
  seam : (s : S₊ 11) → Type₀
  seam s = PathP (λ i → f (P.push s i) ≡ g (P.push s i)) tip (hom (α s))
  seam-fill : (s : S₊ 11) → seam s
  seam-fill = sphereElim 10 {A = seam}
    (λ s → isOfHLevelPathP 11 (isOfHLevelPath' 11 (isOfHLevelPlus 2 (Tr.isOfHLevelTrunc 10)) _ _) _ _)
    (λ i → doubleCompPath-filler p (hom (α s₀)) (sym q) (~ i))
  out : (x : Cone) → f x ≡ g x
  out (P.inl tt) = tip
  out (P.inr x) = hom x
  out (P.push s i) = seam-fill s i

module ForLift (f : S₊∙ 11 →∙ J₂.Q.fib)
  (over : (s : S₊ 11) → fst (fst f s) ≡ α s) where
  null : (s : S₊ 11) → fst J₂.collapse (α s) ≡ north
  null s = subst (λ x → fst J₂.collapse x ≡ north) (over s) (snd (fst f s))

  quadratic : Cone → coHomK 8
  quadratic (P.inl tt) = 0ₖ 8
  quadratic (P.inr x) = Tr.∣ fst J₂.collapse x ∣ₕ
  quadratic (P.push s i) = Tr.∣ null s (~ i) ∣ₕ

  mixed : Cone → coHomK 12
  mixed x = linear x ⌣ₖ quadratic x

  module Evaluate (h : M.Trivialization) (ext : M.Extension h) where
    evaluation : S₊ 11 → typ M.K
    evaluation s = fst (fst ext) (P.inr (fst f s))
    private
      apex = ⌣ₖ-0ₖ 4 8 (linear (P.inl tt))
      erase = ⌣ₖ-0ₖ 4 8
      seam : S₊ 11 → typ M.K
      seam s = sym (h (α s)) ∙∙ cong mixed (sym (P.push s)) ∙∙ apex
      compare : (s : S₊ 11) → seam s ≡ evaluation s
      compare s = slide (_⌣ₖ_ {n = 4} {m = 8}) erase (cong linear (sym (P.push s)))
        (cong Tr.∣_∣ₕ (null s)) (h (α s))
        ∙ cong (M.fibre-loop h) (sym (ΣPathP (over s , subst-filler
           (λ x → fst J₂.collapse x ≡ north) (over s) (snd (fst f s)))))
        ∙ sym (snd ext (fst f s))
      normalize : mixed ≡ deloop seam ∘ collapse
      normalize k (P.inl tt) = apex k
      normalize k (P.inr x) = h x k
      normalize k (P.push s i) =
        doubleCompPath-filler (sym (h (α s))) (cong mixed (sym (P.push s))) apex k (~ i)

    -- The functional cup on this particular lift, suspended to S¹²,
    -- is exactly the mixed cup on the cofiber of the third attachment.
    boundary-evaluation : mixed ≡ deloop evaluation ∘ collapse
    boundary-evaluation = normalize ∙ cong (λ w → deloop w ∘ collapse) (funExt compare)
