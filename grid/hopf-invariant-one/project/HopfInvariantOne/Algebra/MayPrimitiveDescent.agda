{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayPrimitiveDescent where

-- Bounded descent for actual primitives of a weight-four cochain:
-- E₂ vanishing at every weight at least eight puts any primitive in
-- F₇ without changing its literal boundary; vanishing at six lowers
-- an F₆ primitive to F₅. All existence statements are truncated.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤SumRight; zero-≤; suc-≤-suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MayLeadingCycles as Lead
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MayDegreeFiltrationBound as Bound
import HopfInvariantOne.Algebra.MilnorBigraded as BG

module Construction (d : ℕ) where
  module F = May.InDegree.Filtration d
  module Second (p : ℕ) = E₂.InDegree.Page d p 1
  Primitive : (w : ℕ) → F.Filtered 4 4 .fst → Type₀
  Primitive w z = Σ[ a ∈ F.Filtered w 3 .fst ] BG.d d 3 .fst (a .fst) ≡ z .fst
  Unbounded : F.Filtered 4 4 .fst → Type₀
  Unbounded z = Σ[ a ∈ BG.N d 3 .fst ] BG.d d 3 .fst a ≡ z .fst

  four-below : (t : ℕ) → 4 ≤ 4 + t
  four-below t = suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤)))
  module At (p : ℕ) (le : 4 ≤ p) (z : F.Filtered 4 4 .fst) (b : Primitive (suc (suc p)) z) where
    lower-z : F.Filtered p 4 .fst
    lower-z = F.enlarge 4 p le 4 .fst z
    module L = Lead.Construction.From d p 1 (b .fst) lower-z (b .snd)
    label : Second.Homology (suc p) .fst
    label = Second.class (suc p) L.second
    lower : label ≡ Second.Hg.0g (suc p) → PT.∥ Primitive (suc p) z ∥₁
    lower = L.same-boundary

  module WithBound (high : (s : ℕ) (x : Second.Homology (7 + s) .fst) → x ≡ Second.Hg.0g (7 + s))
    (at-six : (x : Second.Homology 5 .fst) → x ≡ Second.Hg.0g 5) where
    descend : (t : ℕ) (z : F.Filtered 4 4 .fst) → Primitive (7 + t) z → PT.∥ Primitive 7 z ∥₁
    descend zero z b = PT.∣ b ∣₁
    descend (suc t) z b = PT.rec PT.squash₁ (descend t z) (A.lower (high t A.label))
      where module A = At (6 + t) (four-below (2 + t)) z b
    from-unbounded : (z : F.Filtered 4 4 .fst) → Unbounded z → PT.∥ Primitive 7 z ∥₁
    from-unbounded z (a , h) = descend d z (Bound.InDegree.entire d (7 + d) ≤SumRight 3 .fst a , h)
    six-to-five : (z : F.Filtered 4 4 .fst) → Primitive 6 z → PT.∥ Primitive 5 z ∥₁
    six-to-five z b = A.lower (at-six A.label)
      where module A = At 4 ≤-refl z b
