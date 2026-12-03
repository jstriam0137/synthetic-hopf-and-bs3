{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarGradedGeneratorTest where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Algebra.AbGroup.Base
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as Prefix
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Test

module At (range : G.Cutoffs) (s w : ℕ) (H : ℕ → AbGroup ℓ-zero) where
  private module P (r : ℕ) = Bar.In range r using (B; free-leading; unit-leading; positive-leading)
  Maps = (r : ℕ) → r ≤ w → AbGroupHom (P.free-leading r s) (H r)
  module Compare (f g : Maps) where
    private
      module B (r : ℕ) = G.In.At range (suc s) r using (module P; module Sum; lists)
      module T (r : ℕ) = G.In.At range s r using (module P; module Sum; lists)
      module Pref (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) = Prefix.At.Prefix.In range a θ s t using (profile; prefix)
      module C (r : ℕ) (b : r ≤ w) = Test.At.Into range s r (H r) (f r b) (g r b) using (complete; OnGenerators; OnPositive)
    Units = (r : ℕ) (b : r ≤ w) → C.OnGenerators r b
    Prefixes = (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (b : suc a + t ≤ w) (z : P.B t s .fst) →
      let r = suc a + t ; v = P.positive-leading r s .fst (Pref.prefix a θ t .fst z) in f r b .fst v ≡ g r b .fst v
    -- The degree bound stays inside the quantifier. A profile whose computed
    -- internal weight only equals r is covered by path induction on that proof.
    complete : Units → Prefixes → (r : ℕ) (b : r ≤ w) (z : P.free-leading r s .fst) → f r b .fst z ≡ g r b .fst z
    complete units prefixes r b = C.complete r b (units r b) (λ q → on (q .fst) r (q .snd) b)
      where
      on : (v : F.Fin (suc s) → ℕ) (r : ℕ) (p : Weight.sumFin (suc s) (λ j → suc (v j)) ≡ r)
        (b : r ≤ w) (l : Words.Labels (G.In.slots range (suc s) v)) → let z = P.positive-leading r s .fst (B.Sum.basis r (v , p) .fst (Words.axis (G.In.slots range (suc s) v) l)) in
        f r b .fst z ≡ g r b .fst z
      on v t′ path = J (λ r p → (b : r ≤ w) (l : Words.Labels (G.In.slots range (suc s) v)) →
        let z = P.positive-leading r s .fst (B.Sum.basis r (v , p) .fst (Words.axis (G.In.slots range (suc s) v) l))
        in f r b .fst z ≡ g r b .fst z) at-weight path
        where
        a = v F.zero
        tail : F.Fin s → ℕ
        tail j = v (F.suc j)
        t = Weight.sumFin s (λ j → suc (tail j))
        r₀ = suc a + t
        at-weight : (b : r₀ ≤ w) (l : Words.Labels (G.In.slots range (suc s) v)) →
          let z = P.positive-leading r₀ s .fst (B.Sum.basis r₀ (v , refl) .fst (Words.axis (G.In.slots range (suc s) v) l))
          in f r₀ b .fst z ≡ g r₀ b .fst z
        at-weight b (θ , l) = sym (cong (f r₀ b .fst) can) ∙ prefixes a θ t b z ∙ cong (g r₀ b .fst) can
          where
          z = T.Sum.basis t (tail , refl) .fst (Words.axis (G.In.slots range s tail) l)
          q = Pref.profile a θ t (tail , refl)
          points : q .fst ≡ v
          points = funExt λ { F.zero → refl ; (F.suc j) → refl }
          grades : PathP (λ i → Weight.sumFin (suc s) (λ j → suc (points i j)) ≡ r₀) (q .snd) refl
          grades = isProp→PathP (λ _ → isSetℕ _ _) _ _
          can : P.positive-leading r₀ s .fst (Pref.prefix a θ t .fst z) ≡
            P.positive-leading r₀ s .fst (B.Sum.basis r₀ (v , refl) .fst (Words.axis (G.In.slots range (suc s) v) (θ , l)))
          can i = P.positive-leading r₀ s .fst (B.Sum.basis r₀ (points i , grades i) .fst (Words.axis (G.In.slots range (suc s) (points i)) (θ , l)))
