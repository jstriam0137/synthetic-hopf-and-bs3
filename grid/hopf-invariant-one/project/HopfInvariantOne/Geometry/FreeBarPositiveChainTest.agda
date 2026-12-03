{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarPositiveChainTest where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; zero-≤; ≤-trans; ≤SumRight; suc-≤-suc; <-irrefl)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Algebra.MayTensorWeight as W
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar

private
  minimum : (n : ℕ) (q : F.Fin n → ℕ) → n ≤ W.sumFin n (λ i → suc (q i))
  minimum zero q = zero-≤
  minimum (suc n) q = suc-≤-suc (≤-trans (minimum n (λ j → q (F.suc j))) ≤SumRight)

module At (range : G.Cutoffs) (s r : ℕ) where
  private module P = Bar.In range r using (B; free-leading; unit-leading; positive-leading)
  private module B = G.In.At range (suc s) r using (module P; lists; module Sum)
  module Into (H : AbGroup ℓ-zero) (f g : AbGroupHom (P.free-leading s) H) where
    private
      u = P.unit-leading s
      v = P.positive-leading s
      module Fg = AbGroupStr (P.free-leading s .snd)
      module Hg = AbGroupStr (H .snd)
    OnGenerators = (z : P.B s .fst) → f .fst (u .fst z) ≡ g .fst (u .fst z)
    word : (q : B.P.Profile) → Words.Labels (B.lists q) → P.B (suc s) .fst
    word q l = B.Sum.basis q .fst (Words.axis (B.lists q) l)
    OnPositive = (q : B.P.Profile) (l : Words.Labels (B.lists q)) → f .fst (v .fst (word q l)) ≡ g .fst (v .fst (word q l))
    complete : OnGenerators → OnPositive → (x : P.free-leading s .fst) → f .fst x ≡ g .fst x
    complete units pos (x , y) = cong (f .fst) (sym pair) ∙ IsGroupHom.pres· (f .snd) (u .fst x) (v .fst y)
      ∙ cong₂ Hg._+_ (units x) (cong (λ h → h .fst y) positive)
      ∙ sym (IsGroupHom.pres· (g .snd) (u .fst x) (v .fst y)) ∙ cong (g .fst) pair
      where
      positive = Words.Total.Into.separates range (suc s) r H (compGroupHom v f) (compGroupHom v g) pos
      pair : (u .fst x) Fg.+ (v .fst y) ≡ (x , y)
      pair i = AbGroupStr.+IdR (P.B s .snd) x i , AbGroupStr.+IdL (P.B (suc s) .snd) y i
    through-diagonal : r ≤ s → OnGenerators → (x : P.free-leading s .fst) → f .fst x ≡ g .fst x
    through-diagonal bound units = complete units λ q → Empty.rec (<-irrefl {m = s}
      (≤-trans (subst (suc s ≤_) (q .snd) (minimum (suc s) (q .fst))) bound))

module Differential (range : G.Cutoffs) (s r : ℕ) where
  private module P = Bar.In range r using (B; free-leading; unit-leading; positive-leading; differential; boundary; on-positive)
  module From {A B : AbGroup ℓ-zero} (incoming : AbGroupHom A B)
    (high : AbGroupHom (P.free-leading (suc s)) A) (low : AbGroupHom (P.free-leading s) B) where
    module T = At.Into range (suc s) r B (compGroupHom high incoming) (compGroupHom (P.differential s) low)
      using (OnGenerators; word; through-diagonal; complete)
    -- On the positive part the native leading differential is just the
    -- sum of raw adjacent merges. The unit part is the geometric lift.
    full-square : T.OnGenerators →
      (∀ q l → let y = T.word q l in incoming .fst (high .fst (P.positive-leading (suc s) .fst y)) ≡
        low .fst (P.positive-leading s .fst (P.boundary (suc s) .fst y))) →
      (x : P.free-leading (suc s) .fst) → incoming .fst (high .fst x) ≡ low .fst (P.differential s .fst x)
    full-square units positive = T.complete units (λ q l → positive q l ∙ sym (cong (low .fst) (P.on-positive s (T.word q l))))
