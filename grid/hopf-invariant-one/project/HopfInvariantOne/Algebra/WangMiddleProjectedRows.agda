{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMiddleProjectedRows where

-- Each admissible column either restricts to the small vertex window
-- (with its exact cut parity), or loses both occurrences of its middle
-- vertex. This treats arbitrary gap lengths and column order at once.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.WangExceptionalCutRows as W
import HopfInvariantOne.Algebra.WangMiddleFiniteCuts as F
import HopfInvariantOne.Algebra.WangMiddleRestriction as Restrict

data Side : Type₀ where left right : Side
path : Side → ℕ → ℕ → R.Triple E.Arrow
path left = F.left
path right = F.right

private
  fixed₀ : (c n : ℕ) → I.Gap.embed (3 + c) n 0 ≡ 0
  fixed₀ c zero = refl
  fixed₀ c (suc n) = cong (I.raise (3 + c)) (fixed₀ c n)
  fixed₁ : (c n : ℕ) → I.Gap.embed (3 + c) n 1 ≡ 1
  fixed₁ c zero = refl
  fixed₁ c (suc n) = cong (I.raise (3 + c)) (fixed₁ c n)
  fixed₂ : (c n : ℕ) → I.Gap.embed (3 + c) n 2 ≡ 2
  fixed₂ c zero = refl
  fixed₂ c (suc n) = cong (I.raise (3 + c)) (fixed₂ c n)

module Window (t a b : ℕ) where
  h = 3 + t
  module G = Restrict.Two 3 a h b
  k = G.emb h
  private
    p₀ = cong (I.Gap.embed 3 a) (fixed₀ t b) ∙ fixed₀ 0 a
    p₁ = cong (I.Gap.embed 3 a) (fixed₁ t b) ∙ fixed₁ 0 a
    p₂ = cong (I.Gap.embed 3 a) (fixed₂ t b) ∙ fixed₂ 0 a
    lift-path : (u : ℕ) (s : Side) → T.map₃ G.G.embed (path s u h) ≡ path s (G.emb u) k
    lift-path u left i = (p₀ i , p₂ i) , (p₁ i , G.emb u) , (G.emb u , k)
    lift-path u right i = (p₀ i , G.emb u) , (p₁ i , p₂ i) , (G.emb u , k)
  at-fork : (q : P.Four) (o : R.Order) → G.measure q o (F.fork k) ≡ F.read q h F.A o
  at-fork q o = G.retained q o _ _ (λ i → (p₀ i , p₁ i) , (p₁ i , p₂ i) , (p₁ i , k))
  at-pair : (q : P.Four) (o : R.Order) → G.measure q o (F.left 2 k) ≡ F.read q h F.B₂ o
  at-pair q o = G.retained q o _ _ (lift-path 2 left ∙ cong (λ n → F.left n k) p₂)

  masked : (ℕ → Bool) → Maybe ℕ → Bool
  masked f nothing = false
  masked f (just v) = f v
  at-path : (q : P.Four) (o : R.Order) (s : Side) (mask : ℕ → Bool)
    (small : (v : ℕ) → (3 + v) < h →
      P.parity (P.read q) (E.cuts (W.asList (R.order o (path s (3 + v) h)))) ≡ mask (3 + v))
    (n : ℕ) → (3 + n) < k → G.measure q o (path s (3 + n) k) ≡ masked mask (G.proj (3 + n))
  at-path q o s mask small n inside = choose (G.proj u) refl
    where
    u = 3 + n
    gone : G.proj u ≡ nothing → G.measure q o (path s u k) ≡ false
    gone = λ eq → dispatch s eq
      where
      dispatch : (side : Side) → G.proj u ≡ nothing → G.measure q o (path side u k) ≡ false
      dispatch left = G.omit-left q o u k
      dispatch right = G.omit-right q o u k
    retained : (v : ℕ) → G.proj u ≡ just v → G.measure q o (path s u k) ≡ mask v
    retained zero z = Empty.rec (N.znots (sym p₀ ∙ G.inverse u 0 z))
    retained 1 z = Empty.rec (N.znots (N.injSuc (sym p₁ ∙ G.inverse u 1 z)))
    retained 2 z = Empty.rec (N.znots (N.injSuc (N.injSuc (sym p₂ ∙ G.inverse u 2 z))))
    retained (suc (suc (suc v))) z = G.retained q o _ _ (lift-path (3 + v) s ∙ cong (λ x → path s x k) (G.inverse u _ z))
      ∙ small v (G.bound z inside)
    choose : (v : Maybe ℕ) → G.proj u ≡ v → G.measure q o (path s u k) ≡ masked mask v
    choose nothing z = gone z
    choose (just v) z = retained v z
