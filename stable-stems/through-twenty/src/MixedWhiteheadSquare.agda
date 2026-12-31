{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MixedWhiteheadSquare where

-- A mixed Whitehead relation in dimension d yields a square relation
-- in dimension 2d+1. The input and output are actual nullhomotopies.
-- The evaluation of the outer smash map is separated from the signs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module CommutingMeridians where
  -- A square of commuting meridians gives an extension over the product.
  -- The extension is judgmentally the reduced suspension on the second axis.
  open import Cubical.Foundations.Path using (compPath→Square)
  open import Cubical.HITs.Susp using (Susp; north; south; merid; toSusp)

  module For (A B : Pointed₀) (q : B →∙ A) where
    private
      σ = toSusp A
      X = Susp (typ A)
      Y = Susp (typ B)
    g : Y → X
    g north = north
    g south = north
    g (merid b i) = σ (fst q b) i

    Commute = (a : typ A) (b : typ B) → σ a ∙ σ (fst q b) ≡ σ (fst q b) ∙ σ a

    module With (swap : Commute) where
      private
        row : (a : typ A) (y : Y) → g y ≡ g y
        row a north = σ a
        row a south = σ a
        row a (merid b j) i = compPath→Square {p = σ (fst q b)} {q = σ (fst q b)}
          {r = σ a} {s = σ a} (sym (swap a b)) j i

      μ : X → Y → X
      μ north = g
      μ south = g
      μ (merid a i) y = row a y i

      unit-l : (b : Y) → μ north b ≡ g b
      unit-l b = refl

      unit-r : (a : X) → μ a north ≡ a
      unit-r north = refl
      unit-r south = merid (pt A)
      unit-r (merid a i) j = compPath-filler (merid a) (sym (merid (pt A))) (~ j) i

open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
open import SuspensionSmash using (module On)
import MixedHopfInterchange
import ReducedCupFactors
import WhiteheadCommutes
import WhiteheadOnSuspension

module At (n m : ℕ) (q : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  d = suc (suc n)
  t = suc (suc m)
  r = d + d
  s = d + t
  module A = WhiteheadCommutes.At n
  module B = WhiteheadCommutes.At (suc (n + d))
  module Axis = CommutingMeridians.For (S₊∙ (suc n)) (S₊∙ (suc m)) q
  module In = WhiteheadOnSuspension.At A.W (On.rise q n)
  module G = On {a = suc m} {b = suc n} (Axis.g , refl)
  h : S₊∙ s →∙ S₊∙ r
  h = G.rise (suc n)
  private
    module R = ReducedCupFactors.For (ptSn (suc r))

  abstract
    commute : In.Empty → Axis.Commute
    commute z a b = A.Pair.read a (fst q b) (sym (cong (fst A.w) (On.natural q n a b))
      ∙ In.read z (a ⌣S b))

  module Given (i j : ℕ) (odd : d · d ≡ suc (i + i)) (sum-odd : s · s ≡ suc (j + j))
    (z : In.Empty) where
    private
      module P = Axis.With (commute z)
      module D = MixedHopfInterchange.On.With n m i j odd sum-odd Axis.g refl P.μ P.unit-l P.unit-r
      l : S₊ s → S₊ s → B.L
      l u v = B.σ (fst h u) ∙ B.σ (fst h v)

      abstract
        cross : (a : S₊ d) (e : S₊ t) (c : S₊ d) (b : S₊ t) →
          l (a ⌣S e) (c ⌣S b) ≡ l (c ⌣S b) (a ⌣S e)
        cross a e c b = cong₂ _∙_ (cong B.σ (G.natural (suc n) a e)) (cong B.σ (G.natural (suc n) c b))
          ∙ D.commute a e c b
          ∙ sym (cong₂ _∙_ (cong B.σ (G.natural (suc n) c b)) (cong B.σ (G.natural (suc n) a e)))

    abstract
      commuting : (u v : S₊ s) → l u v ≡ l v u
      commuting u v = R.ext d t {f = λ w → l w v} {g = λ w → l v w}
        (λ a e → R.ext d t {f = l (a ⌣S e)} {g = λ w → l w (a ⌣S e)}
          (cross a e) v) u

      vanishes : (w : S₊∙ (s + s) →∙ S₊∙ (r + r)) →
        ((u v : S₊ s) → fst w (u ⌣S v) ≡ fst h u ⌣S fst h v) →
        WhiteheadOnSuspension.At.Empty B.W w
      vanishes w eval = WhiteheadOnSuspension.At.write B.W w
        (R.ext s s {f = λ x → fst B.w (fst w x)} {g = λ _ → refl} λ u v →
          cong (fst B.w) (eval u v) ∙ B.Pair.write (fst h u) (fst h v) (commuting u v))
