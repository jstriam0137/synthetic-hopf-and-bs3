{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseFourthWords where

-- The two particular fourth-line words in the obstruction: both have
-- internal degree 3*2^j+1 and exact May weight four. Their raw
-- cobar differentials vanish, and two explicit vertex colorings
-- detect opposite members of the pair.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.BinaryEdgeDegrees as Degrees
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as Size
import HopfInvariantOne.Algebra.AtomicWordLifts as Lift
import HopfInvariantOne.Algebra.EdgeEndpointCharges as Charge
import HopfInvariantOne.Algebra.VertexColorings as V

private
  adjacent : ℕ → T.Cell
  adjacent i = 0 , i
  word : (a b c d : ℕ) → T.Word 4
  word a b c d = adjacent a , adjacent b , adjacent c , adjacent d , tt
  positions : (f : ℕ → ℕ) (a b c d : ℕ) → ℕ
  positions f a b c d = f a + (f b + (f c + (f d + 0)))
  positions-equal : (a b c d x y z t : ℕ) → a ≡ x → b ≡ y → c ≡ z → d ≡ t
    → a + (b + (c + (d + 0))) ≡ x + (y + (z + (t + 0)))
  positions-equal a b c d x y z t u v w q = cong₂ _+_ u (cong₂ _+_ v (cong₂ _+_ w (cong (_+ 0) q)))
  internal-word : (a b c d : ℕ) → Size.sumWord 4 Size.internalCost (word a b c d) ≡ positions CF.twoPower a b c d
  internal-word a b c d = positions-equal _ _ _ _ _ _ _ _ (Degrees.power-edge a) (Degrees.power-edge b) (Degrees.power-edge c) (Degrees.power-edge d)
  first-numeric : (s : ℕ) → 1 + (s + (s + (s + 0))) ≡ 3 · s + 1
  first-numeric s = solveℕ!
  second-numeric : (s : ℕ) → 1 + (s + (s + ((s + s) + (s + s) + 0))) ≡ 3 · (s + s) + 1
  second-numeric s = solveℕ!

module Construction (r : ℕ) where
  lo = 4 + r
  j = suc lo
  hi = suc j
  d = 3 · CF.twoPower j + 1
  first second : T.Word 4
  first = word 0 j j j
  second = word 0 lo lo hi
  deg₁ : Size.sumWord 4 Size.internalCost first ≡ d
  deg₁ = internal-word 0 j j j ∙ first-numeric (CF.twoPower j)
  deg₂ : Size.sumWord 4 Size.internalCost second ≡ d
  deg₂ = internal-word 0 lo lo hi ∙ second-numeric (CF.twoPower lo)
  module First = Lift.Construction d 4 4 first deg₁ refl
  module Second = Lift.Construction d 4 4 second deg₂ refl
  uncut₁ = First.boundary-if-uncut refl
  uncut₂ = Second.boundary-if-uncut refl

  vertices₁ vertices₂ : List ℕ
  vertices₁ = 1 ∷ hi ∷ []
  vertices₂ = 1 ∷ j ∷ suc hi ∷ []
  color₁ = V.paint vertices₁
  color₂ = V.paint vertices₂
  module A = Charge.Potential color₁
  module B = Charge.Potential color₂

  private
    a0 : color₁ 0 ≡ 0
    a0 = V.unmarked vertices₁ 0 (N.znots , N.znots , tt)
    a1 : color₁ 1 ≡ 1
    a1 = V.marked vertices₁ 1 (inl refl)
    aj : color₁ j ≡ 0
    aj = V.unmarked vertices₁ j ((λ e → N.snotz (N.injSuc e)) , (λ e → N.sucn≠n (sym e)) , tt)
    ahi : color₁ hi ≡ 1
    ahi = V.marked vertices₁ hi (inr (inl refl))
    a-next : color₁ (suc hi) ≡ 0
    a-next = V.unmarked vertices₁ (suc hi) ((λ e → N.snotz (N.injSuc e)) , N.sucn≠n , tt)

    b0 : color₂ 0 ≡ 0
    b0 = V.unmarked vertices₂ 0 (N.znots , N.znots , N.znots , tt)
    b1 : color₂ 1 ≡ 1
    b1 = V.marked vertices₂ 1 (inl refl)
    blo : color₂ lo ≡ 0
    blo = V.unmarked vertices₂ lo ((λ e → N.snotz (N.injSuc e)) , (λ e → N.sucn≠n (sym e)) ,
      (λ e → N.znots (sym (N.inj-+m {l = 3} {m = lo} {n = 0} (sym e)))) , tt)
    bj : color₂ j ≡ 1
    bj = V.marked vertices₂ j (inr (inl refl))
    bhi : color₂ hi ≡ 0
    bhi = V.unmarked vertices₂ hi ((λ e → N.snotz (N.injSuc e)) , N.sucn≠n , (λ e → N.sucn≠n (sym e)) , tt)
    b-next : color₂ (suc hi) ≡ 1
    b-next = V.marked vertices₂ (suc hi) (inr (inr (inl refl)))
  sat₁ : A.Saturated 4 first
  sat₁ = positions-equal _ _ _ _ 1 1 1 1 a1 ahi ahi ahi , positions-equal _ _ _ _ 0 0 0 0 a0 aj aj aj
  sat₂ : B.Saturated 4 second
  sat₂ = positions-equal _ _ _ _ 1 1 1 1 b1 bj bj b-next , positions-equal _ _ _ _ 0 0 0 0 b0 blo blo bhi
  cross₁ : A.Saturated 4 second → ⊥
  cross₁ sat = N.znots (N.injSuc (sym (positions-equal _ _ _ _ 1 0 0 0 a1 aj aj a-next) ∙ sat .fst))
  cross₂ : B.Saturated 4 first → ⊥
  cross₂ sat = N.znots (N.injSuc (sym (positions-equal _ _ _ _ 1 0 0 0 b1 bhi bhi bhi) ∙ sat .fst))
