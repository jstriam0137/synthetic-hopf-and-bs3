{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyNinthFourth where

-- The geometric lift has fourth multiple κν² after stabilization.
-- First work with the integral class. In particular no projection
-- on the stable side enters the Toda calculation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import SuspensionThrough using (split)

private module TwentyNinthTerminal where
  -- Compare the terminal entry η₁₄ E⁵κ₁₀ with the stable short axis.
  -- Doing this at S¹⁷ keeps the last step independent of the lift.
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import ReadSuspensions using (on-map)
  open import TwentyMooreEntries using (E⁴)
  open import TwentyMooreBracket using (terminal; η₁₄)
  open import TwentyNinthMoore using (κ₁₀; stabilizes)
  open import TwentyHalfProduct using (κη)
  import TwentyHalfProduct
  import IndexedSuspensions as I
  import FourteenBinary
  import FifteenEta
  open ST using (∣_∣₂)

  private
    abstract
      base : fst (iterate 28 13 3) (terminal κ₁₀) ≡ FifteenEta.ηκ
      base = Post.natural 28 14 13 η₁₄ 3 (fst (iterate 23 9 5) κ₁₀)
        ∙ cong (fst FifteenEta.product) stabilizes ∙ FourteenBinary.eta

  abstract
    marked : fst (iterate 28 13 32) (terminal κ₁₀) ≡ κη
    marked = I.Classes.unpack 60 45 _ _ (split 28 13 3 29 (terminal κ₁₀))
      ∙ cong (fst (iterate 31 16 29)) base
      ∙ sym (I.Classes.unpack 60 45 _ _ (I.through 15 0 29 FifteenEta.ηκ))
      ∙ sym TwentyHalfProduct.marked

    on-representative : (a : S₊∙ 29 →∙ S₊∙ 14) → ∣ a ∣₂ ≡ terminal κ₁₀ →
      ∣ raise 28 13 32 a ∣₂ ≡ κη
    on-representative a t = sym (on-map 28 13 32 a)
      ∙ cong (fst (iterate 28 13 32)) t ∙ marked

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import SuspensionComposition using (iterate)
open import DyadicPowers using (module Op)
open import DyadicScale using (doubles)
open import KappaNuSquare using (X; κν²; period; nonzero)
open import TwentyMooreBracket using (W; V; E; terminal)
open import TwentyNinthMoore using (κ₁₀; value)
open TwentyNinthTerminal using (on-representative)
import TwentyTenthRise as R
import IndexedSuspensions as I
open ST using (∣_∣₂)

high = iterate 28 8 37
Fourth : fst X → Type₀
Fourth z = pos 4 ℤ[ X ]· z ≡ κν²

private
  abstract
    link : (v : fst W) → fst R.up (pos 2 ℤ[ V ]· fst E v) ≡ pos 2 ℤ[ X ]· fst high v
    link v = homPresℤ· R.up (fst E v) (pos 2)
      ∙ cong (pos 2 ℤ[ X ]·_) (sym (I.Classes.unpack 65 45 _ _ (split 28 8 1 36 v)))

    fourth : (a : S₊∙ 29 →∙ S₊∙ 14) (p : ∣ a ∣₂ ≡ terminal κ₁₀) (v : fst W) →
      R.At.B.Member a (on-representative a p) (pos 2 ℤ[ V ]· fst E v) → Fourth (fst high v)
    fourth a p v m = multiply X (fst high v) 2 2
      ∙ sym (doubles X 1 _) ∙ cong (Op.twice X) (sym (link v))
      ∙ R.At.double a (on-representative a p) _ m

abstract
  exists : T.∥ Σ[ v ∈ fst W ] Fourth (fst high v) ∥₁
  exists = T.map (λ { (a , v , p , m) → v , fourth a p v m }) value

  long : (z : fst X) → Fourth z → ¬ Period 4 X z
  long z p e = nonzero (sym p ∙ e)

  order : (z : fst X) → Fourth z → Period 8 X z
  order z p = multiply X z 2 4 ∙ sym (doubles X 1 _) ∙ cong (Op.twice X) p ∙ period
