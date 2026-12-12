{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicCell where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ; Pointed₀; pt)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import BS3OctonionicProjection using (projection)
open import BS3OctonionicLaw using (MultiplicationLaw)
import CofiberLoopPower
import MixedCell
import OctonionicMixed

private module P = CofiberLoopPower.On 14 (S₊∙ 8) projection

Target : Pointed₀
Target = (Ω^ 16) (S₊∙ 9)

module On (k : ℕ) where
  private
    module M = OctonionicMixed.On k
    module R = MixedCell.At.From (S₊∙ 9) M.center (snd (P.power k)) M.base M.base-path
      M.mixed M.first-axis M.second-axis M.third-axis M.fourth-axis

  -- Extract the top cell of the four quaternionic inputs.
  open R public using (cell)

  abstract
    evaluate : MultiplicationLaw k → cell ≡ pt Target
    evaluate h = R.evaluate (M.reduce h)

    reconstruct : cell ≡ pt Target → MultiplicationLaw k
    reconstruct p = M.restore (R.reconstruct p)
