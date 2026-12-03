{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.MilnorTensorWordEntries where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.Data.List.Base as List
open import Cubical.Data.Vec.Base using (Vec; replicate)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; Lex)
import HopfInvariantOne.Algebra.ProjectiveLeadingWordParity as Count
import HopfInvariantOne.Geometry.ProjectivePrimitiveWordMatrix as Matrix
import HopfInvariantOne.Geometry.ProjectiveMilnorTensorTests as Tensor
import HopfInvariantOne.Geometry.ProjectiveVectorProducts as Vp
import HopfInvariantOne.Geometry.TaggedExternalRead as R

module At (r : ℕ) where
  module P = Matrix.At r using (n; X; Label; key; entry; diagonal; above; module A; module I; module V; module R; module K; module T)
  open P public using (n; X; Label; key; module T)
  ρ : Label → R.Read X
  ρ v = Tensor.test r (key v)
  raw : Label → R.Read P.T.U.Space
  raw v = P.T.coordinates P.I.class (ρ v)
  entry : Label → Label → Bool
  entry v w = R.read P.T.U.Space (raw v) (P.T.U.generator (w .fst))
  private
    readers : ∀ (γ : R.Read X) w → P.R.reader γ w ≡ P.A.reader γ w
    readers γ List.[] = refl
    readers γ (a List.∷ w) = readers (P.R.Q.square γ a) w
    evaluate : ∀ (γ : R.Read X) (w : Label) →
      R.read P.T.U.Space (P.T.coordinates P.I.class γ) (P.T.U.generator (w .fst))
      ≡ Count.evaluate (w .fst) (P.V.value γ)
    evaluate γ (w , ad , fits) = P.T.read-word P.I.class γ w ad fits
      ∙ cong (λ δ → δ n .fst P.I.class) (readers γ w) ∙ P.I.reads (P.A.reader γ w) ∙ P.A.On.actual (Vp.axes r) γ w
    axis : (v : Label) (xs : Heights n) → P.V.value (ρ v) xs ≡ P.V.value (P.K.ρ v) xs
    axis v xs = cong (R.read X (ρ v)) (Vp.represents r xs) ∙ sym (Tensor.matches r (key v) xs)
  same-matrix : (v w : Label) → entry v w ≡ P.entry v w
  same-matrix v w = evaluate (ρ v) w ∙ cong (Count.evaluate (w .fst)) (funExt (axis v)) ∙ sym (evaluate (P.K.ρ v) w)
  diagonal : ∀ v → entry v v ≡ true
  diagonal v = same-matrix v v ∙ P.diagonal v
  above : ∀ v w → Lex (key w) (key v) → entry v w ≡ false
  above v w e = same-matrix v w ∙ P.above v w e
