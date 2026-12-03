{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeSlotBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; discreteℕ; isSetℕ)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Vec.Base as V
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
import HopfInvariantOne.Algebra.SquarefreeSlotFinite as Finite
import HopfInvariantOne.Algebra.SquarefreeSlotIndices as Labels
import HopfInvariantOne.Algebra.ColoredCobarSlotWeights as Slots
import HopfInvariantOne.Geometry.EMSquarefreeRowEquality as Kr
import HopfInvariantOne.Geometry.EMSquarefreeSlotTable as Table

module At {l : ℕ} (ks : V.Vec ℕ l) (s t : ℕ) where
  module W = Slots.At (Labels.At.A l) (λ a → weight ks (a .fst)) Scalars t
  module I = Labels.At.In l ks t using (module R; index; congruent)
  module Fd = Finite.At ks s t using (coordinates; module C)
  module T = Table.At l using (δ)
  module K = Kr.At l using (same; different; sound)
  module C = Fd.C
  index : W.Index s → I.R.Row s t
  index = Iso.fun (I.index s)
  extended : (v : W.Index s) (f : W.Coeff s .fst)
    (agrees : ∀ w → f w ≡ T.δ (index v .fst) (w .fst))
    (us : V.Vec (Slot (Labels.At.A l)) s) → W.extend f us ≡ T.δ (index v .fst) us
  extended v f agrees us with discreteℕ (W.weight-of us) t
  ... | yes e = agrees (us , e)
  ... | no ne = sym (K.different (index v .fst) us λ eq → ne
    (sym (I.congruent us) ∙ sym (cong I.R.total eq) ∙ index v .snd))
  entry : (v w : W.Index s) → Fd.coordinates .fst .fst (C.S.basis v .fst true) w ≡ T.δ (index v .fst) (w .fst)
  entry v w = cases (T.δ (index v .fst) (w .fst)) refl
    where
    cases : (b : Bool) → T.δ (index v .fst) (w .fst) ≡ b → Fd.coordinates .fst .fst (C.S.basis v .fst true) w ≡ b
    cases true e = cong (λ u → Fd.coordinates .fst .fst (C.S.basis v .fst true) u) (sym p) ∙ C.basis-diagonal v true
      where
      p : v ≡ w
      p = sym (Iso.ret (I.index s) v) ∙ cong (Iso.inv (I.index s)) (Σ≡Prop (λ _ → isSetℕ _ _) (K.sound (index v .fst) (w .fst) e)) ∙ Iso.ret (I.index s) w
    cases false e = C.basis-off-diagonal v w (λ p → false≢true
      (sym e ∙ cong (λ j → T.δ (index v .fst) (j .fst)) (sym p) ∙ K.same (v .fst))) true
